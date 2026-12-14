#!/usr/bin/env python3
"""Regenerate the generated certificate proof sources from their tracked seeds.

The proof modules under `verif/lean/MtlxSpec/AlbedoCertificates/` and
`verif/lean/MtlxSpec/AlbedoCertificateData/` are generated output and are not tracked
(hundreds of MB), and neither is the EXT-001 cap-sliver certificate
(`MtlxSpec/Extension/CapSliverCertData{,.lean}`). The tracked inputs are the `.uvs` seeds and
shard manifests in `verif/lean/certificates/albedo/` and the partition tree
`verif/lean/certificates/cap-sliver/tree-depth24.txt`. This script rebuilds the sources from them; the Lean
kernel then checks every leaf during `lake build MtlxSpec`. Generation is untrusted.

Run after cloning, before `lake build MtlxSpec`:
    cd verif/lean && lake build mtlxspec-albedo-rational-certificate
    python3 ../../scripts/regenerate-albedo-certificates.py
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]

# The six original single-module certificates: (e, j, i, generator flags, seed).
CONFIGURATIONS = [(1, 32, i, [], 'eta1-alpha32-mu32.uvs') for i in range(31, 35)] + [
    (1, 63, 63, ['--isotropic'], 'eta1-alpha63-mu63.uvs'),
    (1, 62, 63, ['--isotropic', '--cached'], 'eta1-alpha62-mu63.uvs')]
EARLY = ['MtlxSpec.AlbedoCertificates.Cell1_32_31', 'MtlxSpec.AlbedoCertificates.Cell1_32_32']
LATER = ['MtlxSpec.AlbedoCertificates.Cell1_32_33', 'MtlxSpec.AlbedoCertificates.Cell1_32_34']


def run(command, timeout):
    result = subprocess.run(command, text=True, capture_output=True, timeout=timeout)
    if result.returncode != 0:
        sys.exit(f'failed: {" ".join(command)}\n{result.stdout}{result.stderr}')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--lean-dir', type=Path, default=ROOT / 'verif/lean')
    parser.add_argument('--only', action='append', help='Cell or Region name to regenerate; repeatable')
    parser.add_argument('--missing', action='store_true',
                        help='Regenerate only certificates with an absent source file (fast when complete)')
    args = parser.parse_args()
    lean = args.lean_dir.resolve()
    generator = lean / '.lake/build/bin/mtlxspec-albedo-rational-certificate'
    if not generator.exists():
        sys.exit(f'missing {generator}; run `lake build mtlxspec-albedo-rational-certificate` first')
    seeds = lean / 'certificates/albedo'
    wanted = lambda name: not args.only or name in args.only
    count = 0
    (lean / 'MtlxSpec/AlbedoCertificates').mkdir(parents=True, exist_ok=True)
    for e, j, i, flags, seed_name in CONFIGURATIONS:
        name = f'Cell{e}_{j}_{i}'
        if not wanted(name):
            continue
        dependencies = EARLY if j == 32 and i >= 33 else LATER if j >= 62 else []
        flags = [*flags, *(arg for module in dependencies for arg in ('--after', module))]
        output = lean / f'MtlxSpec/AlbedoCertificates/{name}.lean'
        if args.missing and output.exists():
            continue
        run([str(generator), *flags, str(seeds / seed_name), str(output), str(e), str(j), str(i)], 600)
        count += 1
    with tempfile.TemporaryDirectory(prefix='albedo-certificate-regenerate-') as directory:
        for manifest in sorted((seeds / 'shards').glob('*.json')):
            name = manifest.stem
            if not wanted(name):
                continue
            metadata = json.loads(manifest.read_text())
            if args.missing and all((lean / path).exists() for path in metadata['files']):
                continue
            if name.startswith('Region'):
                e, j, j1, i, i1 = name.removeprefix('Region').split('_')
                indices = [e, j, i, j1, i1]
                seed = seeds / f'eta{e}-alpha{j}-{j1}-mu{i}-{i1}.uvs'
            else:
                e, j, i = name.removeprefix('Cell').split('_')
                indices = [e, j, i]
                seed = seeds / f'eta{e}-alpha{j}-mu{i}.uvs'
            output = Path(directory) / f'{name}.lean'
            floats = ['--float'] if metadata.get('candidates') == 'float' else []
            run([str(generator), *floats, '--isotropic', '--cached', str(seed), str(output), *indices], 3600)
            shard = [sys.executable, str(ROOT / 'scripts/shard-albedo-certificate.py'), str(output),
                     '--lean-dir', str(lean), '--regenerate',
                     *(arg for module in metadata['predecessors'] for arg in ('--after', module))]
            if metadata.get('leaf_checker') in ('dyadic', 'indexed'):
                shard.append('--' + metadata['leaf_checker'])
            if metadata.get('candidates') == 'float':
                shard.append('--float-candidates')
            if metadata['lanes'] == 2:
                shard.append('--two-lanes')
            run(shard, 120)
            count += 1
    cap = lean / 'MtlxSpec/Extension/CapSliverCertData.lean'
    if wanted('CapSliver') and not (args.missing and cap.exists()):
        run([sys.executable, str(ROOT / 'scripts/lobe-error/gen_cap_sliver_cert.py'),
             str(lean / 'certificates/cap-sliver/tree-depth24.txt'), '--out', str(lean),
             '--chunk-leaves', '1', '--leaf', 'capSecondJetLeaf',
             '--module', 'MtlxSpec.Extension.SliverIncidenceSecond',
             '--mass-theorem', 'capSecond_mass_of_partition'], 600)
        count += 1
    print(f'{count} certificate sources regenerated from seeds; kernel acceptance needs `lake build MtlxSpec`')


if __name__ == '__main__':
    main()
