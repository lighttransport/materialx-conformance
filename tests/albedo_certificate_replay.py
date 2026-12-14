#!/usr/bin/env python3
"""Reproduce the root-checked installed certificate and reject invalid seeds."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-dir', type=Path, required=True)
    args = parser.parse_args()
    lean = args.lean_dir.resolve()
    generator = lean / '.lake/build/bin/mtlxspec-albedo-rational-certificate'
    with tempfile.TemporaryDirectory(prefix='albedo-certificate-replay-') as directory:
        root = Path(directory)
        configurations = [(1,32,i,[], 'eta1-alpha32-mu32.uvs') for i in range(31,35)]
        configurations += [(1,63,63,['--isotropic'], 'eta1-alpha63-mu63.uvs'),
                           (1,62,63,['--isotropic','--cached'], 'eta1-alpha62-mu63.uvs')]
        # Compile the six original certificates in waves of at most two.
        early = ['MtlxSpec.AlbedoCertificates.Cell1_32_31', 'MtlxSpec.AlbedoCertificates.Cell1_32_32']
        later = ['MtlxSpec.AlbedoCertificates.Cell1_32_33', 'MtlxSpec.AlbedoCertificates.Cell1_32_34']
        for e,j,i,flags,seed_name in configurations:
            dependencies = early if j == 32 and i >= 33 else later if j >= 62 else []
            flags = [*flags, *(arg for module in dependencies for arg in ('--after',module))]
            seed = lean/'certificates/albedo'/seed_name
            checked = lean/f'MtlxSpec/AlbedoCertificates/Cell{e}_{j}_{i}.lean'
            output = root/f'Cell{e}_{j}_{i}.lean'
            command = [str(generator),*flags,str(seed),str(output),str(e),str(j),str(i)]
            result = subprocess.run(command, text=True, capture_output=True, timeout=600)
            assert result.returncode == 0, result.stdout + result.stderr
            assert output.read_bytes() == checked.read_bytes(), f'generated certificate differs: {checked.name}'
            assert Path(str(output)+'.uvs').read_bytes() == seed.read_bytes()
        # Transport layout is untrusted: compare all generated chunks, then
        # rely on the separate root kernel build and audit for acceptance.
        seed_directory = lean/'certificates/albedo'
        manifests = sorted((seed_directory/'shards').glob('*.json'))
        assert {'Cell0_32_32', 'Region1_60_64_62_64'} <= {path.stem for path in manifests}
        for manifest in manifests:
            metadata = json.loads(manifest.read_text())
            name = manifest.stem
            if name.startswith('Region'):
                e, j, j1, i, i1 = name.removeprefix('Region').split('_')
                indices = [e, j, i, j1, i1]
                seed = seed_directory/f'eta{e}-alpha{j}-{j1}-mu{i}-{i1}.uvs'
            else:
                e, j, i = name.removeprefix('Cell').split('_')
                indices = [e, j, i]
                seed = seed_directory/f'eta{e}-alpha{j}-mu{i}.uvs'
            after = [arg for module in metadata['predecessors'] for arg in ('--after', module)]
            if metadata.get('leaf_checker') in ('dyadic', 'indexed'):
                after.append('--' + metadata['leaf_checker'])
            floats = ['--float'] if metadata.get('candidates') == 'float' else []
            if floats:
                after.append('--float-candidates')
            if metadata['lanes'] == 2:
                after.append('--two-lanes')
            output = root/f'{name}.lean'
            result = subprocess.run([str(generator),*floats,'--isotropic','--cached',str(seed),str(output),*indices],
                                    text=True,capture_output=True,timeout=600)
            assert result.returncode == 0, result.stdout+result.stderr
            assert Path(str(output)+'.uvs').read_bytes() == seed.read_bytes()
            result = subprocess.run([sys.executable,str(lean.parents[1]/'scripts/shard-albedo-certificate.py'),
                                     str(output),'--lean-dir',str(lean),'--check',*after],
                                    text=True,capture_output=True,timeout=30)
            assert result.returncode == 0, result.stdout+result.stderr
        cases = {
            'analytic': 'UVS1 A',
            'zero_denominator': 'UVS1 U 1 0 L L',
            'outside_split': 'UVS1 U 2 1 L L',
            'trailing': 'UVS1 L L',
            'truncated': 'UVS1 U 1 2 L',
        }
        for name, content in cases.items():
            invalid = root / (name + '.uvs')
            invalid.write_text(content)
            rejected_output = root / (name + '.lean')
            rejected = subprocess.run([str(generator), str(invalid), str(rejected_output), '1', '32', '32'],
                                      text=True, capture_output=True, timeout=60)
            assert rejected.returncode != 0, (name, rejected.stdout, rejected.stderr)
            assert not rejected_output.exists(), name
    print(f'{len(configurations) + len(manifests)} proof artifacts reproduced byte-for-byte; '
          f'{len(cases)} invalid/insufficient seeds rejected')


if __name__ == '__main__':
    main()
