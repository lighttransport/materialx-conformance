#!/usr/bin/env python3
"""Certify every useful cell of one albedo table row: search, replay, shard, kernel check.

Untrusted source generation only; the Lean kernel accepts or rejects every emitted leaf.

1. Search (parallel): `--float` adaptive search per cell, depth 12, then 14 for cells that
   fail; it writes the cell's seed (`.uvs`). Float candidates only choose the subdivision.
2. Replay (parallel): the seed is replayed with `--float` candidates, as
   `regenerate-albedo-certificates.py` does for a manifest recording `candidates: float`, so
   the committed shard manifest reproduces. (The exact binary32 exporter gives looser ranges, so
   a tree found with float candidates can fall short when replayed with it.)
3. Shard with indexed leaves, copy the seed to `certificates/albedo/`, add the cell's import
   to `MtlxSpec.lean`, and kernel-check the new cells one `lake build` at a time.

Resources (see README, "Resource limits"): everything runs pinned to `--jobs` CPUs (default
`LEAN_CPUS`, else half the physical cores) with `taskset`, under a `LEAN_MEM_GB` (default 16)
memory cap when `systemd-run --user` works. Lake has no job limit of its own, so cells are built
one at a time: a cell has about 14 chunks of about 0.5 GB private memory each (the Mathlib oleans
are shared), which keeps a build under about 10 GB.

Cells that already have a shard manifest are skipped. Cells that fail every search depth stay
oracle data and are listed at the end.
"""
import argparse
import concurrent.futures as cf
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'verif/lean'
GENERATOR = LEAN / '.lake/build/bin/mtlxspec-albedo-rational-certificate'
SHARD = ROOT / 'scripts/shard-albedo-certificate.py'


def physical_cores():
    try:
        out = subprocess.run(['lscpu', '-p=core,socket'], capture_output=True, text=True, check=True).stdout
        return len({line for line in out.splitlines() if not line.startswith('#')})
    except (OSError, subprocess.CalledProcessError):
        return os.cpu_count() or 2


def default_cpus():
    return int(os.environ.get('LEAN_CPUS') or max(1, physical_cores() // 2))


def useful_cells(e, j):
    manifest = json.loads((LEAN / 'certificates/albedo/installed-manifest.json').read_text())
    return [entry['cell'][2] for entry in manifest['useful_entries']
            if entry['cell'][0] == e and entry['cell'][1] == j]


PIN = []


def search(work, e, j, i, depths, timeout):
    for depth in depths:
        out = work / f'search_{e}_{j}_{i}.lean'
        result = subprocess.run([*PIN, str(GENERATOR), '--float', '--cached', '--isotropic', f'adaptive:{depth}',
                                 str(out), str(e), str(j), str(i)],
                                capture_output=True, text=True, timeout=timeout)
        if result.returncode == 0:
            return i, depth, out.with_name(out.name + '.uvs')
    return i, None, None


def replay(work, e, j, i, seed):
    out = work / f'Cell{e}_{j}_{i}.lean'
    subprocess.run([*PIN, str(GENERATOR), '--float', '--isotropic', '--cached', str(seed), str(out), str(e), str(j), str(i)],
                   check=True, capture_output=True, text=True)
    subprocess.run([sys.executable, str(SHARD), str(out), '--lean-dir', str(LEAN), '--indexed', '--float-candidates'],
                   check=True, capture_output=True, text=True)
    shutil.copyfile(seed, LEAN / f'certificates/albedo/eta{e}-alpha{j}-mu{i}.uvs')
    return i


def add_imports(modules):
    path = LEAN / 'MtlxSpec.lean'
    lines = path.read_text().splitlines(keepends=True)
    present = {line.strip() for line in lines}
    new = [f'import {m}\n' for m in modules if f'import {m}' not in present]
    last = max(k for k, line in enumerate(lines) if line.startswith('import MtlxSpec.AlbedoCertificates.'))
    path.write_text(''.join(lines[:last + 1] + new + lines[last + 1:]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('e', type=int)
    parser.add_argument('j', type=int)
    parser.add_argument('--cells', type=int, nargs='*', help='default: every useful cell of the row')
    parser.add_argument('--jobs', type=int, default=default_cpus(),
                        help='CPUs to use (default: LEAN_CPUS, else half the physical cores)')
    parser.add_argument('--mem-gb', type=int, default=int(os.environ.get('LEAN_MEM_GB', 16)),
                        help='memory cap in GB for generators and lake (default: LEAN_MEM_GB, else 16)')
    parser.add_argument('--depths', default='12,14')
    parser.add_argument('--timeout', type=int, default=1800, help='seconds per search attempt')
    parser.add_argument('--no-build', action='store_true')
    parser.add_argument('--search-only', action='store_true',
                        help='only search and copy each seed to certificates/albedo/ (for '
                             'scripts/certify-albedo-rocq.py); no shards, imports or build')
    args = parser.parse_args()
    e, j = args.e, args.j
    PIN[:] = []
    if shutil.which('systemd-run') and subprocess.run(
            ['systemd-run', '--user', '--scope', '--quiet', 'true'], capture_output=True).returncode == 0:
        PIN.extend(['systemd-run', '--user', '--scope', '--quiet', '-p', f'MemoryMax={args.mem_gb}G',
                    '-p', 'MemorySwapMax=0'])
    if shutil.which('taskset'):
        PIN.extend(['taskset', '-c', f'0-{args.jobs - 1}'])
    cells = args.cells or useful_cells(e, j)
    cells = [i for i in cells if not (LEAN / f'certificates/albedo/shards/Cell{e}_{j}_{i}.json').exists()
             and not (args.search_only and (LEAN / f'certificates/albedo/eta{e}-alpha{j}-mu{i}.uvs').exists())]
    depths = [int(d) for d in args.depths.split(',')]
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='albedo-row-') as directory:
        work = Path(directory)
        with cf.ThreadPoolExecutor(args.jobs) as pool:
            found = list(pool.map(lambda i: search(work, e, j, i, depths, args.timeout), cells))
        failed = sorted(i for i, depth, _ in found if depth is None)
        ok = sorted((i, seed) for i, depth, seed in found if depth is not None)
        t_search = time.monotonic() - start
        print(f'search: {len(ok)} of {len(cells)} cells in {t_search:.0f} s; failed: {failed}', flush=True)
        if args.search_only:
            for i, seed in ok:
                shutil.copyfile(seed, LEAN / f'certificates/albedo/eta{e}-alpha{j}-mu{i}.uvs')
            print(f'row e={e} j={j}: {len(ok)} seeds written, {len(failed)} failed {failed}')
            return
        with cf.ThreadPoolExecutor(args.jobs) as pool:
            list(pool.map(lambda item: replay(work, e, j, *item), ok))
    t_replay = time.monotonic() - start - t_search
    print(f'replay and shard: {t_replay:.0f} s', flush=True)
    modules = [f'MtlxSpec.AlbedoCertificates.Cell{e}_{j}_{i}' for i, _ in ok]
    add_imports(modules)
    if not args.no_build and modules:
        build = time.monotonic()
        for module in modules:
            subprocess.run([*PIN, 'lake', 'build', module], cwd=LEAN, check=True)
        print(f'kernel: {time.monotonic() - build:.0f} s', flush=True)
    print(f'row e={e} j={j}: {len(ok)} cells certified, {len(failed)} left as oracle data {failed}; '
          f'total {time.monotonic() - start:.0f} s')


if __name__ == '__main__':
    main()
