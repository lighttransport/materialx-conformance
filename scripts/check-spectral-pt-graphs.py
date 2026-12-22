#!/usr/bin/env python3
"""Check LightRT spectral_pt's compiled material graphs with Lean's GraphProgram.check.

Dumps the value graph and the register program of every node vector and of every MaterialX example
material that spectral_pt accepts, and runs the checker proved in MtlxSpec.Extension.GraphProgram
(check_sound) on them. --self-test also corrupts each instruction and requires a rejection.
Usage: check-spectral-pt-graphs.py --bin <spectral_pt> [--resources <MaterialX>/resources] [--self-test]
Build the checker first: lake build mtlxspec-graph-program (in verif/lean)."""
import argparse, concurrent.futures, subprocess, sys, tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
ap = argparse.ArgumentParser()
ap.add_argument('--bin', type=Path, required=True)
ap.add_argument('--resources', type=Path)
ap.add_argument('--self-test', action='store_true')
a = ap.parse_args()
checker = root/'verif/lean/.lake/build/bin/mtlxspec-graph-program'
binary = a.bin.resolve()

def dump(job):
    name, args = job
    p = subprocess.run([binary, *args], capture_output=True, text=True)
    why = next((l for l in p.stderr.splitlines() if l.startswith('error:')), '')
    return name, p.returncode, why, p.stdout

with tempfile.TemporaryDirectory() as d:
    d = Path(d)
    jobs = [('nodes', ['--check-nodes', 'cpu', d/'nodes'])]
    if a.resources:
        for m in sorted((a.resources/'Materials/Examples').glob('*/*.mtlx')):
            geom = 'chess_set.glb' if 'chess' in m.name else 'shaderball.glb'
            jobs.append((m.stem, ['--check-graph', a.resources/'Geometry'/geom, m, 'cpu', d/m.stem]))
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        results = list(pool.map(dump, jobs))
    bad = 0
    for name, code, why, out in results:
        if why:
            print(f'not compiled: {name}: {why[7:]}')
        elif code:
            bad += 1
            print(f'FAIL {name}\n{out}')
    files = [d/n for n, code, why, _ in results if not code and not why]
    p = subprocess.run([checker, *(['--self-test'] if a.self_test else []), *files])
    print(f'{len(files)} documents checked')
    sys.exit(p.returncode or bad != 0)
