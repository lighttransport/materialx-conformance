#!/usr/bin/env python3
"""T1.1b: retry failed tight cells at deeper adaptive search (generation only)."""
import json
import pathlib
import re
import resource
import subprocess
import time

ROOT = pathlib.Path('/home/syoyo/work/materialx-conformance')
GEN = ROOT / 'main/verif/lean/.lake/build/bin/mtlxspec-albedo-rational-certificate'
TMP = pathlib.Path('/tmp/opencode/t11b')
PILOT = ROOT / 'review/tight-pilot.md'
REPORT = ROOT / 'review/tight-retry.md'
TMP.mkdir(parents=True, exist_ok=True)

text = PILOT.read_text()
failed = [tuple(map(int, m)) for m in re.findall(r'^\| \[(\d+), (\d+), (\d+)\] \| \w+ \| FAIL', text, re.M)]
print('retry cells', failed, flush=True)

rows = []
for idx, (e, j, i) in enumerate(failed, 1):
    name = f'Cell{e}_{j}_{i}'
    for depth in (14, 15):
        out = TMP / f'{name}_d{depth}.lean'
        t0 = time.time()
        cmd = f'ulimit -v 12000000; nice -n 10 {GEN} --cached --isotropic adaptive:{depth} {out} {e} {j} {i}'
        try:
            r = subprocess.run(['bash', '-c', cmd], capture_output=True, text=True, timeout=2400)
        except subprocess.TimeoutExpired:
            print(f'[{idx}/{len(failed)}] {name} d{depth} TIMEOUT', flush=True)
            continue
        sec = round(time.time() - t0, 1)
        if r.returncode == 0:
            leaves = out.read_text().count('noncomputable def checkedLeaf') if out.exists() else 0
            print(f'[{idx}/{len(failed)}] {name} d{depth} SUCCESS {sec}s leaves={leaves}', flush=True)
            rows.append({'cell': [e, j, i], 'depth': depth, 'ok': True,
                         'sec': sec, 'leaves': leaves})
            break
        print(f'[{idx}/{len(failed)}] {name} d{depth} FAIL {sec}s', flush=True)
        rows.append({'cell': [e, j, i], 'depth': depth, 'ok': False, 'sec': sec})

ok = sum(r['ok'] for r in rows if r['depth'] == rows[[x['cell'] for x in rows].index(r['cell'])]['depth']) if rows else 0
closed_cells = len({tuple(r['cell']) for r in rows if r['ok']})
lines = ['# T1.1b tight-cell deep retry', '',
         f'- retried cells: {len(failed)}',
         f'- closed at depth 14 or 15: {closed_cells}/{len(failed)}', '',
         '| cell | depth | result | seconds | leaves |', '|---|---:|---|---:|---:|']
for r in rows:
    lines.append(f'| {r["cell"]} | {r["depth"]} | {"ok" if r["ok"] else "FAIL"} | {r["sec"]} | {r.get("leaves","-")} |')
REPORT.write_text('\n'.join(lines) + '\n')
print(f'retry done: {closed_cells}/{len(failed)} closed', flush=True)
