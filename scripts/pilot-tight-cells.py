#!/usr/bin/env python3
"""T1.1 pilot: generation and kernel acceptance for a sample of tight cells.

Generation is attempted for every sampled cell.  Kernel acceptance is attempted
for at most --kernel-max cells per regime (alpha>15 and alpha<=15), to bound the
wall-clock cost of the pilot.  Every kernel failure is rolled back.
"""
import argparse
import json
import pathlib
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
WORK = ROOT.parent
LEAN = ROOT / 'verif' / 'lean'
SAMPLES = pathlib.Path('/tmp/opencode/t11-samples.json')
REPORT = WORK / 'review' / 'tight-pilot.md'
TMP = pathlib.Path('/tmp/opencode/t11')

import importlib.util
_spec = importlib.util.spec_from_file_location('wave', ROOT / 'scripts' / 'certify-albedo-wave.py')
wave = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(wave)


def build(ulimit_kb, timeout, cmd):
    prefix = f'ulimit -v {ulimit_kb}; ' if ulimit_kb else ''
    script = prefix + ' '.join(str(c) for c in cmd)
    import subprocess
    return subprocess.run(['bash', '-c', script], timeout=timeout,
                          capture_output=True, text=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--kernel-max', type=int, default=2)
    ap.add_argument('--gen-timeout', type=int, default=180)
    ap.add_argument('--build-timeout', type=int, default=2400)
    args = ap.parse_args()

    cells = [tuple(x) for x in json.loads(SAMPLES.read_text())]
    TMP.mkdir(parents=True, exist_ok=True)
    rows = []
    kernel_done = {'hi': 0, 'lo': 0}

    for e, j, i in cells:
        regime = 'hi' if j > 15 else 'lo'
        name = f'Cell{e}_{j}_{i}'
        out = TMP / f'{name}.lean'
        t0 = time.time()
        gen = build(12000000, args.gen_timeout,
                    ['nice', '-n', '10', str(wave.GEN), '--cached', '--isotropic',
                     'adaptive:10', str(out), str(e), str(j), str(i)])
        gen_sec = time.time() - t0
        rec = {'cell': [e, j, i], 'regime': regime, 'gen_ok': gen.returncode == 0,
               'gen_sec': round(gen_sec, 1), 'kernel': 'not attempted', 'kernel_sec': None}
        if gen.returncode != 0:
            rec['gen_error'] = gen.stderr.strip().splitlines()[-1][:200] if gen.stderr.strip() else ''
            print(f'[{name}] generation failed in {gen_sec:.0f}s: {rec["gen_error"]}', flush=True)
            rows.append(rec)
            continue
        leaves = out.read_text().count('noncomputable def checkedLeaf') if out.exists() else 0
        rec['leaves'] = leaves
        print(f'[{name}] generated {leaves} leaves in {gen_sec:.0f}s', flush=True)

        if kernel_done[regime] >= args.kernel_max:
            rows.append(rec)
            continue
        kernel_done[regime] += 1

        s = build(0, 120, ['python3', str(wave.SHARD), str(out), '--lean-dir', str(LEAN)])
        if s.returncode != 0:
            rec['kernel'] = 'shard failed'
            wave.rollback(name)
            rows.append(rec)
            continue
        added = wave.add_import(name)
        t1 = time.time()
        b = build(0, args.build_timeout, ['nice', '-n', '15', 'lake', 'build', 'MtlxSpec'])
        ksec = time.time() - t1
        rec['kernel_sec'] = round(ksec, 1)
        if b.returncode != 0:
            rec['kernel'] = 'FAILED'
            if added:
                wave.remove_import(name)
            wave.rollback(name)
            print(f'[{name}] kernel FAILED after {ksec:.0f}s', flush=True)
        else:
            rec['kernel'] = 'accepted'
            print(f'[{name}] kernel accepted after {ksec:.0f}s', flush=True)
        rows.append(rec)

    gen_ok = sum(r['gen_ok'] for r in rows)
    ker_ok = sum(r['kernel'] == 'accepted' for r in rows)
    lines = ['# T1.1 tight-cell pilot', '',
             f'- sampled: {len(cells)} (hi=alpha>15: {sum(r["regime"]=="hi" for r in rows)}, '
             f'lo=alpha<=15: {sum(r["regime"]=="lo" for r in rows)})',
             f'- generation accepted: {gen_ok}/{len(rows)}',
             f'- kernel accepted: {ker_ok}/{sum(r["kernel"] not in ("not attempted",) for r in rows)}', '',
             '| cell | regime | gen | gen s | leaves | kernel | kernel s | note |',
             '|---|---|---|---:|---:|---|---:|---|']
    for r in rows:
        lines.append('| {} | {} | {} | {} | {} | {} | {} | {} |'.format(
            r['cell'], r['regime'], 'ok' if r['gen_ok'] else 'FAIL', r['gen_sec'],
            r.get('leaves', '-'), r['kernel'], r['kernel_sec'] or '-',
            r.get('gen_error', '')[:60]))
    REPORT.write_text('\n'.join(lines) + '\n')
    print(f'pilot done: gen {gen_ok}/{len(rows)}, kernel {ker_ok}', flush=True)


if __name__ == '__main__':
    main()
