#!/usr/bin/env python3
"""Drive a wave of per-cell albedo certificate generation, sharding and kernel acceptance.

Untrusted source generation only: every emitted leaf theorem is still checked by
the Lean kernel via `lake build MtlxSpec`.  A failed cell is rolled back before
the next one starts, so an interrupted wave leaves a consistent tree.
"""
import argparse
import json
import pathlib
import shutil
import subprocess
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]          # .../main
WORK = ROOT.parent                                            # .../materialx-conformance
LEAN = ROOT / 'verif' / 'lean'
GEN = LEAN / '.lake' / 'build' / 'bin' / 'mtlxspec-albedo-rational-certificate'
SHARD = ROOT / 'scripts' / 'shard-albedo-certificate.py'
WITNESS = ROOT / 'scripts' / 'check-albedo-witness.py'
TRIAGE = WORK / 'review' / 'albedo-triage.json'
PROGRESS = WORK / 'review' / 'wave-progress.json'
TMP = pathlib.Path('/tmp/opencode/wave')
ROOT_LEAN = LEAN / 'MtlxSpec.lean'


def call(cmd, timeout=None, env=None):
    return subprocess.run(cmd, timeout=timeout, capture_output=True, text=True, env=env)


def module_name(e, j, i):
    return f'Cell{e}_{j}_{i}'


def import_line(name):
    return f'import MtlxSpec.AlbedoCertificates.{name}\n'


def add_import(name):
    text = ROOT_LEAN.read_text()
    line = import_line(name)
    if line in text:
        return False
    marker = 'import MtlxSpec.AlbedoCertificates.Cell1_32_32\n'
    assert marker in text, 'certificate import block moved; refusing to guess'
    ROOT_LEAN.write_text(text.replace(marker, line + marker, 1))
    return True


def remove_import(name):
    text = ROOT_LEAN.read_text()
    line = import_line(name)
    if line in text:
        ROOT_LEAN.write_text(text.replace(line, '', 1))


def rollback(name):
    remove_import(name)
    for base in (LEAN / 'MtlxSpec' / 'AlbedoCertificateData' / name,
                 LEAN / 'MtlxSpec' / 'AlbedoCertificates' / (name + '.lean'),
                 LEAN / 'certificates' / 'albedo' / 'shards' / (name + '.json')):
        if base.is_dir():
            shutil.rmtree(base)
        elif base.exists():
            base.unlink()


def load_progress():
    if PROGRESS.exists():
        return json.loads(PROGRESS.read_text())
    return {'accepted': [], 'rejected': []}


def save_progress(p):
    PROGRESS.write_text(json.dumps(p, indent=2, sort_keys=True) + '\n')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bucket', default='loose')
    ap.add_argument('--alpha-min', type=int, default=32)
    ap.add_argument('--mu-min', type=int, default=32)
    ap.add_argument('--max', type=int, default=3)
    ap.add_argument('--depth', type=int, default=12)
    ap.add_argument('--fallback-depth', type=int, default=13)
    ap.add_argument('--gen-timeout', type=int, default=1800)
    ap.add_argument('--build-timeout', type=int, default=3600)
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()

    rows = json.loads(TRIAGE.read_text())['rows']
    candidates = [r for r in rows
                  if r['bucket'] == args.bucket
                  and r['cell'][1] >= args.alpha_min
                  and r['cell'][2] >= args.mu_min]
    progress = load_progress()
    done = set(progress['accepted']) | set(progress['rejected'])
    candidates = [r for r in candidates if tuple(r['cell']) not in done]
    selected = candidates[:args.max]
    print(f'selected {len(selected)} cells from pool {len(candidates)}', flush=True)

    if args.dry_run:
        for r in selected:
            print(' ', r['cell'], r['bucket'])
        return

    TMP.mkdir(parents=True, exist_ok=True)
    for r in selected:
        e, j, i = r['cell']
        name = module_name(e, j, i)
        out = TMP / f'{name}.lean'
        started = time.time()
        print(f'[{name}] generate depth {args.depth}', flush=True)
        ok = False
        for depth in (args.depth, args.fallback_depth):
            result = call(['nice', '-n', '10', str(GEN), '--cached', '--isotropic',
                           f'adaptive:{depth}', str(out), str(e), str(j), str(i)],
                          timeout=args.gen_timeout)
            if result.returncode == 0 and out.exists():
                ok = True
                break
            print(f'[{name}] depth {depth} failed: {result.stderr[-300:]}', flush=True)
        if not ok:
            progress['rejected'].append({'cell': r['cell'], 'reason': 'generation'})
            save_progress(progress)
            continue

        result = call(['python3', str(WITNESS), str(out)])
        if result.returncode != 0:
            print(f'[{name}] witness check failed', flush=True)
            rollback(name)
            progress['rejected'].append({'cell': r['cell'], 'reason': 'witness'})
            save_progress(progress)
            continue

        result = call(['python3', str(SHARD), str(out), '--lean-dir', str(LEAN)])
        if result.returncode != 0:
            print(f'[{name}] shard failed: {result.stderr[-300:]}', flush=True)
            rollback(name)
            progress['rejected'].append({'cell': r['cell'], 'reason': 'shard'})
            save_progress(progress)
            continue

        added = add_import(name)
        result = call(['lake', 'build', 'MtlxSpec'], cwd=str(LEAN), timeout=args.build_timeout)
        elapsed = time.time() - started
        if result.returncode != 0:
            print(f'[{name}] kernel build FAILED after {elapsed:.0f}s', flush=True)
            if added:
                remove_import(name)
            # Keep generated files for diagnosis but do not register them.
            progress['rejected'].append({'cell': r['cell'], 'reason': 'kernel',
                                         'elapsed': round(elapsed, 1)})
        else:
            print(f'[{name}] accepted after {elapsed:.0f}s', flush=True)
            progress['accepted'].append({'cell': r['cell'], 'elapsed': round(elapsed, 1)})
        save_progress(progress)

    print(f'done: {len(progress["accepted"])} accepted, {len(progress["rejected"])} rejected',
          flush=True)


if __name__ == '__main__':
    main()
