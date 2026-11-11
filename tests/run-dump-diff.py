#!/usr/bin/env python3
"""Three-way differential test of the canonical resolved-document dump.

For every .mtlx file under the given roots the dump is produced by
  * the Lean model           (mtlxspec-check-corpus),
  * LightUSD                 (lmtlxinfo),
  * the reference MaterialX  (tests/oracle_dump.py on the pinned wheel),
and compared byte for byte.

Lean vs LightUSD must agree on every file. Lean vs reference differences are
only tolerated for files listed in the allowlist (one `path  # reason` per
line, path relative to its root); an allowlisted file that now agrees is
reported so the list can shrink. Exit code 77 = required tool not available.
"""
import argparse
import os
import subprocess
import sys
from pathlib import Path


def run(cmd, env=None):
    p = subprocess.run(cmd, capture_output=True, text=True, env=env)
    return p.returncode, p.stdout, p.stderr.strip().split('\n')[-1][:200]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean', required=True)
    ap.add_argument('--lmtlxinfo', default='')
    ap.add_argument('--oracle-python', default='')
    ap.add_argument('--oracle-path', default='')
    ap.add_argument('--lib', action='append', default=[])
    ap.add_argument('--root', action='append', default=[])
    ap.add_argument('--allowlist', default='')
    ap.add_argument('--require-lightusd', action='store_true')
    ap.add_argument('--require-oracle', action='store_true')
    ap.add_argument('--verbose', action='store_true')
    args = ap.parse_args()

    have_lusd = bool(args.lmtlxinfo) and os.access(args.lmtlxinfo, os.X_OK)
    have_oracle = bool(args.oracle_python) and Path(args.oracle_path, 'MaterialX').is_dir()
    if not os.access(args.lean, os.X_OK):
        print(f'missing Lean checker: {args.lean}')
        return 77
    if (args.require_lightusd and not have_lusd) or (args.require_oracle and not have_oracle):
        print('required implementation not available')
        return 77
    if not have_lusd and not have_oracle:
        print('neither LightUSD nor the oracle is available')
        return 77

    allow = {}
    if args.allowlist and Path(args.allowlist).is_file():
        for line in Path(args.allowlist).read_text().split('\n'):
            line = line.strip()
            if line and not line.startswith('#'):
                path, _, reason = line.partition('#')
                allow[path.strip()] = reason.strip()

    here = Path(__file__).resolve().parent
    env = dict(os.environ, PYTHONPATH=args.oracle_path)
    libargs = []
    for lib in args.lib:
        libargs += ['--lib', lib]

    files = []
    for root in args.root:
        rootp = Path(root)
        for f in sorted(rootp.rglob('*.mtlx')):
            files.append((str(f.relative_to(rootp)), f))

    n = lusd_same = lusd_diff = orc_same = orc_diff = orc_allowed = stale = lean_err = 0
    failures = []
    for rel, f in files:
        # A library listed with --lib is not also imported into itself.
        la = []
        for i in range(0, len(libargs), 2):
            if Path(libargs[i + 1]).resolve() != f.resolve():
                la += libargs[i:i + 2]
        n += 1
        rc, lean_out, lean_msg = run([args.lean] + la + [str(f)])
        lean_res = lean_out if rc == 0 else f'<error>'
        if rc != 0:
            lean_err += 1
        if have_lusd:
            rc2, out2, msg2 = run([args.lmtlxinfo] + la + [str(f)])
            res2 = out2 if rc2 == 0 else '<error>'
            if res2 == lean_res:
                lusd_same += 1
            else:
                lusd_diff += 1
                failures.append(f'LightUSD differs from the model: {rel} ({lean_msg} | {msg2})')
        if have_oracle:
            rc3, out3, msg3 = run([args.oracle_python, str(here / 'oracle_dump.py')] + la + [str(f)], env)
            res3 = out3 if rc3 == 0 else '<error>'
            if res3 == lean_res:
                orc_same += 1
                if rel in allow:
                    stale += 1
                    print(f'  stale allowlist entry (now agrees): {rel}')
            elif rel in allow:
                orc_allowed += 1
                if args.verbose:
                    print(f'  allowed: {rel}  # {allow[rel]}')
            else:
                orc_diff += 1
                failures.append(f'reference differs from the model: {rel} ({lean_msg} | {msg3})')

    print(f'dump diff: {n} files; model errors {lean_err}')
    if have_lusd:
        print(f'  LightUSD vs model:   {lusd_same} identical, {lusd_diff} different')
    if have_oracle:
        print(f'  reference vs model:  {orc_same} identical, {orc_allowed} allowlisted, '
              f'{orc_diff} unexpected, {stale} stale allowlist entries')
    for line in failures[:60]:
        print('  ' + line)
    return 1 if failures or stale else 0


if __name__ == '__main__':
    sys.exit(main())
