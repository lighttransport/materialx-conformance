#!/usr/bin/env python3
"""Compare LightUSD and reference MaterialX legacy document upgrades."""
import argparse
import difflib
import os
import subprocess
import sys
from pathlib import Path


def run(cmd, env=None):
    return subprocess.run(cmd, capture_output=True, text=True, env=env)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lmtlxinfo', required=True)
    ap.add_argument('--oracle-python', default='')
    ap.add_argument('--oracle-path', default='')
    ap.add_argument('--materialx-root', required=True)
    ap.add_argument('--oracle-script', required=True)
    ap.add_argument('--lib', action='append', default=[])
    args = ap.parse_args()

    if not os.access(args.lmtlxinfo, os.X_OK):
        print(f'missing LightUSD dumper: {args.lmtlxinfo}')
        return 77
    if (not args.oracle_python or not Path(args.oracle_path, 'MaterialX').is_dir()):
        print('reference MaterialX oracle is not available')
        return 77

    fixture_dir = Path(args.materialx_root) / 'resources/Materials/TestSuite/stdlib/upgrade'
    fixtures = [fixture_dir / f'syntax_1_{minor}.mtlx' for minor in (22, 25, 36, 37, 38)]
    missing = [str(path) for path in fixtures if not path.is_file()]
    if missing:
        print('missing legacy upgrade fixture(s): ' + ', '.join(missing))
        return 77

    libargs = [item for lib in args.lib for item in ('--lib', lib)]
    env = dict(os.environ, PYTHONPATH=args.oracle_path)
    failures = 0
    for fixture in fixtures:
        lightusd = run([args.lmtlxinfo, '--upgrade'] + libargs + [str(fixture)])
        oracle = run([args.oracle_python, args.oracle_script, '--upgrade'] +
                     libargs + [str(fixture)], env=env)
        label = fixture.name
        if lightusd.returncode or oracle.returncode:
            failures += 1
            print(f'{label}: command failed (LightUSD={lightusd.returncode}, '
                  f'reference={oracle.returncode})')
            print('  LightUSD: ' + lightusd.stderr.strip().split('\n')[-1])
            print('  reference: ' + oracle.stderr.strip().split('\n')[-1])
            continue
        if lightusd.stdout != oracle.stdout:
            failures += 1
            print(f'{label}: upgraded dump differs')
            diff = difflib.unified_diff(oracle.stdout.splitlines(),
                                        lightusd.stdout.splitlines(),
                                        fromfile='reference', tofile='LightUSD',
                                        lineterm='')
            for line in list(diff)[:80]:
                print('  ' + line)
        else:
            print(f'{label}: identical')

    print(f'legacy upgrade diff: {len(fixtures)} documents, {failures} differences')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
