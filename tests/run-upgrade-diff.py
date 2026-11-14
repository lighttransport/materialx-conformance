#!/usr/bin/env python3
"""Compare LightUSD and reference MaterialX legacy document upgrades."""
import argparse
import difflib
import os
import re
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
    ap.add_argument('--corpus', action='append', default=[],
                    help='directory of .mtlx documents also compared as claimed-legacy variants')
    ap.add_argument('--variants', default='22,25,36,37,38',
                    help='claimed minor versions for the corpus variants')
    ap.add_argument('--allowlist', default='', help='file of label lines that may differ')
    ap.add_argument('--tmpdir', default='')
    ap.add_argument('--fixtures', action='append', default=[],
                    help='directory of synthetic legacy .mtlx fixtures compared as authored')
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

    # Synthetic legacy fixtures: authored constructs for upgrade rules that no corpus
    # document exercises. Known divergences are listed in --allowlist (a ratchet:
    # an allowlisted fixture that becomes identical must be removed from the list).
    allowed_fx = set()
    if args.allowlist and Path(args.allowlist).is_file():
        allowed_fx = {l.strip() for l in Path(args.allowlist).read_text().splitlines()
                      if l.strip() and not l.startswith('#')}
    fx_total = fx_fail = fx_allowed = 0
    for d in args.fixtures:
        for fixture in sorted(Path(d).glob('*.mtlx')):
            lu = run([args.lmtlxinfo, '--upgrade'] + libargs + [str(fixture)])
            orc = run([args.oracle_python, args.oracle_script, '--upgrade'] + libargs + [str(fixture)], env=env)
            fx_total += 1
            same = lu.returncode == orc.returncode and (lu.returncode or lu.stdout == orc.stdout)
            if same and fixture.name in allowed_fx:
                print(f'{fixture.name}: allowlisted but now identical (remove from allowlist)')
                fx_fail += 1
            elif same:
                print(f'{fixture.name}: identical')
            elif fixture.name in allowed_fx:
                fx_allowed += 1
                print(f'{fixture.name}: known divergence (allowlisted)')
            else:
                fx_fail += 1
                print(f'{fixture.name}: upgraded dump differs')
                for line in list(difflib.unified_diff(orc.stdout.splitlines(), lu.stdout.splitlines(),
                                                      fromfile='reference', tofile='LightUSD', lineterm=''))[:40]:
                    print('  ' + line)
    print(f'synthetic legacy fixtures: {fx_total} compared, {fx_fail} unexpected, {fx_allowed} allowlisted')
    failures += fx_fail

    # Corpus variants: each current-version document re-labelled as an older
    # version (22/25/36/37/38), upgraded by both implementations and compared.
    # The same upgrade rules must apply to the same content, whatever its origin.
    allowed = set()
    if args.allowlist and Path(args.allowlist).is_file():
        allowed = {l.strip() for l in Path(args.allowlist).read_text().splitlines()
                   if l.strip() and not l.startswith('#')}
    docs = []
    for d in args.corpus:
        docs += sorted(p for p in Path(d).rglob('*.mtlx') if 'upgrade' not in p.parts)
    import tempfile
    variant_total = variant_fail = variant_allowed = 0
    stale = set(allowed)
    with tempfile.TemporaryDirectory(prefix='upgrade-variants-') as tmp:
        for doc in docs:
            text = doc.read_text(encoding='utf-8', errors='replace')
            if 'xi:include' in text or '<xi:' in text:
                continue  # include resolution is covered by the dump differential
            m = re.search(r'(<materialx\b[^>]*\bversion=")1\.(\d+)(")', text)
            if not m:
                continue
            for minor in args.variants.split(','):
                variant = tmp + '/' + doc.stem + f'.v{minor}.mtlx'
                Path(variant).write_text(text[:m.start(2)] + minor + text[m.end(2):], encoding='utf-8')
                label = f'{doc.name}@1.{minor}'
                lu = run([args.lmtlxinfo, '--upgrade'] + libargs + [variant])
                orc = run([args.oracle_python, args.oracle_script, '--upgrade'] + libargs + [variant], env=env)
                variant_total += 1
                if lu.returncode != orc.returncode or (not lu.returncode and lu.stdout != orc.stdout):
                    if label in allowed:
                        variant_allowed += 1
                        stale.discard(label)
                    else:
                        variant_fail += 1
                        print(f'{label}: upgrade differs (LightUSD rc={lu.returncode}, reference rc={orc.returncode})')
                elif label in allowed:
                    print(f'{label}: allowlisted but now identical (remove from allowlist)')
                    variant_fail += 1
                    stale.discard(label)
    print(f'corpus upgrade variants: {variant_total} compared, {variant_fail} unexpected, '
          f'{variant_allowed} allowlisted')
    return 1 if (failures or variant_fail) else 0


if __name__ == '__main__':
    sys.exit(main())
