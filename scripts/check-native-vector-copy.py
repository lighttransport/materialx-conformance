#!/usr/bin/env python3
"""Check that the native consumers compile the canonical committed vector bytes."""
import argparse
from pathlib import Path
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lightusd', type=Path)
parser.add_argument('--lightrt', type=Path)
args = parser.parse_args()
canonical = Path(__file__).resolve().parents[1] / 'tests/generated/lean'
# canonical file -> copies that must be byte-identical
copies = []
if args.lightusd:
    for name in ('mtlx-name.inc', 'mtlx-value.inc', 'mtlx-doc.inc'):
        copies.append((name, args.lightusd / 'tests/core/generated/lean-mtlx' / name))
    copies.append(('mtlx-eval-approx.inc',
                   args.lightusd / 'tests/core/generated/lean-mtlx' / 'mtlx-eval-approx.inc'))
    copies.append(('mtlx-stdlib-defs.inc',
                   args.lightusd / 'src/external/lightrt/mtlxrender/mtlx_stdlib_defs.inc'))
    copies.append(('mtlx-stdlib-geomprops.inc',
                   args.lightusd / 'src/core/generated/mtlx-stdlib-geomprops.inc'))
    copies.append(('mtlx-stdlib-geomprops.inc',
                   args.lightusd / 'src/external/lightrt/mtlxrender/mtlx_stdlib_geomprops.inc'))
if args.lightrt:
    copies.append(('mtlx-eval.inc', args.lightrt / 'examples/mtlxrender/tests/generated/mtlx-eval.inc'))
    copies.append(('mtlx-eval-approx.inc', args.lightrt / 'examples/mtlxrender/tests/generated/mtlx-eval-approx.inc'))
    copies.append(('bsdf-response.inc', args.lightrt / 'examples/mtlxrender/tests/generated/bsdf-response.inc'))
    copies.append(('lightbsdf.inc', args.lightrt / 'examples/mtlxrender/tests/generated/lightbsdf.inc'))
    copies.append(('mtlx-stdlib-defs.inc', args.lightrt / 'examples/mtlxrender/mtlx_stdlib_defs.inc'))
    copies.append(('mtlx-stdlib-geomprops.inc', args.lightrt / 'examples/mtlxrender/mtlx_stdlib_geomprops.inc'))
if not copies:
    parser.exit(77, 'no implementation given\n')
problems = [str(dst) for name, dst in copies
            if not dst.is_file() or dst.read_bytes() != (canonical / name).read_bytes()]
if problems:
    parser.exit(1, 'Native vector copy missing or stale: ' + ', '.join(sorted(problems)) + '\n')
print(f'Native vector copy: {len(copies)} copies agree with the canonical files')
