#!/usr/bin/env python3
"""Recompute a width-certified normalized-geometry factory in Lean and native C."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    ap.add_argument('--expected',type=Path,help='reuse an independently completed Lean oracle output')
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    expected=args.expected.read_bytes() if args.expected else subprocess.run([str(args.oracle),'--certificate','16'],check=True,stdout=subprocess.PIPE).stdout
    tag,count,lower,upper,certified=expected.decode().split()
    count,lower,upper,certified=map(int,[count,lower,upper,certified])
    scale=2**48
    if tag!='G' or count!=65536 or certified!=1 or not 0<=lower<=upper<=scale or 5000*(upper-lower)>scale:
        raise RuntimeError('genuine concrete NDF enclosure failed acceptance')
    print(f'Expected certificate: [{lower},{upper}]/{scale}, width={float(Fraction(upper-lower,scale)):.17g}',flush=True)
    with tempfile.TemporaryDirectory(prefix='ndf-certificate-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_bounds.c','verified_ranges.c',
                'verified_fixed.c','verified_normal.c','verified_math.c','verified_direction.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'certificate-{index}-{variant}'
                subprocess.run([cc,'-std=c11','-DNDF_GRID24=1',*flags,'-fno-fast-math','-frounding-math','-ffp-contract=off',
                    '-I',str(source),str(Path(__file__).with_name('geometry_albedo_replay.c')),
                    *map(str,inputs),'-lm','-o',str(binary)],check=True)
                actual=subprocess.run([str(binary),'--certificate','16'],check=True,stdout=subprocess.PIPE).stdout
                if actual!=expected:raise RuntimeError(f'full factory drift in {source}, {variant}')
    print('PASS: exact full normalized-geometry factory agrees in both native trees, optimized/UBSan')
    return 0


if __name__=='__main__':raise SystemExit(main())
