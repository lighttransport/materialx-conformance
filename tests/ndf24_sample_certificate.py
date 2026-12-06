#!/usr/bin/env python3
"""Recompute a width-certified discrete-grid NDF factory in Lean and native C."""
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
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    expected=subprocess.run([str(args.oracle),'--certificate','15'],check=True,stdout=subprocess.PIPE).stdout
    tag,count,lower,upper,certified=expected.decode().split()
    count,lower,upper,certified=map(int,[count,lower,upper,certified])
    scale=2**48
    if tag!='N' or count!=32768 or certified!=1 or not 0<=lower<=upper<=scale or 5000*(upper-lower)>scale:
        raise RuntimeError('genuine concrete NDF enclosure failed acceptance')
    print(f'Lean certificate: [{lower},{upper}]/{scale}, width={float(Fraction(upper-lower,scale)):.17g}',flush=True)
    with tempfile.TemporaryDirectory(prefix='ndf-certificate-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_bounds.c','verified_ranges.c',
                'verified_fixed.c','verified_normal.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'certificate-{index}-{variant}'
                subprocess.run([cc,'-std=c11','-DNDF_GRID24=1',*flags,'-fno-fast-math','-frounding-math','-ffp-contract=off',
                    '-I',str(source),str(Path(__file__).with_name('ndf_sampling_replay.c')),
                    *map(str,inputs),'-lm','-o',str(binary)],check=True)
                actual=subprocess.run([str(binary),'--certificate','15'],check=True,stdout=subprocess.PIPE).stdout
                if actual!=expected:raise RuntimeError(f'full factory drift in {source}, {variant}')
    print('PASS: exact full concrete NDF factory agrees in both native trees, optimized/UBSan')
    return 0


if __name__=='__main__':raise SystemExit(main())
