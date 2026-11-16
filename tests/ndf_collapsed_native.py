#!/usr/bin/env python3
"""Replay rounded-square NDF collapse against Lean and exact rounded-slope thresholds."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

def value(x):
    return Fraction(struct.unpack('<f',struct.pack('<I',x))[0])

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args()
    rows=subprocess.run([str(args.oracle)],check=True,stdout=subprocess.PIPE).stdout
    accepted=0
    for line in rows.decode().splitlines():
        a,w,collapsed,cosine,radius=map(int,line.split())
        magnitude=a&0x7fffffff
        finite=magnitude<0x7f800000
        nonnegative=not(a&0x80000000) or magnitude==0
        expected=finite and nonnegative and value(a)<=1 and value(a)**2<=Fraction(1,2**25)+Fraction(1,2**49)
        assert bool(collapsed)==bool(expected),(a,collapsed,expected)
        if collapsed:
            assert cosine==0x3f800000 and radius==0
            accepted+=1
    assert accepted
    cc=shutil.which('cc')
    if not cc:return 77
    with tempfile.TemporaryDirectory(prefix='ndf-collapsed-') as tmp:
        for i,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for name,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(tmp)/f'replay-{i}-{name}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('ndf_collapsed_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    print(f'PASS: {accepted} exact rational rounded-slope/tie classification checks')
    return 0
if __name__=='__main__':raise SystemExit(main())
