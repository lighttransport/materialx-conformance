#!/usr/bin/env python3
"""Strict local NDF directions: exact Lean/native replay and rational norm checks."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def value(bits):return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    rows=subprocess.run([str(args.oracle)],check=True,stdout=subprocess.PIPE).stdout
    count=0;max_norm=Fraction(0);max_cosine=Fraction(0)
    for line in rows.decode().splitlines():
        tag,*fields=line.split()
        if tag=='B':
            lo,hi,ol,oh=map(int,fields)
            if not 0<=value(ol)<=value(oh)<=1:raise RuntimeError('inflated box not finite unit')
            if lo&0x7fffffff<0x7f800000 and hi&0x7fffffff<0x7f800000 and value(lo)<=value(hi):
                lower=max(Fraction(0),min(Fraction(1),value(lo)-Fraction(1,2**17)))
                upper=max(Fraction(0),min(Fraction(1),value(hi)+Fraction(1,2**17)))
                if value(ol)>lower or value(oh)<upper:raise RuntimeError('inflated box lost exact tube')
            continue
        if tag!='D':raise RuntimeError('unknown oracle row')
        alpha,azimuth,radial,rx,ry,rz,x,y,z,c=map(int,fields)
        raw=sum(value(v)**2 for v in (rx,ry,rz));norm=sum(value(v)**2 for v in (x,y,z))
        error=abs(value(c)-value(rz))
        if not 0<=value(rz)<=1 or not 0<=value(c)<=1 or abs(raw-1)>Fraction(11,2**21) or \
                abs(norm-1)>Fraction(1,2**15) or error>Fraction(1,2**17):
            raise RuntimeError('exact local direction/cosine bound failed')
        max_norm=max(max_norm,abs(norm-1));max_cosine=max(max_cosine,error);count+=1
    print(f'PASS: {count} exact norm/cosine bounds; observed maxima {float(max_norm):.9g}, {float(max_cosine):.9g}',flush=True)
    with tempfile.TemporaryDirectory(prefix='ndf-direction-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'direction-{index}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('ndf_direction_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
