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
    rows=subprocess.run([str(args.oracle),'--rows'],check=True,stdout=subprocess.PIPE).stdout
    count=0;max_cosine=Fraction(0);max_norm=Fraction(0)
    for line in rows.decode().splitlines():
        tag,*fields=line.split();xs=list(map(int,fields))
        if tag=='V':
            f,a,eta,nx,ny,nz,az,rad,branch,valid,k,wr,wt,weight,reflected,budget=xs
            if valid and not (0<=k<=2**24 and 0<=value(wr) and 0<=value(wt) and
                Fraction(k,2**24)*value(wr)+Fraction(2**24-k,2**24)*value(wt)<=value(budget) and
                reflected==int(branch//256<k) and weight==(wr if reflected else wt)):
                raise RuntimeError('exact checked world event energy failed')
            continue
        if tag!='W' or len(xs)!=23:raise RuntimeError('unknown row')
        alpha,nx,ny,nz,az,rad,tx,ty,tz,bx,by,bz,lx,ly,lz,rx,ry,rz,valid,x,y,z,c=xs
        if valid:
            normal=sum(value(v)**2 for v in (nx,ny,nz));norm=sum(value(v)**2 for v in (x,y,z))
            error=abs(value(c)-value(lz))
            if abs(normal-1)>Fraction(1,2**20) or abs(norm-1)>Fraction(1,2**15) or error>Fraction(1,2**17):
                raise RuntimeError('exact checked world geometry bound failed')
            max_norm=max(max_norm,abs(norm-1));max_cosine=max(max_cosine,error);count+=1
    print(f'PASS: {count} accepted exact world bounds, observed norm/cosine maxima {float(max_norm):.9g}, {float(max_cosine):.9g}',flush=True)
    for source in args.source:
        subprocess.run([str(args.oracle),'--check',str(source/'verified_world_program.h')],check=True)
    with tempfile.TemporaryDirectory(prefix='ndf-direction-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'direction-{index}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('world_half_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
