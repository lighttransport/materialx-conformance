#!/usr/bin/env python3
"""Exact NDF cosine stages, generated power/density programs and CDF-cell replay."""
import argparse
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


@lru_cache(maxsize=8192)
def value(bits):
    return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])


def nearest(q,root=False):
    sign=0
    if q<0:
        if root:return 0x7fc00000
        sign=0x80000000;q=-q
    if not root and q>=value(0x7f7fffff)+Fraction(2)**103:return sign|0x7f800000
    lo,hi=0,0x7f7fffff
    while lo<hi:
        mid=(lo+hi+1)//2
        v=value(mid)
        if (v*v if root else v)<=q:lo=mid
        else:hi=mid-1
    if lo==0x7f7fffff:return sign|lo
    midpoint=(value(lo)+value(lo+1))/2
    comparison=midpoint*midpoint if root else midpoint
    return sign|(lo if q<comparison or (q==comparison and lo%2==0) else lo+1)


def cosine(alpha,uniform):
    a,u=value(alpha),value(uniform)
    numerator=value(nearest(1-u))
    square=value(nearest(a*a))
    slope=value(nearest(square-1))
    product=value(nearest(slope*u))
    denominator=value(nearest(1+product))
    if not denominator:return 0x7fc00000 if not numerator else 0x7f800000
    ratio=nearest(numerator/denominator)
    if ratio==0x7f800000:return ratio
    return nearest(value(ratio),root=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    rows=subprocess.run([str(args.oracle),'--rows'],check=True,stdout=subprocess.PIPE).stdout
    point_count=0;range_count=0;cell_count=0
    for line in rows.decode().splitlines():
        tag,*items=line.split();v=list(map(int,items))
        if tag=='P':
            a,e,u,c,p,unit,valid,lo,hi=v
            if cosine(a,u)!=c:raise RuntimeError('independent rational NDF stage mismatch')
            if not 0<=value(unit)<=1:raise RuntimeError('projected power not finite unit')
            if valid:
                numerator=1-value(u);denominator=1+(value(a)**2-1)*value(u)
                ideal_square=numerator/denominator
                if value(hi)<0 or value(hi)**2<ideal_square or (value(lo)>0 and value(lo)**2>ideal_square):
                    raise RuntimeError('exact ideal square root escaped cosine interval')
                if c&0x7fffffff>=0x7f800000 or not value(lo)<=value(c)<=value(hi):
                    raise RuntimeError('accepted range lost rounded cosine')
                range_count+=1
            point_count+=1
        elif tag=='C':
            a,e,d,i,ab,bb,ul,uh,status,cl,ch,dl,dh,lower,upper=v
            va,vb=value(ab),value(bb)
            if va!=Fraction(i,2**d) or vb!=Fraction(i+1,2**d):raise RuntimeError('dyadic mismatch')
            if not 0<=value(ul)<=1-vb*vb<=1-va*va<=value(uh)<=1:raise RuntimeError('uniform box not sound')
            cap=(2*i+1)*2**(48-2*d)
            if not 0<=lower<=upper<=cap:raise RuntimeError('invalid CDF cell cap')
            if status<2 and (lower!=0 or upper!=cap):raise RuntimeError('fallback changed analytic mass')
            cell_count+=1
        else:raise RuntimeError('unknown row')
    print(f'PASS: {point_count} independent exact NDF schedules, {range_count} ideal/finite cosine ranges, {cell_count} exact uniform boxes/caps',flush=True)
    with tempfile.TemporaryDirectory(prefix='ndf-sampling-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            subprocess.run([str(args.oracle),'--check',str(source/'verified_ndf_power_program.h'),
                str(source/'verified_ndf_density_program.h')],check=True)
            inputs=[source/name for name in ['verified_float.c','verified_bounds.c','verified_ranges.c',
                'verified_fixed.c','verified_normal.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'ndf-{index}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('ndf_sampling_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
