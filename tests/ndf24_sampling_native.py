#!/usr/bin/env python3
"""Exact NDF power and CDF cells driven by the PCG 24-bit word map."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import tempfile

from ndf_sampling_native import value, nearest, cosine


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
            a,e,word,c,p,unit,valid,lo,hi=v
            u=nearest(Fraction(word>>8,2**24))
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
            if value(ul)>max(Fraction(0),1-vb*vb-Fraction(1,2**24)):raise RuntimeError('floor-grid lower box not sound')
            cap=(2*i+1)*2**(48-2*d)
            if not 0<=lower<=upper<=cap:raise RuntimeError('invalid CDF cell cap')
            if status<2 and (lower!=0 or upper!=cap):raise RuntimeError('fallback changed analytic mass')
            cell_count+=1
        else:raise RuntimeError('unknown row')
    print(f'PASS: {point_count} independent exact NDF schedules, {range_count} ideal/finite cosine ranges, {cell_count} exact uniform boxes/caps',flush=True)
    with tempfile.TemporaryDirectory(prefix='ndf-sampling-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_bounds.c','verified_ranges.c',
                'verified_fixed.c','verified_normal.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'ndf-{index}-{variant}'
                subprocess.run([cc,'-std=c11','-DNDF_GRID24=1',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('ndf_sampling_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
