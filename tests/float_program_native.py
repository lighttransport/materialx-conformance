#!/usr/bin/env python3
"""Check generated strict execution against exact binary32 and real interval models."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import mpmath as mp
from verified_normal_native import density


def number(bits):return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
def high(x):return mp.mpf(x.numerator)/x.denominator


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    mp.mp.dps=180
    with tempfile.TemporaryDirectory(prefix='float-program-') as tmp:
        work=Path(tmp);rows=work/'rows.txt'
        with rows.open('wb') as stream:subprocess.run([str(args.oracle),'--rows'],stdout=stream,check=True)
        count=0;units=0;fallbacks=0;maximum=mp.mpf(0);perturbed=mp.mpf(0)
        for row in rows.read_text().splitlines():
            fields=row.split()
            if fields[0]=='B':
                bits,_,unit=map(int,fields[1:]);v=number(unit);units+=1
                if not 0<=v<=1:raise RuntimeError('unit projection is not finite/bounded')
                if bits&0x7fffffff>=0x7f800000:
                    if unit!=0:raise RuntimeError('exceptional projection did not use finite zero fallback')
                else:
                    original=number(bits)
                    if v!=min(Fraction(1),max(Fraction(0),original)):raise RuntimeError('incorrect finite projection')
                    for ideal in [Fraction(0),Fraction(1,7),Fraction(1,2),Fraction(1)]:
                        if abs(v-ideal)>abs(original-ideal):raise RuntimeError('unit projection worsens error')
                continue
            if fields[0]=='F':
                _,_,_,raw,unit=map(int,fields[1:])
                if not 0<=number(unit)<=1:raise RuntimeError('exceptional program escaped finite power fallback')
                if raw&0x7fffffff>=0x7f800000:fallbacks+=1
                continue
            lo,hi,alpha,eta,t,result,lower,upper,raw_power,unit_power=map(int,fields[1:])
            l,u,value=map(number,[lower,upper,result])
            if not l<=value<=u:raise RuntimeError('rounded result escaped interval')
            a,e=high(number(alpha)),high(number(eta))
            exact=density(high(number(t)),a,e)
            physical_power=exact/(2*high(number(t))) if number(t) else mp.mpf(0)
            raw,unit=high(number(raw_power)),high(number(unit_power))
            if not 0<=unit<=1 or abs(unit-physical_power)>abs(raw-physical_power):
                raise RuntimeError('finite unit-power projection/error bound failed')
            ideal_t=(number(lo)+number(hi))/2
            hybrid=2*ideal_t*number(unit_power)
            if not l<=hybrid<=u or not 0<=hybrid<=2*ideal_t:
                raise RuntimeError('mixed exact-CDF/rounded-power escaped density enclosure')
            midpoint=density(high(ideal_t),a,e)
            if abs(high(hybrid)-midpoint)>high(u-l):raise RuntimeError('mixed-program error bound failed')
            width=high(u-l)
            if not high(l)<=exact<=high(u) or abs(high(value)-exact)>width:
                raise RuntimeError('finite/real local error bound failed')
            if abs(high(value)-midpoint)>width:raise RuntimeError('perturbed-input local error bound failed')
            maximum=max(maximum,abs(high(value)-exact));perturbed=max(perturbed,abs(high(value)-midpoint));count+=1
        if units!=1536 or fallbacks==0:raise RuntimeError('missing unit projection/fallback coverage')
        print(f'PASS: {units} exact unit projections, {fallbacks} nonfinite raw-power fallbacks',flush=True)
        if count<200:raise RuntimeError('insufficient finite program coverage')
        print(f'PASS: {count} finite/real, perturbed-input and mixed-CDF enclosures at 180 digits; max same-input error={float(maximum):.9g}, max perturbed error={float(perturbed):.9g}',flush=True)
        for index,source in enumerate(args.source):
            subprocess.run([str(args.oracle),'--check',str(source/'verified_normal_float_program.h')],check=True)
            inputs=[source/name for name in ['verified_float.c','verified_bounds.c','verified_ranges.c',
                'verified_fixed.c','verified_normal.c']]
            for sanitize in [False,True]:
                binary=work/f'program-{index}-{sanitize}'
                flags=['-fsanitize=undefined','-fno-sanitize-recover=all'] if sanitize else []
                subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off',*flags,'-I',str(source),
                    str(Path(__file__).with_name('float_program_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                with rows.open('rb') as stream:subprocess.run([str(binary)],stdin=stream,check=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
