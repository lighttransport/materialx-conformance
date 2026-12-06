#!/usr/bin/env python3
"""Independent high-precision check of checked normalized transmission bounds."""
import argparse
from fractions import Fraction
from pathlib import Path
import struct
import subprocess
import mpmath as mp


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lake',required=True)
    ap.add_argument('--lean-dir',type=Path,required=True)
    args=ap.parse_args()
    result=subprocess.run([args.lake,'env','lean','--run','Check/TransmissionRoundoff.lean'],
                          cwd=args.lean_dir,check=True,stdout=subprocess.PIPE,text=True)
    mp.mp.dps=100
    def value(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    checked=composed=0;maximum=mp.mpf(0);maximum_ideal=mp.mpf(0)
    for line in result.stdout.splitlines():
        if not line.startswith('T '):
            print(line,flush=True)
            continue
        fields=list(map(int,line.split()[1:]))
        if len(fields)!=16:raise RuntimeError('invalid transmission record')
        h=list(map(value,fields[:3]));v=list(map(value,fields[3:6]))
        eta,c=map(value,fields[6:8]);actual=list(map(value,fields[8:11]))
        error=mp.mpf(fields[11])/fields[12]
        g=1-eta*eta*(1-c*c)
        if g<=0:raise RuntimeError('accepted transmission lacks positive real discriminant')
        scale=eta*c-mp.sqrt(g)
        raw=[scale*x-eta*y for x,y in zip(h,v)]
        length=mp.sqrt(sum(x*x for x in raw))
        if length<=0:raise RuntimeError('accepted transmission has zero real raw length')
        reference=[x/length for x in raw]
        observed=max(abs(x-y) for x,y in zip(actual,reference))
        if observed>error:raise RuntimeError('normalized transmission exceeds certificate')
        lower=value(fields[15])
        if not 0<lower<=length:raise RuntimeError('certified real length margin failed')
        h_length=mp.sqrt(sum(x*x for x in h))
        ideal_h=[x/h_length for x in h]
        ideal_c=sum(x*y for x,y in zip(v,ideal_h))
        ideal_g=1-eta*eta*(1-ideal_c*ideal_c)
        if 0<=ideal_c<=1 and ideal_g>0 and all(abs(x)<=1 for x in v):
            half_error=max(abs(x-y) for x,y in zip(h,ideal_h))
            incidence_width=mp.mpf(fields[13])/fields[14]
            delta=incidence_width+3*half_error
            m=mp.sqrt(ideal_g)/2
            raw_budget=2*(eta*delta+2*eta*eta*delta/m)+(eta+1)*half_error
            final_budget=error+6*raw_budget/lower
            ideal_scale=eta*ideal_c-mp.sqrt(ideal_g)
            ideal_raw=[ideal_scale*x-eta*y for x,y in zip(ideal_h,v)]
            ideal_length=mp.sqrt(sum(x*x for x in ideal_raw))
            if ideal_length<=0:raise RuntimeError('ideal transmission reference vanished')
            ideal=[x/ideal_length for x in ideal_raw]
            ideal_error=max(abs(x-y) for x,y in zip(actual,ideal))
            if ideal_error>final_budget:raise RuntimeError('composed ideal transmission bound failed')
            maximum_ideal=max(maximum_ideal,ideal_error);composed+=1
        maximum=max(maximum,observed);checked+=1
    if checked<25:raise RuntimeError('insufficient high-precision transmission coverage')
    print(f'PASS: 100-digit normalized transmission checks={checked}; max error={float(maximum):.9g}',flush=True)
    if composed<10:raise RuntimeError('insufficient ideal-incidence composition coverage')
    print(f'PASS: composed ideal transmission checks={composed}; max error={float(maximum_ideal):.9g}',flush=True)


if __name__=='__main__':main()
