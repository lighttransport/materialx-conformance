#!/usr/bin/env python3
"""Independent composed value/first/second derivative enclosure checks."""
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
    r=subprocess.run([args.lake,'env','lean','--run','Check/SecondJetBounds.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean second-jet check failed')
    mp.mp.dps=100
    def val(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0]);return mp.mpf(q.numerator)/q.denominator
    def f(x):return x*x+1
    def g(x):return x+2
    functions=[lambda x:f(x)+g(x),lambda x:f(x)*g(x),lambda x:1/f(x),lambda x:mp.sqrt(f(x)),lambda x:f(x)/mp.sqrt(f(x)**2+g(x)**2)]
    cases=checks=0
    for line in r.stdout.splitlines():
        if not line.startswith('J '):print(line,flush=True);continue
        v=list(map(int,line.split()[1:]));op=v[0];a=mp.mpf(v[1])/v[2];b=mp.mpf(v[3])/v[4]
        bounds=[tuple(map(val,v[k:k+2])) for k in (5,7,9)]
        fn=functions[op]
        for i in range(9):
            x=a+(b-a)*mp.mpf(i)/8
            for order,(lo,hi) in enumerate(bounds):
                y=fn(x) if order==0 else mp.diff(fn,x,order)
                if not lo<=y<=hi:raise RuntimeError(f'composed derivative escaped: op={op}, order={order}')
                checks+=1
        cases+=1
    if (cases,checks)!=(20,540):raise RuntimeError('insufficient second-jet coverage')
    print(f'PASS: 100-digit composed second-jet cases={cases}, value/derivative checks={checks}',flush=True)

if __name__=='__main__':main()
