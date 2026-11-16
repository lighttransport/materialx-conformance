#!/usr/bin/env python3
"""Independent actual cap-radius jet inputs and nonlinear composition checks."""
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
    r=subprocess.run([args.lake,'env','lean','--run','Check/CapRadiusJetBounds.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean actual cap jet check failed')
    mp.mp.dps=100
    def val(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0]);return mp.mpf(q.numerator)/q.denominator
    cases=checks=0;bands=set()
    for line in r.stdout.splitlines():
        if not line.startswith('K '):print(line,flush=True);continue
        v=list(map(int,line.split()[1:]));op=v[0];sl=mp.mpf(v[1])/v[2];sh=mp.mpf(v[3])/v[4]
        a=mp.mpf(v[5])/2**24;b=mp.mpf(v[6])/2**24
        bounds=[tuple(map(val,v[k:k+2])) for k in (7,9,11)]
        for s in [sl,(sl+sh)/2,sh]:
            def radius(t):return mp.sqrt(1-(1-(1+s)*t)**2)
            functions=[radius,lambda t:2*radius(t),lambda t:1/radius(t),lambda t:mp.sqrt(radius(t)),lambda t:radius(t)/mp.sqrt(radius(t)**2+1)]
            fn=functions[op]
            for i in range(5):
                x=a+(b-a)*mp.mpf(i)/4
                for order,(lo,hi) in enumerate(bounds):
                    y=fn(x) if order==0 else mp.diff(fn,x,order)
                    if not lo<=y<=hi:raise RuntimeError(f'actual cap composed derivative escaped: op={op}, order={order}')
                    checks+=1
        bands.add(tuple(v[1:7]));cases+=1
    if (len(bands),cases,checks)!=(18,90,4050):raise RuntimeError('insufficient uniform actual cap coverage')
    print(f'PASS: 100-digit uniform actual cap bands={len(bands)}, composed cases={cases}, value/derivative checks={checks}',flush=True)

if __name__=='__main__':main()
