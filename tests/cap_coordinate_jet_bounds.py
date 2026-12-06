#!/usr/bin/env python3
"""Independent actual ideal cap coordinate pure U/V derivative checks."""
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
    r=subprocess.run([args.lake,'env','lean','--run','Check/CapCoordinateJetBounds.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean cap coordinate jet check failed')
    mp.mp.dps=100
    def val(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0]);return mp.mpf(q.numerator)/q.denominator
    boxes=checks=0;cells=set()
    for line in r.stdout.splitlines():
        if not line.startswith('J '):print(line,flush=True);continue
        x=list(map(int,line.split()[1:]));axis,k=x[:2]
        sl,sh,a,b=[mp.mpf(x[t])/x[t+1] for t in (2,4,6,8)]
        c=mp.mpf(x[10])/2**24;d=mp.mpf(x[11])/2**24
        bounds=[tuple(map(val,x[t:t+2])) for t in (12,14,16)]
        for s in [sl,(sl+sh)/2,sh]:
            def coordinate(u,v):
                z=1-(1+s)*v;radius=mp.sqrt(1-z*z)
                return [radius*mp.cos(2*mp.pi*u),radius*mp.sin(2*mp.pi*u),z][k]
            for u in [a,(a+b)/2,b]:
                for v in [c,(c+d)/2,d]:
                    fn=(lambda t:coordinate(t,v)) if axis==0 else (lambda t:coordinate(u,t))
                    point=u if axis==0 else v
                    for order,(lo,hi) in enumerate(bounds):
                        y=fn(point) if order==0 else mp.diff(fn,point,order)
                        if not lo<=y<=hi:raise RuntimeError(f'cap coordinate escaped: axis={axis}, coordinate={k}, derivative={order}')
                        checks+=1
        boxes+=1;cells.add(tuple(x[2:12]))
    if (len(cells),boxes,checks)!=(48,288,23328):raise RuntimeError('insufficient full cap derivative coverage')
    print(f'PASS: 100-digit full cap cells={len(cells)}, pure-axis boxes={boxes}, value/derivative checks={checks}',flush=True)

if __name__=='__main__':main()
