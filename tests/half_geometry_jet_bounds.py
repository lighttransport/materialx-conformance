#!/usr/bin/env python3
"""Independent actual anisotropic VNDF half-vector UV derivative checks."""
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
    r=subprocess.run([args.lake,'env','lean','--run','Check/HalfGeometryJetBounds.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean actual half geometry jet check failed')
    mp.mp.dps=100
    def val(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0]);return mp.mpf(q.numerator)/q.denominator
    boxes=checks=norm_boxes=norm_checks=0;cells=set()
    for line in r.stdout.splitlines():
        if not line.startswith(('H ','Q ')):print(line,flush=True);continue
        is_norm=line.startswith('Q ')
        z=list(map(int,line.split()[1:]));axis,k=z[:2];ax,ay=map(val,z[2:4]);view=list(map(val,z[4:7]))
        a=mp.mpf(z[7])/z[8];b=mp.mpf(z[9])/z[10];c=mp.mpf(z[11])/2**24;d=mp.mpf(z[12])/2**24
        bounds=[tuple(map(val,z[t:t+2])) for t in (13,15,17)]
        length=mp.sqrt((ax*view[0])**2+(ay*view[1])**2+view[2]**2)
        s=[ax*view[0]/length,ay*view[1]/length,view[2]/length]
        def half(u,v):
            h=1-(1+s[2])*v;r=mp.sqrt(1-h*h)
            raw=[ax*(r*mp.cos(2*mp.pi*u)+s[0]),ay*(r*mp.sin(2*mp.pi*u)+s[1]),max(mp.mpf(0),h+s[2])]
            q=mp.sqrt(sum(t*t for t in raw))
            return sum(x*x for x in raw) if is_norm else raw[k]/q
        for u in [a,(a+b)/2,b]:
            for v in [c,(c+d)/2,d]:
                fn=(lambda t:half(t,v)) if axis==0 else (lambda t:half(u,t))
                point=u if axis==0 else v
                for order,(lo,hi) in enumerate(bounds):
                    y=fn(point) if order==0 else mp.diff(fn,point,order)
                    if not lo<=y<=hi:raise RuntimeError(f'actual half derivative escaped: axis={axis}, coordinate={k}, order={order}')
                    if is_norm:norm_checks+=1
                    else:checks+=1
        if is_norm:norm_boxes+=1
        else:
            cells.add(tuple(z[2:13]));boxes+=1
    if (len(cells),boxes,checks)!=(24,144,3888):raise RuntimeError('insufficient normalized half coverage')
    if (norm_boxes,norm_checks)!=(48,1296):raise RuntimeError('missing correlated norm coverage')
    print(f'PASS: 100-digit correlated norm boxes={norm_boxes}, norm value/derivative checks={norm_checks}')
    print(f'PASS: 100-digit actual half cells={len(cells)}, pure-axis boxes={boxes}, value/derivative checks={checks}',flush=True)

if __name__=='__main__':main()
