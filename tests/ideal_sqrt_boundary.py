#!/usr/bin/env python3
"""Independent real sqrt/clamp semantics and closed cap-boundary checks."""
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
    r=subprocess.run([args.lake,'env','lean','--run','Check/IdealSqrtBoundary.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean ideal boundary check failed')
    mp.mp.dps=100
    def val(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0]);return mp.mpf(q.numerator)/q.denominator
    boxes=cells=checks=0
    for line in r.stdout.splitlines():
        f=line.split()
        if f and f[0]=='S':
            lo,hi,rl,rh,pl,ph=map(val,map(int,f[1:]))
            for i in range(9):
                x=lo+(hi-lo)*mp.mpf(i)/8;p=max(mp.mpf(0),x)
                if not rl<=mp.sqrt(p)<=rh or not pl<=p<=ph:raise RuntimeError('real boundary semantics escaped')
                checks+=1
            boxes+=1
        elif f and f[0]=='C':
            v=list(map(int,f[1:]));ax,ay=map(val,v[:2]);view=list(map(val,v[2:5]))
            a,b,c,d=[mp.mpf(v[k])/v[k+1] for k in range(5,13,2)]
            xl,xh,yl,yh,zl,zh,rl,rh=map(val,v[13:])
            length=mp.sqrt((ax*view[0])**2+(ay*view[1])**2+view[2]**2);sz=view[2]/length
            for t,w in [(0,0),(1,1),(0,1),(1,0),(mp.mpf(3)/7,mp.mpf(5)/11)]:
                u=a+(b-a)*t;height=c+(d-c)*w;z=1-(1+sz)*height
                radius=mp.sqrt(max(mp.mpf(0),1-z*z));x=radius*mp.cos(2*mp.pi*u);y=radius*mp.sin(2*mp.pi*u)
                if not xl<=x<=xh or not yl<=y<=yh or not zl<=z<=zh or not rl<=radius<=rh:
                    raise RuntimeError('closed cap boundary escaped')
                checks+=1
            cells+=1
        else:print(line,flush=True)
    if (boxes,cells,checks)!=(4,32,196):raise RuntimeError('insufficient closed boundary coverage')
    print(f'PASS: 100-digit sqrt/clamp boxes={boxes}, closed cap cells={cells}, real points={checks}',flush=True)

if __name__=='__main__':main()
