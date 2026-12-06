#!/usr/bin/env python3
"""Independent real Fresnel/masking checks for certified prepared-scalar cells."""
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
    result=subprocess.run([args.lake,'env','lean','--run','Check/AnisotropicResponseCell.lean'],
                          cwd=args.lean_dir,check=True,stdout=subprocess.PIPE,text=True)
    mp.mp.dps=100
    def value(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    cells=checks=tir=0
    for line in result.stdout.splitlines():
        if not line.startswith('C '):
            print(line,flush=True)
            continue
        fields=list(map(int,line.split()[1:]))
        if len(fields)!=32:raise RuntimeError('invalid response cell record')
        bounds=[tuple(map(value,fields[2*i:2*i+2])) for i in range(13)]
        outputs=[tuple(map(value,fields[26+2*i:28+2*i])) for i in range(3)]
        for mode in range(5):
            env=[(a if mode==0 else b if mode==1 else (a+b)/2 if mode==2 else
                  (a if (i+mode)%2==0 else b)) for i,(a,b) in enumerate(bounds)]
            ax,ay,eta,c,vx,vy,cv,rx,ry,cr,tx,ty,ct=env
            g=1-eta*eta*(1-c*c)
            if g<=0:
                f=mp.mpf(1);tir+=1
            else:
                root=mp.sqrt(g)
                f=(((eta*c-root)/(eta*c+root))**2+((c-eta*root)/(c+eta*root))**2)/2
            rv=mp.sqrt((ax*vx)**2+(ay*vy)**2+cv*cv)
            def mask(x,y,z):
                if z<=0:return mp.mpf(0)
                rl=mp.sqrt((ax*x)**2+(ay*y)**2+z*z)
                return z*(cv+rv)/(cv*rl+z*rv)
            r=f*mask(rx,ry,cr);t=(1-f)*mask(tx,ty,ct)
            for p,(lo,hi) in zip([r,t,r+t],outputs):
                if not lo<=p<=hi:raise RuntimeError('real response escaped certified cell')
            if not (0<=r and 0<=t and r+t<=min(outputs[2][1],mp.mpf(1))):
                raise RuntimeError('real joint passivity bound failed')
            checks+=1
        cells+=1
    if cells!=20 or checks!=100 or tir<10:raise RuntimeError('insufficient real response cell coverage')
    print(f'PASS: 100-digit response cells={cells}, real points={checks}, TIR points={tir}',flush=True)


if __name__=='__main__':main()
