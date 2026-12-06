#!/usr/bin/env python3
"""Independent whole-cell real VNDF variation checks at 100 decimal digits."""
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
    result=subprocess.run([args.lake,'env','lean','--run','Check/VndfCellVariation.lean'],
                          cwd=args.lean_dir,check=True,stdout=subprocess.PIPE,text=True)
    mp.mp.dps=100
    def value(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    def normalize(v):
        length=mp.sqrt(sum(x*x for x in v))
        return [x/length for x in v]
    cells=checks=0;maximum=mp.mpf(0)
    for line in result.stdout.splitlines():
        if not line.startswith('W '):
            print(line,flush=True)
            continue
        f=list(map(int,line.split()[1:]))
        if len(f)!=15:raise RuntimeError('invalid VNDF variation record')
        ax,ay=map(value,f[:2]);view=list(map(value,f[2:5]))
        i0,i1,j0,j1=f[5:9]
        m=mp.mpf(f[9])/f[10];G=mp.mpf(f[11])/f[12]
        u0,u1,v0,v1=[mp.mpf(x)/16777216 for x in [i0,i1,j0,j1]]
        s=normalize([ax*view[0],ay*view[1],view[2]])
        z0=(1-v0)*(1+s[2])-s[2]
        if not 0<m<=mp.sqrt(1-z0*z0):raise RuntimeError('anchor radial margin failed')
        def sample(u,v):
            z=(1-v)*(1+s[2])-s[2];r=mp.sqrt(1-z*z);phi=2*mp.pi*u
            return normalize([ax*(r*mp.cos(phi)+s[0]),ay*(r*mp.sin(phi)+s[1]),max(mp.mpf(0),z+s[2])])
        anchor=sample(u0,v0)
        for a,b in [(0,0),(1,1),(mp.mpf(1)/2,mp.mpf(1)/2),(mp.mpf(3)/7,mp.mpf(5)/11),(1,0)]:
            current=sample(u0+a*(u1-u0),v0+b*(v1-v0))
            error=max(abs(x-y) for x,y in zip(current,anchor))
            if error>G:raise RuntimeError('ideal VNDF cell variation escaped bound')
            maximum=max(maximum,error);checks+=1
        cells+=1
    if cells!=16 or checks!=80:raise RuntimeError('insufficient whole-cell variation coverage')
    print(f'PASS: 100-digit VNDF variation cells={cells}, real points={checks}, max variation={float(maximum):.9g}',flush=True)


if __name__=='__main__':main()
