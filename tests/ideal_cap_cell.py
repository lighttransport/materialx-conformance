#!/usr/bin/env python3
"""Independent 100-digit ideal spherical-cap cell enclosure checks."""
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
    r=subprocess.run([args.lake,'env','lean','--run','Check/IdealCapCell.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean ideal cap check failed')
    mp.mp.dps=100
    def val(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    cells=checks=0
    for line in r.stdout.splitlines():
        if not line.startswith('E '):
            print(line,flush=True)
            continue
        f=list(map(int,line.split()[1:]))
        s,a,b,c,d=[mp.mpf(f[k])/f[k+1] for k in range(0,10,2)]
        zl,zh,rl,rh,xl,xh,yl,yh=map(val,f[10:])
        for sv in [s-mp.mpf(1)/10**8,s,s+mp.mpf(1)/10**8]:
            for t,w in [(0,0),(1,1),(0,1),(1,0),(mp.mpf(3)/7,mp.mpf(5)/11)]:
                u=a+(b-a)*t;v=c+(d-c)*w
                z=1-(1+sv)*v;radius=mp.sqrt(1-z*z)
                x=radius*mp.cos(2*mp.pi*u);y=radius*mp.sin(2*mp.pi*u)
                if not (zl<=z<=zh and rl<=radius<=rh and xl<=x<=xh and yl<=y<=yh):
                    raise RuntimeError('ideal cap escaped enclosure')
                checks+=1
        cells+=1
    if (cells,checks)!=(54,810):raise RuntimeError('insufficient cap coverage')
    print(f'PASS: 100-digit ideal cap cells={cells}, real points={checks}',flush=True)

if __name__=='__main__':main()
