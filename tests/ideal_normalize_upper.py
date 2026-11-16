#!/usr/bin/env python3
"""Independent positive normalization ratio bounds at 100 decimal digits."""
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
    r=subprocess.run([args.lake,'env','lean','--run','Check/IdealNormalizeUpper.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean dependent normalization check failed')
    mp.mp.dps=100
    def val(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    boxes=checks=0
    for line in r.stdout.splitlines():
        if not line.startswith('N '):print(line,flush=True);continue
        xl,xh,yl,yh,zl,zh,upper=map(val,map(int,line.split()[1:]))
        def sqmin(lo,hi):return 0 if lo<=0<=hi else min(lo*lo,hi*hi)
        s=sqmin(xl,xh)+sqmin(yl,yh)
        naive=zh/mp.sqrt(s+zl*zl)
        if not upper<1 or not upper<naive:raise RuntimeError('normalization dependency improvement lost')
        for x in [xl,xh,(xl+xh)/2]:
            for y in [yl,yh,(yl+yh)/2]:
                for z in [zl,zh,(zl+zh)/2]:
                    if z/mp.sqrt(x*x+y*y+z*z)>upper:raise RuntimeError('normalized Z escaped bound')
                    checks+=1
        boxes+=1
    if (boxes,checks)!=(16,432):raise RuntimeError('insufficient normalization coverage')
    print(f'PASS: 100-digit dependent normalization boxes={boxes}, real points={checks}',flush=True)

if __name__=='__main__':main()
