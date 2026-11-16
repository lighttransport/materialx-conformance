#!/usr/bin/env python3
"""Independent ideal square and dependent sqrt-square enclosure checks."""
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
    r=subprocess.run([args.lake,'env','lean','--run','Check/IdealSquareExpr.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean ideal square check failed')
    mp.mp.dps=100
    def val(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0]);return mp.mpf(q.numerator)/q.denominator
    boxes=checks=0
    for line in r.stdout.splitlines():
        if not line.startswith('S '):print(line,flush=True);continue
        lo,hi,sl,sh,rl,rh=map(val,map(int,line.split()[1:]))
        for i in range(9):
            x=lo+(hi-lo)*mp.mpf(i)/8
            if not sl<=x*x<=sh or not rl<=abs(x)<=rh:raise RuntimeError('ideal square expression escaped')
            checks+=1
        boxes+=1
    if (boxes,checks)!=(4,36):raise RuntimeError('insufficient square coverage')
    print(f'PASS: 100-digit square-aware boxes={boxes}, real points={checks}',flush=True)

if __name__=='__main__':main()
