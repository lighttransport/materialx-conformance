#!/usr/bin/env python3
"""Independent real normalized-transmission coverage of whole-half boxes."""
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
    result=subprocess.run([args.lake,'env','lean','--run','Check/HalfCellTransmission.lean'],
                          cwd=args.lean_dir,check=True,stdout=subprocess.PIPE,text=True)
    mp.mp.dps=100
    def value(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    cells=checks=0
    for line in result.stdout.splitlines():
        if not line.startswith('U '):
            print(line,flush=True)
            continue
        f=list(map(int,line.split()[1:]))
        if len(f)!=16:raise RuntimeError('invalid whole-half transmission record')
        box=[tuple(map(value,f[2*k:2*k+2])) for k in range(3)]
        view=list(map(value,f[6:9]));eta=value(f[9])
        output=[tuple(map(value,f[10+2*k:12+2*k])) for k in range(3)]
        for mode in range(5):
            half=[lo if mode==0 else hi if mode==1 else (lo+hi)/2 if mode==2 else
                  (4*lo+3*hi)/7 if mode==3 else (lo if k==0 else hi)
                  for k,(lo,hi) in enumerate(box)]
            c=sum(x*y for x,y in zip(half,view))
            if not 0<c<1:raise RuntimeError('incidence clamp margin violated')
            g=1-eta*eta*(1-c*c)
            if g<=0:raise RuntimeError('positive cell discriminant violated')
            scale=eta*c-mp.sqrt(g)
            raw=[scale*x-eta*y for x,y in zip(half,view)]
            length=mp.sqrt(sum(x*x for x in raw))
            if length<=0:raise RuntimeError('positive real raw length violated')
            direction=[x/length for x in raw]
            if any(not lo<=x<=hi for x,(lo,hi) in zip(direction,output)):
                raise RuntimeError('real normalized transmission escaped half box')
            checks+=1
        cells+=1
    if cells<12 or checks!=5*cells:raise RuntimeError('insufficient real half-box transmission coverage')
    print(f'PASS: 100-digit whole-half transmission cells={cells}, real points={checks}',flush=True)


if __name__=='__main__':main()
