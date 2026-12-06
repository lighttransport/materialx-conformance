#!/usr/bin/env python3
"""Independent ideal-real Taylor trig enclosure checks at 100 decimal digits."""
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
    result=subprocess.run([args.lake,'env','lean','--run','Check/IdealSmallTrig.lean'],
                          cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if result.returncode:
        print(result.stdout,flush=True)
        raise RuntimeError('Lean ideal trig check failed')
    mp.mp.dps=100
    def value(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    bands=checks=quarter_checks=0
    for line in result.stdout.splitlines():
        if not line.startswith('E '):
            print(line,flush=True)
            continue
        f=list(map(int,line.split()[1:]))
        if len(f)!=9:raise RuntimeError('invalid ideal trig record')
        q=mp.mpf(f[0])/f[1];delta=mp.mpf(f[2])/f[3]
        slo,shi,clo,chi=map(value,f[4:8])
        points=[q-delta,q+delta,q,q+delta*mp.mpf(3)/7,q-delta*mp.mpf(5)/11]
        if f[8]:
            if abs(mp.pi/4-q)>delta:raise RuntimeError('quarter-pi phase margin failed')
            points.append(mp.pi/4);quarter_checks+=1
        for x in points:
            if not (slo<=mp.sin(x)<=shi and clo<=mp.cos(x)<=chi):
                raise RuntimeError('ideal trig value escaped enclosure')
            checks+=1
        bands+=1
    if bands!=22 or checks!=111 or quarter_checks!=1:raise RuntimeError('insufficient ideal trig coverage')
    print(f'PASS: 100-digit ideal trig bands={bands}, real points={checks}, quarter-pi checks={quarter_checks}',flush=True)


if __name__=='__main__':main()
