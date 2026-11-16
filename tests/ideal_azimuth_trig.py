#!/usr/bin/env python3
"""Independent 100-digit full-turn ideal phase enclosure checks."""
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
    r=subprocess.run([args.lake,'env','lean','--run','Check/IdealAzimuthTrig.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean azimuth check failed')
    mp.mp.dps=100
    def val(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    bands=checks=0
    for line in r.stdout.splitlines():
        if not line.startswith('E '):
            print(line,flush=True)
            continue
        f=list(map(int,line.split()[1:]))
        a=mp.mpf(f[0])/f[1];b=mp.mpf(f[2])/f[3]
        sl,sh,cl,ch=map(val,f[4:])
        for t in [0,1,mp.mpf(1)/2,mp.mpf(3)/7,mp.mpf(5)/11]:
            x=2*mp.pi*(a+(b-a)*t)
            # Exact zero at the full-turn endpoint avoids transcendental residual.
            s=mp.mpf(0) if a+(b-a)*t in (0,1) else mp.sin(x)
            if not (sl<=s<=sh and cl<=mp.cos(x)<=ch):
                raise RuntimeError('ideal azimuth escaped enclosure')
            checks+=1
        bands+=1
    if (bands,checks)!=(27,135):raise RuntimeError('insufficient phase coverage')
    print(f'PASS: 100-digit azimuth bands={bands}, real points={checks}',flush=True)

if __name__=='__main__':main()
