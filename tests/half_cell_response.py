#!/usr/bin/env python3
"""Independent real geometry-to-anisotropic-joint-response cell checks."""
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
    result=subprocess.run([args.lake,'env','lean','--run','Check/HalfCellResponse.lean'],
                          cwd=args.lean_dir,check=True,stdout=subprocess.PIPE,text=True)
    mp.mp.dps=100
    def value(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    cells=checks=absent=0
    for line in result.stdout.splitlines():
        if not line.startswith('P '):
            print(line,flush=True)
            continue
        f=list(map(int,line.split()[1:]))
        if len(f)!=18:raise RuntimeError('invalid half response record')
        box=[tuple(map(value,f[2*k:2*k+2])) for k in range(3)]
        v=list(map(value,f[6:9]));ax,ay,eta=map(value,f[9:12])
        output=[tuple(map(value,f[12+2*k:14+2*k])) for k in range(3)]
        for mode in range(5):
            h=[lo if mode==0 else hi if mode==1 else (lo+hi)/2 if mode==2 else
               (4*lo+3*hi)/7 if mode==3 else (lo if k==0 else hi)
               for k,(lo,hi) in enumerate(box)]
            c=sum(x*y for x,y in zip(h,v));g=1-eta*eta*(1-c*c)
            if not 0<c<1 or g<=0:raise RuntimeError('regular incidence/Snell premise violated')
            root=mp.sqrt(g)
            rdir=[2*c*x-y for x,y in zip(h,v)]
            raw=[(eta*c-root)*x-eta*y for x,y in zip(h,v)]
            length=mp.sqrt(sum(x*x for x in raw));tdir=[x/length for x in raw]
            fresnel=(((eta*c-root)/(eta*c+root))**2+((c-eta*root)/(c+eta*root))**2)/2
            rv=mp.sqrt((ax*v[0])**2+(ay*v[1])**2+v[2]**2)
            def mask(x,y,z):
                if z<=0:return mp.mpf(0)
                rl=mp.sqrt((ax*x)**2+(ay*y)**2+z*z)
                return z*(v[2]+rv)/(v[2]*rl+z*rv)
            r=fresnel*mask(*rdir);t=(1-fresnel)*mask(tdir[0],tdir[1],-tdir[2])
            if rdir[2]<=0:absent+=1
            if any(not lo<=p<=hi for p,(lo,hi) in zip([r,t,r+t],output)):
                raise RuntimeError('real geometric response escaped assembled cell')
            if not (0<=r and 0<=t and r+t<=1):raise RuntimeError('ideal joint passivity failed')
            checks+=1
        cells+=1
    if cells!=32 or checks!=160 or absent<20:raise RuntimeError('insufficient assembled geometric response coverage')
    print(f'PASS: 100-digit geometric response cells={cells}, real points={checks}, absent-reflection points={absent}',flush=True)


if __name__=='__main__':main()
