#!/usr/bin/env python3
"""Independent square-aware ideal response cell checks."""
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
    result=subprocess.run([args.lake,'env','lean','--run','Check/IdealHalfResponse.lean'],
                          cwd=args.lean_dir,check=False,stdout=subprocess.PIPE,text=True)
    if result.returncode:
        print(result.stdout,flush=True)
        raise RuntimeError(f'Lean automatic-cell check failed with exit {result.returncode}')
    mp.mp.dps=100
    def value(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    def normalize(v):
        length=mp.sqrt(sum(x*x for x in v))
        return [x/length for x in v]
    cells=checks=prepared=endpoints=0
    for line in result.stdout.splitlines():
        if line.startswith('E '):
            lo,hi=map(value,map(int,line.split()[1:]))
            if not mp.mpf(3)/8-mp.mpf(2)**-20<=lo<=mp.mpf(3)/8 or not mp.mpf(7)/8<=hi<=mp.mpf(7)/8+mp.mpf(2)**-20:raise RuntimeError('affine endpoint correlation lost')
            for f in [mp.mpf(1)/4,mp.mpf(1)/2,mp.mpf(3)/4]:
                for r in [mp.mpf(1)/4,mp.mpf(3)/8,mp.mpf(1)/2]:
                    for t in [mp.mpf(3)/4,mp.mpf(7)/8,mp.mpf(1)]:
                        if not lo<=f*r+(1-f)*t<=hi:raise RuntimeError('affine endpoint response escaped')
                        endpoints+=1
            continue
        if line.startswith('P '):
            lo,hi=map(value,map(int,line.split()[1:]))
            actual=2/(mp.sqrt(1+mp.mpf(1)/64)+1)
            if not lo<=actual<=hi:raise RuntimeError('shared-weight prepared response escaped')
            prepared+=1
            continue
        if not line.startswith('A '):
            print(line,flush=True)
            continue
        f=list(map(int,line.split()[1:]))
        if len(f)!=20:raise RuntimeError('invalid automatic cell record')
        ax,ay,eta=map(value,f[:3]);v=list(map(value,f[3:6]))
        i0,i1,j0,j1=f[6:10]
        u0,u1,v0,v1=[mp.mpf(x)/16777216 for x in [i0,i1,j0,j1]]
        half_box=[tuple(map(value,f[10+2*k:12+2*k])) for k in range(3)]
        joint_lo,joint_hi=map(value,f[16:18])
        length_lo,length_hi=map(value,f[18:20])
        s=normalize([ax*v[0],ay*v[1],v[2]])
        rv=mp.sqrt((ax*v[0])**2+(ay*v[1])**2+v[2]**2)
        def mask(x,y,z):
            if z<=0:return mp.mpf(0)
            rl=mp.sqrt((ax*x)**2+(ay*y)**2+z*z)
            return z*(v[2]+rv)/(v[2]*rl+z*rv)
        for a,b in [(0,0),(1,1),(mp.mpf(1)/2,mp.mpf(1)/2),(mp.mpf(3)/7,mp.mpf(5)/11),(1,0)]:
            u=u0+a*(u1-u0);w=v0+b*(v1-v0)
            z=(1-w)*(1+s[2])-s[2];radius=mp.sqrt(1-z*z);phase=2*mp.pi*u
            raw=[ax*(radius*mp.cos(phase)+s[0]),ay*(radius*mp.sin(phase)+s[1]),max(mp.mpf(0),z+s[2])]
            length=mp.sqrt(sum(x*x for x in raw))
            if not length_lo<=length<=length_hi:raise RuntimeError('physical raw norm escaped correlated interval')
            h=normalize(raw)
            if any(not lo<=x<=hi for x,(lo,hi) in zip(h,half_box)):
                raise RuntimeError('real VNDF half escaped automatic box')
            c=sum(x*y for x,y in zip(h,v));g=1-eta*eta*(1-c*c)
            if not 0<c<1 or g<=0:raise RuntimeError('regular automatic cell premise failed')
            root=mp.sqrt(g)
            rdir=[2*c*x-y for x,y in zip(h,v)]
            tdir=normalize([(eta*c-root)*x-eta*y for x,y in zip(h,v)])
            fresnel=(((eta*c-root)/(eta*c+root))**2+((c-eta*root)/(c+eta*root))**2)/2
            r=fresnel*mask(*rdir);t=(1-fresnel)*mask(tdir[0],tdir[1],-tdir[2]);joint=r+t
            if not joint_lo<=joint<=joint_hi:raise RuntimeError('real VNDF response escaped automatic cell')
            if not 0<=joint<=1:raise RuntimeError('ideal joint passivity failed')
            checks+=1
        cells+=1
    if cells<24 or checks!=5*cells or prepared!=1 or endpoints!=27:raise RuntimeError('insufficient automatic real VNDF coverage')
    print(f'PASS: 100-digit square-aware VNDF cells={cells}, real UV points={checks}',flush=True)


if __name__=='__main__':main()
