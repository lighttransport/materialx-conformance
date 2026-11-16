#!/usr/bin/env python3
"""Independent closed-domain ideal incidence and joint-power reserve checks."""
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
    r=subprocess.run([args.lake,'env','lean','--run','Check/VndfUnitFallback.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean unit fallback check failed')
    mp.mp.dps=100;tol=mp.mpf('1e-90')
    def val(bits):
        q=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    def norm(v):
        q=sum(x*x for x in v)
        return [mp.mpf(0)]*3 if q<mp.mpf('1e-180') else [x/mp.sqrt(q) for x in v]
    leaves=checks=tir=poles=0
    for line in r.stdout.splitlines():
        if not line.startswith('L '):print(line,flush=True);continue
        f=list(map(int,line.split()[1:]));ax,ay,eta=map(val,f[:3]);view=list(map(val,f[3:6]))
        a,b,c,d,lo,hi=[mp.mpf(f[k])/f[k+1] for k in range(6,18,2)]
        s=norm([ax*view[0],ay*view[1],view[2]])
        rv=mp.sqrt((ax*view[0])**2+(ay*view[1])**2+view[2]**2)
        def mask(v):
            x,y,z=v
            if z<=0:return mp.mpf(0)
            rl=mp.sqrt((ax*x)**2+(ay*y)**2+z*z)
            return z*(view[2]+rv)/(view[2]*rl+z*rv)
        for t,w in [(0,0),(1,1),(0,1),(1,0),(mp.mpf(3)/7,mp.mpf(5)/11)]:
            u=a+(b-a)*t;v=c+(d-c)*w
            z=1-(1+s[2])*v;rad=mp.sqrt(max(mp.mpf(0),1-z*z))
            h=norm([ax*(rad*mp.cos(2*mp.pi*u)+s[0]),ay*(rad*mp.sin(2*mp.pi*u)+s[1]),max(mp.mpf(0),z+s[2])])
            incidence=sum(x*y for x,y in zip(view,h))
            if incidence < -tol:raise RuntimeError('negative closed-domain ideal incidence')
            incidence=max(mp.mpf(0),incidence)
            g=1-eta*eta*(1-incidence*incidence);root=mp.sqrt(max(mp.mpf(0),g))
            if g<=0:fresnel=mp.mpf(1);tir+=1
            else:fresnel=(((eta*incidence-root)/(eta*incidence+root))**2+((incidence-eta*root)/(incidence+eta*root))**2)/2
            reflection=[2*incidence*x-y for x,y in zip(h,view)]
            transmission=norm([(eta*incidence-root)*x-eta*y for x,y in zip(h,view)])
            power=fresnel*mask(reflection)+(1-fresnel)*mask([transmission[0],transmission[1],-transmission[2]])
            if not lo-tol<=power<=hi+tol or not -tol<=power<=1+tol:raise RuntimeError('ideal power escaped unit leaf')
            poles+=int(v==1);checks+=1
        leaves+=1
    if (leaves,checks)!=(24,120) or not tir or not poles:raise RuntimeError('insufficient closed-domain coverage')
    print(f'PASS: 100-digit unit leaves={leaves}, real points={checks}, TIR={tir}, pole points={poles}',flush=True)

if __name__=='__main__':main()
