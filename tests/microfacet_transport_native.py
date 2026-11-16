#!/usr/bin/env python3
"""Check native refraction Jacobian/power identities against independent real geometry."""
import argparse
import ctypes
import math
from pathlib import Path
import shutil
import subprocess
import tempfile
import mpmath as mp


def f32(x): return ctypes.c_float(x).value


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',action='append',type=Path,required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc: return 77
    mp.mp.dps=100
    ptr=ctypes.POINTER(ctypes.c_double)
    with tempfile.TemporaryDirectory(prefix='microfacet-transport-') as tmp:
        for index,source in enumerate(args.source):
            library=Path(tmp)/f'probe{index}.so'
            subprocess.run([cc,'-std=c11','-shared','-fPIC','-O2','-I',str(source),
                str(Path(__file__).with_name('microfacet_transport_probe.c')),
                '-lm','-lpthread','-o',str(library)],check=True)
            lib=ctypes.CDLL(str(library));fn=lib.microfacet_transport_probe
            fn.argtypes=[ctypes.c_float,ctypes.c_float,ptr,ptr,ptr];fn.restype=None
            fresnel=lib.microfacet_transport_fresnel
            fresnel.argtypes=[ctypes.c_float,ctypes.c_float];fresnel.restype=ctypes.c_float
            count=tir=0;worst_jac=worst_power=0
            for eta0 in [.5,2/3,.9,1.1,1.5,2.]:
                eta=mp.mpf(f32(eta0))
                for mu0 in [.1,.5,1.]:
                    mu=mp.mpf(f32(mu0));v=[mp.sqrt(1-mu*mu),mp.mpf(0),mu]
                    for nh0 in [.2,.5,.8,.99]:
                        nh=mp.mpf(f32(nh0))
                        for phi in [0.,.8,2.3]:
                            h=[mp.sqrt(1-nh*nh)*mp.cos(phi),mp.sqrt(1-nh*nh)*mp.sin(phi),nh]
                            c=sum(x*y for x,y in zip(v,h))
                            if c<=mp.mpf('.02'):continue
                            g=1-eta*eta*(1-c*c)
                            if g<=0:
                                if fresnel(float(eta),float(c))!=1:raise RuntimeError('native TIR Fresnel not one')
                                tir+=1;continue
                            if g<mp.mpf('.01'):continue
                            s=mp.sqrt(g);k=eta*c-s;w=[k*x-eta*y for x,y in zip(h,v)]
                            if w[2]>=-mp.mpf('.02'):continue
                            jac=s/(k*k)
                            for a0 in [.3,.8]:
                                a=mp.mpf(f32(a0))
                                vbuf=(ctypes.c_double*3)(*map(float,v));wbuf=(ctypes.c_double*3)(*map(float,w))
                                out=(ctypes.c_double*4)();fn(float(eta),float(a),vbuf,wbuf,out)
                                if not all(math.isfinite(x) for x in out) or out[0]<=0:raise RuntimeError('regular branch rejected')
                                rs=(eta*c-s)/(eta*c+s);rp=(c-eta*s)/(c+eta*s);f=(rs*rs+rp*rp)/2
                                def g1(z):return 2*z/(z+mp.sqrt(a*a+(1-a*a)*z*z))
                                gv,gl=g1(mu),g1(-w[2])
                                mask=gl/(gv+gl-gv*gl)
                                power=(1-f)*mask
                                ej=float(abs(mp.mpf(out[2])-jac)/jac)
                                ep=float(abs(mp.mpf(out[3])-power))
                                if ej>3e-4 or ep>3e-5:raise RuntimeError(f'Jacobian/power mismatch {eta0,mu0,nh0,phi,a0}: {ej,ep}')
                                worst_jac=max(worst_jac,ej);worst_power=max(worst_power,ep);count+=1
            if count<100 or tir<10:raise RuntimeError('insufficient transport coverage')
            # Native near-unit-IOR guard leaves the straight-through/delta case separate.
            out=(ctypes.c_double*4)();v=(ctypes.c_double*3)(0,0,1);w=(ctypes.c_double*3)(0,0,-1)
            fn(1.,.3,v,w,out)
            if out[0]!=0 or out[1]!=0:raise RuntimeError('unit-IOR regular map was not rejected')
            print(f'PASS {source}: {count} regular Jacobian/power cases, {tir} TIR cases; max relative J {worst_jac:.3g}, absolute power {worst_power:.3g}')
    return 0

if __name__=='__main__':raise SystemExit(main())
