#!/usr/bin/env python3
"""Check the native normal-view transmission cone and inverse Snell Jacobian."""
import argparse
import ctypes
import math
from pathlib import Path
import shutil
import subprocess
import tempfile
import mpmath as mp


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',action='append',type=Path,required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    mp.mp.dps=100
    ptr=ctypes.POINTER(ctypes.c_double)
    with tempfile.TemporaryDirectory(prefix='transmission-support-') as tmp:
        for index,source in enumerate(args.source):
            library=Path(tmp)/f'probe{index}.so'
            subprocess.run([cc,'-std=c11','-shared','-fPIC','-O2','-I',str(source),
                str(Path(__file__).with_name('microfacet_transport_probe.c')),
                '-lm','-lpthread','-o',str(library)],check=True)
            fn=ctypes.CDLL(str(library)).microfacet_transport_probe
            fn.argtypes=[ctypes.c_float,ctypes.c_float,ptr,ptr,ptr];fn.restype=None
            accepted=rejected=0;worst=0
            for eta0 in [.5,2/3,.9,1.1,1.5,2.]:
                eta=mp.mpf(ctypes.c_float(eta0).value)
                cutoff=min(eta,1/eta)
                zs=[mp.mpf(str(x)) for x in [.01,.1,.25,.5,.75,.9,.99]]+[cutoff-mp.mpf('.001'),cutoff+mp.mpf('.001')]
                for z in zs:
                    # Float rounding can move the exact cone boundary; test both
                    # sides at a margin, leaving critical-point reserves separate.
                    if abs(z-cutoff)<mp.mpf('.0001'):continue
                    for phi in [0.,.8,2.3]:
                        w=[mp.sqrt(1-z*z)*mp.cos(phi),mp.sqrt(1-z*z)*mp.sin(phi),-z]
                        for alpha in [.3,.8]:
                            view=(ctypes.c_double*3)(0,0,1);light=(ctypes.c_double*3)(*map(float,w));out=(ctypes.c_double*4)()
                            fn(float(eta),alpha,view,light,out)
                            if not all(math.isfinite(x) for x in out):raise RuntimeError('nonfinite transmission output')
                            if z<cutoff:
                                if out[0]!=0 or out[1]!=0:raise RuntimeError(f'outside-cone direction accepted: {eta0,float(z),phi}')
                                rejected+=1;continue
                            if out[0]<=0 or out[1]<0:raise RuntimeError(f'inside-cone direction rejected: {eta0,float(z),phi}')
                            c=abs(z-eta)/mp.sqrt(1+eta*eta-2*eta*z)
                            s=mp.sqrt(1-eta*eta*(1-c*c));k=eta*c-s
                            inverse=z-(eta*(1-c*c)+c*s)
                            if abs(inverse)>mp.mpf('1e-85'):raise RuntimeError('independent inverse identity')
                            expected=s/(k*k)
                            error=float(abs(mp.mpf(out[2])-expected)/expected)
                            if error>8e-4:raise RuntimeError(f'native inverse Jacobian mismatch: {eta0,float(z),phi,error}')
                            worst=max(worst,error);accepted+=1
            if accepted<70 or rejected<70:raise RuntimeError('insufficient support coverage')
            print(f'PASS {source}: {accepted} accepted-cone, {rejected} rejected-cone cases; max relative inverse Jacobian error {worst:.3g}')
    return 0

if __name__=='__main__':raise SystemExit(main())
