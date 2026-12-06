#!/usr/bin/env python3
"""Cross-check outgoing native SS angular quadrature against certified radial power."""
import argparse
import ctypes
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import tempfile
import mpmath as mp
import numpy as np
from verified_normal_native import density


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',action='append',type=Path,required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    mp.mp.dps=80
    references={}
    for a0 in [.25,.5,1.]:
        for e0 in [.5,2/3,1.5,2.]:
            a=mp.mpf(ctypes.c_float(a0).value);e=mp.mpf(ctypes.c_float(e0).value)
            cuts=[mp.mpf(0),a/mp.sqrt(1+a*a),mp.mpf(1)]
            if e>1:
                c=mp.sqrt(1-1/(e*e));cuts.append(a*c/mp.sqrt(1-(1-a*a)*c*c))
            references[a0,e0]=mp.quad(lambda t:density(t,a,e),sorted(cuts))
    grids=[]
    for n in [128,256]:
        x,w=np.polynomial.legendre.leggauss(n)
        grids.append((np.ascontiguousarray((x+1)/2),np.ascontiguousarray(w/2)))
    ptr=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
    with tempfile.TemporaryDirectory(prefix='joint-angular-') as tmp:
        for index,source in enumerate(args.source):
            library=Path(tmp)/f'probe{index}.so'
            subprocess.run([cc,'-std=c11','-shared','-fPIC','-O2','-I',str(source),
                str(Path(__file__).with_name('ggx_joint_angular_probe.c')),
                '-lm','-lpthread','-o',str(library)],check=True)
            fn=ctypes.CDLL(str(library)).ggx_joint_angular_probe
            fn.argtypes=[ctypes.c_float,ctypes.c_float,ctypes.c_int,ptr,ptr,ptr];fn.restype=None
            worst=0;count=0
            for (a0,e0),reference in references.items():
                eta=ctypes.c_float(e0).value;cutoff=min(eta,1/eta);values=[]
                for r,weights in grids:
                    z=np.ascontiguousarray(cutoff+(1-cutoff)*r);out=np.empty((len(r),2),dtype=np.float64)
                    fn(a0,eta,len(r),r,z,out)
                    if not np.isfinite(out).all() or (out<0).any():raise RuntimeError('invalid native angular output')
                    transmission=(1-cutoff)*(weights@out[:,1])
                    # Reflection has a square-root Fresnel cusp at the TIR
                    # threshold. Split it rather than hiding nonconvergence.
                    tir_r=1-2/(eta*eta) if eta>1 else -1
                    if 0<tir_r<1:
                        reflection=0.
                        for lower,upper in [(0.,tir_r),(tir_r,1.)]:
                            rr=np.ascontiguousarray(lower+(upper-lower)*r)
                            block=np.empty_like(out);fn(a0,eta,len(rr),rr,z,block)
                            if not np.isfinite(block).all() or (block<0).any():raise RuntimeError('invalid split angular output')
                            reflection+=(upper-lower)*(weights@block[:,0])
                    else:reflection=weights@out[:,0]
                    values.append(float(reflection+transmission))
                error=abs(values[-1]-float(reference));worst=max(worst,error)
                if abs(values[-1]-values[0])>3e-5 or error>3e-5:
                    raise RuntimeError(f'outgoing/radial integral mismatch {a0,e0}: {values}, ref={reference}')
                if (a0,e0)==(1.,.5):
                    lower=Fraction(60783053588427383505,73786976294838206464)
                    upper=Fraction(60797425199893471997,73786976294838206464)
                    if not float(lower)<=values[-1]<=float(upper):raise RuntimeError('native SS integral outside completed normal certificate')
                count+=1
            print(f'PASS {source}: {count} outgoing/radial SS integrals, 128/256 convergence; max absolute error {worst:.3g}; native normal case inside certified bounds')
    return 0

if __name__=='__main__':raise SystemExit(main())
