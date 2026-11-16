#!/usr/bin/env python3
"""Check the proved EON grazing limits against both native implementations."""
import argparse
import ctypes
import math
from pathlib import Path
import shutil
import subprocess
import tempfile
try:
    import numpy as np
except ImportError:
    raise SystemExit(77)


def grid(n):
    z,w=np.polynomial.legendre.leggauss(n)
    ci=(z+1)/2
    phi=np.concatenate([(z+1)*math.pi/4+k*math.pi/2 for k in range(4)])
    wp=np.tile(w*math.pi/4,4)
    ci,phi=np.meshgrid(ci,phi,indexing='ij')
    r=np.sqrt(1-ci*ci)
    wi=np.ascontiguousarray(np.stack((r*np.cos(phi),r*np.sin(phi),ci),-1).reshape(-1,3))
    weights=np.ascontiguousarray((w[:,None]/2*ci*wp).reshape(-1))
    return wi,weights


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',action='append',required=True)
    args=ap.parse_args()
    cc=shutil.which('cc')
    if not cc:
        return 77
    grids=[grid(n) for n in (96,192)]
    with tempfile.TemporaryDirectory(prefix='eon-grazing-') as tmp:
        for index,source in enumerate(args.source):
            library=Path(tmp)/f'probe{index}.so'
            subprocess.run([cc,'-shared','-fPIC','-O2','-I',source,
                str(Path(__file__).with_name('eon_grazing_probe.c')),'-lm','-lpthread','-o',str(library)],check=True)
            fn=ctypes.CDLL(str(library)).eon_grazing_probe
            ptr=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
            fn.argtypes=[ctypes.c_float,ctypes.c_float,ctypes.c_int,ptr,ptr,ptr]
            fn.restype=None
            count=0
            for sigma in (0.,.2,.75,1.):
                for view in (.01,.0001,.000001,0.):
                    outputs=[]
                    for wi,weights in grids:
                        out=np.empty(4,dtype=np.float64)
                        fn(sigma,view,len(wi),wi,weights,out)
                        assert np.isfinite(out).all()
                        outputs.append(out)
                    assert np.max(np.abs(outputs[1]-outputs[0]))<5e-5, (sigma,view,outputs)
                    actual=outputs[1]
                    rho=np.array([.2,.6,1.])
                    avg=(1+(2/3-28/(15*math.pi))*sigma)/(1+(.5-2/(3*math.pi))*sigma)
                    expected=rho*actual[0]+rho*rho*avg/(1-rho*(1-avg))*(1-actual[0])
                    assert np.max(np.abs(actual[1:]-expected))<5e-5,(sigma,view,actual,expected)
                    assert np.max(actual[1:]-rho)<5e-5
                    if view==0:
                        assert abs(actual[0]-1)<1e-12
                        assert np.max(np.abs(actual[1:]-rho))<5e-5
                    count+=1
            print(f'{source}: {count} converged EON endpoint/near-endpoint cases pass')
    return 0

if __name__=='__main__':
    raise SystemExit(main())
