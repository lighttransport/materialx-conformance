#!/usr/bin/env python3
"""Check the normal-view native sampler/NDF against the derived GGX measure."""
import argparse
import ctypes
import math
from pathlib import Path
import shutil
import subprocess
import tempfile
import mpmath as mp


def f32(x):return ctypes.c_float(x).value


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',action='append',type=Path,required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    mp.mp.dps=100
    with tempfile.TemporaryDirectory(prefix='ggx-half-measure-') as tmp:
        for i,source in enumerate(args.source):
            libpath=Path(tmp)/f'probe{i}.so'
            subprocess.run([cc,'-std=c11','-shared','-fPIC','-O2','-I',str(source),
                str(Path(__file__).with_name('ggx_half_measure_probe.c')),
                '-lm','-lpthread','-o',str(libpath)],check=True)
            fn=ctypes.CDLL(str(libpath)).ggx_half_measure_probe
            fn.argtypes=[ctypes.c_float,ctypes.c_float,ctypes.c_float,ctypes.POINTER(ctypes.c_double)];fn.restype=None
            count=0;worst_c=worst_d=worst_g=0
            for a0 in [.03125,.1,.25,.5,1.]:
                a=mp.mpf(f32(a0))
                # Independent projected-density normalization in c coordinates.
                pdf=lambda c:2*a*a*c/(1+(a*a-1)*c*c)**2
                total=mp.quad(pdf,[0,mp.mpf('.9'),mp.mpf('.99'),1])
                if abs(total-1)>mp.mpf('1e-80'):raise RuntimeError('density normalization cross-check')
                for u10 in [0.,.125,.37,.75,.999]:
                    for u20 in [0.,.0001,.1,.5,.9,.999,.999999]:
                        u1=mp.mpf(f32(u10));u2=mp.mpf(f32(u20));t=mp.sqrt(1-u2)
                        c=t/mp.sqrt(a*a+(1-a*a)*t*t)
                        out=(ctypes.c_double*5)();fn(float(a),float(u1),float(u2),out)
                        if not all(math.isfinite(v) for v in out):raise RuntimeError('nonfinite native output')
                        if abs(sum(v*v for v in out[:3])-1)>5e-7:raise RuntimeError('nonunit native half vector')
                        ec=float(abs(mp.mpf(out[2])-c))
                        cn=mp.mpf(out[2]);expected_d=a*a/(mp.pi*(1-cn*cn+a*a*cn*cn)**2)
                        ed=float(abs(mp.mpf(out[3])-expected_d)/expected_d)
                        expected_g=2*cn/(cn+mp.sqrt(a*a+(1-a*a)*cn*cn))
                        eg=float(abs(mp.mpf(out[4])-expected_g))
                        # The cap's 1-z*z subtraction loses relative accuracy near z=-1;
                        # this finite-sample gate is not a certified FP reserve.
                        if ec>1e-6 or ed>2e-4 or eg>3e-7:
                            raise RuntimeError(f'native measure mismatch {a0,u10,u20}: {ec,ed,eg}')
                        worst_c=max(worst_c,ec);worst_d=max(worst_d,ed);worst_g=max(worst_g,eg);count+=1
            print(f'PASS {source}: {count} normal-view sampler/NDF cases; max cosine {worst_c:.3g}, relative D {worst_d:.3g}, G {worst_g:.3g}; five normalized densities')
    return 0

if __name__=='__main__':raise SystemExit(main())
