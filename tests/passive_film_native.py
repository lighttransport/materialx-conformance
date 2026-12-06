#!/usr/bin/env python3
"""Compare passive channel films with independent high-precision Fresnel amplitudes."""
import argparse
import ctypes as ct
from itertools import product
from pathlib import Path
import random
import shutil
import struct
import subprocess
import tempfile


def f32(x):
    return struct.unpack('f',struct.pack('f',x))[0]


def oracle(mp, cosine, eta, extinction, thickness, film, wavelength):
    c,n,k,d,nf=map(mp.mpf,(cosine,eta,extinction,thickness,film))
    tangent=1-c*c
    ns=mp.mpc(n,k)
    qs=mp.sqrt(ns*ns-tangent)
    qf=mp.sqrt(nf*nf-tangent)
    powers=[]
    for p in (False,True):
        y0=1/c if p else c
        ys=ns*ns/qs if p else qs
        if not d or nf==1:
            r=(y0-ys)/(y0+ys)
        else:
            yf=nf*nf/qf if p else qf
            r01=(y0-yf)/(y0+yf)
            r12=(yf-ys)/(yf+ys)
            propagation=mp.exp(4j*mp.pi*d*qf/wavelength)
            r=(r01+r12*propagation)/(1+r01*r12*propagation)
        powers.append(abs(r)**2)
    return float(sum(powers)/2)


def check_source(source, cc, tmp, mp):
    library=tmp/'film.so'
    subprocess.run([cc,'-std=c11','-O2','-shared','-fPIC','-fno-fast-math',
        '-frounding-math','-ffp-contract=off',str(source/'passive_film.c'),'-lm','-o',str(library)],check=True)
    # A separate unique path avoids dlopen reusing another source's shared object.
    lib=ct.CDLL(str(library))
    fn=lib.mtlx_passive_film
    arr=ct.c_float*3
    fn.argtypes=[ct.c_float,ct.POINTER(ct.c_float),ct.POINTER(ct.c_float),ct.c_float,ct.c_float,ct.POINTER(ct.c_float)]
    fn.restype=ct.c_int
    rng=random.Random(620550460)
    cases=[]
    substrates=[((1.,1.,1.),(0.,0.,0.)),((1.5,1.5,1.5),(0.,0.,0.)),
        ((.3,.7,1.2),(0.,0.,0.)),((.15,.7,1.4),(3.1,2.5,1.8))]
    for c,nf,d,substrate in product((1.,.8,.3,1e-5),(.3,.8,1.,1.3,2.5),(0.,.001,500.,2000.),substrates):
        cases.append((c,*substrate,d,nf))
    for _ in range(250):
        cases.append((10**rng.uniform(-5,0),tuple(10**rng.uniform(-1.5,.6) for _ in range(3)),
            tuple(0. if rng.random()<.5 else 10**rng.uniform(-3,1) for _ in range(3)),
            rng.uniform(0,3000),10**rng.uniform(-1,.6)))
    maximum=0.
    mp.mp.dps=140
    for cosine,eta,extinction,d,film in cases:
        cosine,d,film=map(f32,(cosine,d,film)); eta=tuple(map(f32,eta)); extinction=tuple(map(f32,extinction))
        result=arr(-1,-1,-1)
        if not fn(cosine,arr(*eta),arr(*extinction),d,film,result):
            raise AssertionError(f'valid film rejected: {cosine,eta,extinction,d,film}')
        for lane,wavelength in enumerate((620,550,460)):
            value=result[lane]
            if not 0<=value<=1: raise AssertionError(f'nonpassive channel {value}')
            wanted=oracle(mp,cosine,eta[lane],extinction[lane],d,film,wavelength)
            error=abs(value-wanted); maximum=max(maximum,error)
            if error>5e-7:
                raise AssertionError(f'film mismatch: {value} != {wanted}, error {error}, {cosine,eta,extinction,d,film,lane}')
    # Grazing, extreme exponents and opaque evanescent films exercise stability;
    # these tests claim passivity only, not high-phase physical accuracy.
    stress=0
    for _ in range(1500):
        cosine=f32(2**rng.uniform(-149,0))
        eta=arr(*(f32(2**rng.uniform(-149,127)) for _ in range(3)))
        extinction=arr(*(f32(2**rng.uniform(-149,127)) for _ in range(3)))
        d=f32(2**rng.uniform(-149,127)); nf=f32(2**rng.uniform(-149,127))
        result=arr(-1,-1,-1)
        if not fn(cosine,eta,extinction,d,nf,result):
            if list(result)!=[-1.,-1.,-1.]: raise AssertionError('failed film modified output')
            raise AssertionError(f'finite stress film rejected: {cosine,list(eta),list(extinction),d,nf}')
        if not all(0<=x<=1 for x in result): raise AssertionError('stress film nonpassive')
        stress+=1
    for cosine in (1.,.3,2**-149):
        result=arr(-1,-1,-1)
        if not fn(cosine,arr(1,1,1),arr(0,0,0),1e30,1.,result) or max(result)>2e-7:
            raise AssertionError('matched air-film/substrate limit failed')
    for args in ((0.,arr(1,1,1),arr(0,0,0),1.,1.),
                 (1.,arr(-1,1,1),arr(0,0,0),1.,1.),
                 (1.,arr(1,1,1),arr(-1,0,0),1.,1.),
                 (1.,arr(1,1,1),arr(0,0,0),-1.,1.),
                 (1.,arr(1,1,1),arr(0,0,0),1.,float('nan'))):
        result=arr(-1,-1,-1)
        if fn(*args,result) or list(result)!=[-1.,-1.,-1.]: raise AssertionError('invalid film accepted/modified output')
    print(f'PASS: {source}: {len(cases)*3} high-precision polarized-channel checks, {stress} finite stress films; max error {maximum:.4g}')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--require-oracle',action='store_true')
    ap.add_argument('--source',action='append',type=Path,required=True)
    args=ap.parse_args()
    cc=shutil.which('cc')
    try:
        import mpmath as mp
    except ImportError:
        print('mpmath unavailable'); return 2 if args.require_oracle else 77
    if not cc: return 2 if args.require_oracle else 77
    with tempfile.TemporaryDirectory(prefix='passive-film-') as tmp:
        for index,source in enumerate(args.source):
            work=Path(tmp)/str(index); work.mkdir()
            check_source(source,cc,work,mp)
    return 0

if __name__=='__main__':
    raise SystemExit(main())
