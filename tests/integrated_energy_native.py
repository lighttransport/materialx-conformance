#!/usr/bin/env python3
"""Quadrature of actual native layer responses; conditional Lean budgets are diagnostics.

Builds a test-only translation unit including bsdf.c, without changing either renderer.
Reports convergence before classifying energy/budget violations. No image metric or fitted
exposure is used. Each RGB channel is integrated independently against projected solid angle.
"""
import argparse
import ctypes
import itertools
import json
import math
from pathlib import Path
import shutil
import subprocess
import tempfile
import sys

try:
    import numpy as np
except ImportError:
    sys.exit(77)


def grid(n):
    c, w = np.polynomial.legendre.leggauss(n)
    c, w = (c + 1) / 2, w / 2
    z, wz = np.polynomial.legendre.leggauss(n)
    phi = np.concatenate(((z+1)*math.pi/2, math.pi+(z+1)*math.pi/2))
    wp = np.tile(wz*math.pi/2, 2)
    c, phi = np.meshgrid(c, phi, indexing='ij')
    r = np.sqrt(1-c*c)
    wi = np.ascontiguousarray(np.stack((r*np.cos(phi), r*np.sin(phi), c), -1).reshape(-1,3))
    weight = (w[:,None]*c*wp[None,:]).reshape(-1)
    return wi, weight


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source', action='append', required=True, help='NAME=directory containing bsdf.c')
    ap.add_argument('--report', type=Path)
    ap.add_argument('--expectations', type=Path,
        default=Path(__file__).with_name('integrated-energy-findings.json'))
    ap.add_argument('--max-order', type=int, default=384)
    args=ap.parse_args()
    cc=shutil.which('cc')
    if not cc:
        print('C compiler unavailable'); return 77
    grids={n:grid(n) for n in (96,192,384) if n<=args.max_order}
    if len(grids)<2:
        ap.error('--max-order must permit at least two quadrature orders')
    results=[]
    with tempfile.TemporaryDirectory(prefix='mtlx-energy-') as tmp:
        for item in args.source:
            name, source=item.split('=',1)
            libpath=Path(tmp)/f'{name}.so'
            ms_available='bsdf_set_dielectric_multiscatter' in (Path(source)/'bsdf.h').read_text()
            flags=['-DENERGY_HAS_DIELECTRIC_MS=1'] if ms_available else []
            subprocess.run([cc,'-shared','-fPIC','-O2',*flags,'-I',source,
                str(Path(__file__).with_name('integrated_energy_probe.c')),
                '-lm','-lpthread','-o',str(libpath)],check=True)
            fn=ctypes.CDLL(str(libpath)).energy_probe
            ptr=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
            fn.argtypes=[ctypes.c_int]*3+[ctypes.c_float]*4+[ctypes.c_int,ptr,ptr]
            fn.restype=None
            for mode,eon,rough,metal,coat,view in itertools.product(
                    (0,1),(0,1),(.3,.7,1.),(0.,.5,1.),(0.,.6),(1.,.5,.05)):
                previous=None; converged=False
                for n,(wi,weight) in grids.items():
                    samples=np.empty((len(wi),7,3),dtype=np.float64)
                    fn(mode,eon,0,rough,metal,coat,view,len(wi),wi,samples)
                    if not np.isfinite(samples).all() or samples[:,:5,:].min() < -2e-5:
                        raise AssertionError(f'{name}: nonfinite/negative response')
                    energies=np.einsum('n,nkc->kc',weight,samples[:,:5,:])
                    throughput=samples[0,5:,:].copy()
                    if np.max(np.abs(samples[:,5:,:]-throughput))>2e-5:
                        raise AssertionError('throughput varies with incident direction')
                    if np.max(np.abs(energies[4]-(energies[3]+throughput[1]*energies[2])))>2e-5:
                        raise AssertionError('coat decomposition mismatch')
                    if np.max(np.abs(energies[2]-(energies[1]+throughput[0]*energies[0])))>2e-5:
                        raise AssertionError('base layer decomposition mismatch')
                    # Independent closed-form albedo from the proved Lambert/EON equations.
                    rho=np.array([1.,.6,.2])
                    expected_base=(1-metal)*rho
                    if eon:
                        sigma=.7
                        a=1/(1+(.5-2/(3*math.pi))*sigma)
                        avg=a*(1+(2/3-28/(15*math.pi))*sigma)
                        sn=math.sqrt(1-view*view)
                        g=sn*(math.acos(view)-sn*view)+(2/3)*(sn*(1-sn**3)/view-sn)
                        ev=a*(1+sigma*g/math.pi)
                        mult=rho*rho*avg/(1-rho*(1-avg))
                        expected_base=(1-metal)*(rho*ev+mult*(1-ev))
                    if np.max(np.abs(energies[0]-expected_base))>5e-4:
                        raise AssertionError('native diffuse albedo differs from Lambert/EON closed form')
                    if mode==0:
                        # Independent isotropic GGX quadrature (same BRDF as the Lean adapter).
                        wo=np.array([math.sqrt(1-view*view),0.,view])
                        h=wi+wo; h/=np.linalg.norm(h,axis=1)[:,None]
                        alpha=rough*rough; nl=wi[:,2]; nh=h[:,2]; vh=h@wo
                        d=alpha*alpha/(math.pi*(nh*nh*(alpha*alpha-1)+1)**2)
                        vis=2*view*nl/(view*np.sqrt(alpha*alpha+(1-alpha*alpha)*nl*nl)
                            +nl*math.sqrt(alpha*alpha+(1-alpha*alpha)*view*view))
                        f0=(1-metal)*.04+metal*rho
                        fresnel=f0+(1-f0)*(1-np.clip(vh,0,1))[:,None]**5
                        reference=np.einsum('n,nc->c',weight*d*vis/(4*view*nl),fresnel)
                        if np.max(np.abs(energies[1]-reference))>5e-4:
                            raise AssertionError('native raw GGX differs from independent model quadrature')
                    # The opt-in flag compensates transmission, absent in this opaque suite.
                    check=np.empty_like(samples[:1])
                    fn(mode,eon,1,rough,metal,coat,view,1,wi[:1],check)
                    if np.max(np.abs(check-samples[:1]))>2e-5:
                        raise AssertionError('transmission-only flag changed opaque response')
                    delta=None if previous is None else float(np.max(np.abs(energies-previous)))
                    if delta is not None and delta<=5e-4:
                        converged=True; break
                    previous=energies
                row=dict(source=name,dielectric_ms_available=ms_available,openpbr=mode,eon=eon,roughness=rough,metalness=metal,
                    coat=coat,view_cos=view,order=n,converged=converged,delta=delta,
                    underlying=energies[0].tolist(),specular=energies[1].tolist(),
                    substrate=energies[2].tolist(),coat_albedo=energies[3].tolist(),
                    composed=energies[4].tolist(),base_throughput=throughput[0].tolist(),
                    coat_throughput=throughput[1].tolist())
                # At full metalness there is no diffuse base; its unused throughput is zero.
                row['base_budget_excess']=(throughput[0]+energies[1]-1).tolist()
                row['coat_budget_excess']=(throughput[1]+energies[3]-1).tolist()
                row['energy_excess']=(energies[4]-1).tolist()
                results.append(row)
            rows=[r for r in results if r['source']==name]
            print(f'{name}: {len(rows)} cases; unconverged={sum(not r["converged"] for r in rows)}; '
                  f'max energy excess={max(max(r["energy_excess"]) for r in rows):.6g}; '
                  f'base budget excess={max(max(r["base_budget_excess"]) for r in rows):.6g}; '
                  f'coat budget excess={max(max(r["coat_budget_excess"]) for r in rows):.6g}')
    # Only converged cases can establish findings. A missing/changed finding also
    # requires review; this is an explicit finding registry, not an energy-pass claim.
    if any(not r['converged'] for r in results):
        if args.report:
            args.report.write_text(json.dumps(results,indent=2)+'\n')
        return 1
    keyfields=('openpbr','eon','roughness','metalness','coat','view_cos')
    fields=('energy_excess','base_budget_excess','coat_budget_excess')
    expected=json.loads(args.expectations.read_text())
    expected={tuple(x['case']):x['excess'] for x in expected['findings']}
    by_source={}
    for name in {r['source'] for r in results}:
        actual={tuple(r[k] for k in keyfields)+(field,):max(r[field])
            for r in results if r['source']==name for field in fields if max(r[field])>1e-3}
        if actual.keys()!=expected.keys():
            raise AssertionError(f'{name}: finding set changed: added={actual.keys()-expected.keys()}, '
                                 f'removed={expected.keys()-actual.keys()}')
        for key,value in actual.items():
            if abs(value-expected[key])>1e-3:
                raise AssertionError(f'{name}: finding magnitude changed: {key}: {value} vs {expected[key]}')
        rows={tuple(r[k] for k in keyfields):r for r in results if r['source']==name}
        by_source[name]=rows
    first=next(iter(by_source.values()))
    for rows in by_source.values():
        for key,row in rows.items():
            for field in ('underlying','specular','substrate','coat_albedo','composed',
                          'base_throughput','coat_throughput'):
                if max(abs(a-b) for a,b in zip(row[field],first[key][field]))>2e-5:
                    raise AssertionError(f'native source parity failed: {key}: {field}')
    print(f'Native parity and {len(expected)} registered energy/budget findings verified per source')
    if args.report:
        args.report.write_text(json.dumps(results,indent=2)+'\n')
    return int(any(not r['converged'] for r in results))

if __name__=='__main__':
    sys.exit(main())
