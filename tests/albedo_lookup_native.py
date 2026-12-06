#!/usr/bin/env python3
"""Adversarial replay of actual cert_albedo_upper against an independent lookup.
This is a numerical correspondence test, not a replacement for Lean proofs.
"""
import argparse, ctypes, math, random, re, struct, subprocess, tempfile
from fractions import Fraction
from pathlib import Path


def f32(x):
    return struct.unpack('<f', struct.pack('<f', x))[0]


def adjacent(x):
    b = struct.unpack('<I', struct.pack('<f', x))[0]
    return [struct.unpack('<f', struct.pack('<I', k))[0]
            for k in (max(0,b-1), b, b+1)]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source', type=Path, required=True)
    ap.add_argument('--lean-endpoints', type=Path, help='endpoint rows emitted by mtlxspec-albedo-lookup')
    ap.add_argument('--lean-results', type=Path, help='complete lookup rows emitted with --lookup')
    ap.add_argument('--lean-checker', type=Path, help='run the Lean lookup checker directly')
    args = ap.parse_args()
    source = args.source.resolve()
    header = (source/'cert_albedo_table.h').read_text()
    centres = [float(x) for x in re.search(r'cert_albedo_eta\[.*?\] = \{([^}]*)\}',header).group(1).split(',')]
    hw = float(re.search(r'#define CERT_ALBEDO_ETA_HALFWIDTH ([0-9.eE+-]+)',header).group(1))
    nm = int(re.search(r'#define CERT_ALBEDO_MU (\d+)',header).group(1))
    na = int(re.search(r'#define CERT_ALBEDO_ALPHA (\d+)',header).group(1))
    body = header.split('cert_albedo_upper_tab',1)[1]
    values = [f32(float(x)) for x in re.findall(r'([0-9]+\.[0-9]+(?:e[+-][0-9]+)?)f',body)]
    assert len(values) == len(centres)*nm*na
    eps = 1e-5
    def reference(mu,alpha,eta):
        if not (0 < mu <= 1 and 0 < alpha <= 1 and math.isfinite(eta)):
            return 1.0
        slabs = [e for e,c in enumerate(centres) if abs(eta-c) <= hw-eps]
        if not slabs:
            return 1.0
        i0,i1 = math.floor((mu-eps)*nm), min(math.floor((mu+eps)*nm),nm-1)
        j0,j1 = math.floor((alpha-eps)*na), min(math.floor((alpha+eps)*na),na-1)
        if i0 < 0 or j0 < 0:
            return 1.0
        return max([0.0]+[values[(slabs[-1]*na+j)*nm+i]
                         for j in range(j0,j1+1) for i in range(i0,i1+1)])
    cases = []
    axes = [0.,-0.,-1.,1.,math.inf,-math.inf,math.nan,2**-149]
    for n in (nm,na):
        for k in range(n+1):
            for x in (k/n,k/n-eps,k/n+eps):
                if x >= 0:
                    axes.extend(adjacent(f32(x)))
    etas = [0.,2.,math.inf,-math.inf,math.nan]
    for c in centres:
        etas.extend([f32(c),*adjacent(f32(c-hw+eps)),*adjacent(f32(c+hw-eps))])
    for x in axes:
        for eta in etas:
            cases.extend([(x,.5,eta),(.5,x,eta)])
    rng = random.Random(20261117)
    cases.extend((f32(rng.random()),f32(rng.random()),f32(rng.choice(centres)+rng.uniform(-hw,hw))) for _ in range(10000))
    with tempfile.TemporaryDirectory(prefix='albedo-lookup-') as tmp:
        if args.lean_checker:
            checker = str(args.lean_checker.resolve())
            args.lean_endpoints = Path(tmp)/'endpoints.txt'
            args.lean_results = Path(tmp)/'results.txt'
            lean_scales = Path(tmp)/'scales.txt'
            lean_promotions = Path(tmp)/'promotions.txt'
            lean_cell_results = Path(tmp)/'cell-results.txt'
            lean_cell_scales = Path(tmp)/'cell-scales.txt'
            for path, extra in [(args.lean_endpoints,[]),(args.lean_results,['--lookup']),(lean_scales,['--scale']),(lean_promotions,['--promotion']),(lean_cell_results,['--lookup-cells']),(lean_cell_scales,['--scale-cells'])]:
                result = subprocess.run([checker,*extra],check=True,capture_output=True,text=True,timeout=180)
                path.write_text(result.stdout)
        probe = Path(tmp)/'probe.c'
        probe.write_text('#include <stdint.h>\n#include <string.h>\n#include "bsdf.c"\ndouble lookup_probe(float m,float a,float e) { return cert_albedo_upper(m,a,e); }\nuint64_t promotion_probe(uint32_t bits) { float f; double d; uint64_t out; memcpy(&f,&bits,4); d=f; memcpy(&out,&d,8); return out; }\ndouble scale_probe(float m,float a,float e) { Layers L; memset(&L,0,sizeof L); L.openpbr_base=1; L.glass_w=1; L.base_specular_weight=1; L.alpha=a; bsdf_set_energy_mode(1); return cert_dielectric_scale(&L,m,e); }\ndouble endpoint_probe(float m,int upper) { return ((double)m + (upper ? CERT_LOOKUP_EPS : -CERT_LOOKUP_EPS))*CERT_ALBEDO_MU; }\n')
        lib = Path(tmp)/'probe.so'
        subprocess.run(['cc','-shared','-fPIC','-O2','-fno-fast-math','-ffp-contract=off','-I',str(source),str(probe),'-lm','-lpthread','-o',str(lib)],check=True)
        fn = ctypes.CDLL(str(lib)).lookup_probe
        fn.argtypes = [ctypes.c_float]*3
        fn.restype = ctypes.c_double
        if args.lean_endpoints:
            endpoint = ctypes.CDLL(str(lib)).endpoint_probe
            endpoint.argtypes = [ctypes.c_float, ctypes.c_int]
            endpoint.restype = ctypes.c_double
            rows = 0
            for line in args.lean_endpoints.read_text().splitlines():
                bits, ln, ld, hn, hd, lf, hf = map(int,line.split())
                m = struct.unpack('<f',struct.pack('<I',bits))[0]
                lo,hi = endpoint(m,0),endpoint(m,1)
                assert Fraction(lo) == Fraction(ln,ld), (bits,'lower',lo,ln,ld)
                assert Fraction(hi) == Fraction(hn,hd), (bits,'upper',hi,hn,hd)
                assert math.floor(lo) == lf and math.floor(hi) == hf
                rows += 1
            assert rows >= 500, 'endpoint replay unexpectedly small'
            print(f'Lean/native rounded endpoints: {rows} rows agree exactly')
        if args.lean_results:
            rows = 0
            for line in args.lean_results.read_text().splitlines():
                mb,ab,eb,num,den = map(int,line.split())
                inputs = [struct.unpack('<f',struct.pack('<I',b))[0] for b in (mb,ab,eb)]
                got = fn(*inputs)
                assert Fraction(got) == Fraction(num,den), (mb,ab,eb,got,num,den)
                rows += 1
            assert rows >= 2000, 'full Lean replay unexpectedly small'
            print(f'Lean/native complete lookup: {rows} rows agree exactly')
        if args.lean_checker:
            scale_fn = ctypes.CDLL(str(lib)).scale_probe
            scale_fn.argtypes = [ctypes.c_float]*3
            scale_fn.restype = ctypes.c_double
            rows = 0
            for line in lean_scales.read_text().splitlines():
                mb,ab,eb,num,den = map(int,line.split())
                inputs = [struct.unpack('<f',struct.pack('<I',b))[0] for b in (mb,ab,eb)]
                got = scale_fn(*inputs)
                assert Fraction(got) == Fraction(num,den), (mb,ab,eb,got,num,den)
                rows += 1
            assert rows >= 2000
            print(f'Lean/native rounded scale: {rows} rows agree exactly')
        if args.lean_checker:
            promote_fn = ctypes.CDLL(str(lib)).promotion_probe
            promote_fn.argtypes = [ctypes.c_uint32]
            promote_fn.restype = ctypes.c_uint64
            rows = 0
            for line in lean_promotions.read_text().splitlines():
                before,after = map(int,line.split())
                assert promote_fn(before) == after, (before,after,promote_fn(before))
                rows += 1
            assert rows >= 7000
            print(f'Lean/native finite promotion: {rows} encodings agree exactly')
        if args.lean_checker:
            for label,path,operation in [('lookup',lean_cell_results,fn),('scale',lean_cell_scales,scale_fn)]:
                rows = 0
                for line in path.read_text().splitlines():
                    mb,ab,eb,num,den = map(int,line.split())
                    inputs = [struct.unpack('<f',struct.pack('<I',b))[0] for b in (mb,ab,eb)]
                    got=operation(*inputs)
                    assert Fraction(got)==Fraction(num,den),(label,mb,ab,eb,got,num,den)
                    rows+=1
                assert rows==16384, 'installed-cell replay must cover every table cell'
                print(f'Lean/native installed-cell {label}: {rows} rows agree exactly')
        for case in cases:
            got,want = fn(*case), reference(*case)
            if got != want:
                raise AssertionError((case,got,want))
    print(f'albedo lookup native: {len(cases)} cases agree exactly')

if __name__ == '__main__':
    main()
