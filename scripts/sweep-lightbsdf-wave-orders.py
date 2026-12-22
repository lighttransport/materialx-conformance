"""EXT-006 go/no-go: LightRT's first-order and all-order lobes against the GHS transform.

Compiles tests/lightbsdf_wave_orders.c with the sibling LightRT header and compares the
compiled binary32 kernel with the transform for a pure metal, over height, correlation
length, wavelength, angle and F0. L1 is the integral of |model - reference| over the
hemisphere, as a fraction of the incident light. The reference is not energy capped;
where its own albedo exceeds one, no conserving model can match it, so those cases are
summarized apart. Surfaces with a second, finer height field are checked for energy, reciprocity,
pdf mass and sampling. Needs numpy and scipy; about a minute on 8 threads.
"""
import argparse, ctypes, subprocess, sys, tempfile
from math import cos, pi, radians, sin
from pathlib import Path
import numpy as np

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root.parent/'lightusd-assets/spectral/scripts'))
from fit_wave_lobes import continuous

ap = argparse.ArgumentParser(); ap.add_argument('--verbose', action='store_true'); args = ap.parse_args()
tmp = tempfile.TemporaryDirectory(); so = Path(tmp.name)/'w.so'
subprocess.run(['cc', '-O2', '-w', '-fopenmp', '-shared', '-fPIC', '-I', root.parent/'lightrt/examples/mtlxrender',
                root/'tests/lightbsdf_wave_orders.c', '-lm', '-o', so], check=True)
lib = ctypes.CDLL(str(so)); F = ctypes.c_float; P = np.ctypeslib.ndpointer(np.float32); Q = np.ctypeslib.ndpointer(np.float64)
lib.wave_eval.argtypes = [F]*5+[P, P, ctypes.c_int, P, P]; lib.wave_eval.restype = F
lib.wave_sample.argtypes = [F]*5+[P, ctypes.c_int, Q]; lib.wave_sample.restype = None
lib.wave_fine.argtypes = [F]*2; lib.wave_fine.restype = None

# log density of the transform on (log g, log r), r in units of its own width
G = np.geomspace(1e-5, 3000, 90); wide = np.maximum(1, np.sqrt(G*np.log(G+2))); X = np.linspace(np.log(3e-3), np.log(400), 130)
T = []
for g, w in zip(G, wide):
    r = np.exp(X)*w
    near = r < 40*w
    d = np.empty_like(r); d[near] = continuous(g, r[near])
    i = near.sum()-1                       # beyond 40 widths the single-scatter tail r^-4 rules
    d[~near] = d[i]*(r[i]/r[~near])**4
    T.append(np.log(np.maximum(d, 1e-300)/-np.expm1(-g)))
T = np.array(T)


def reference(g, r):
    x = np.clip(np.log(np.maximum(g, G[0])/G[0])/np.log(G[-1]/G[0])*(len(G)-1), 0, len(G)-1.000001)
    i = x.astype(int); a = x-i
    w = np.maximum(1, np.sqrt(g*np.log(g+2)))
    y = np.clip((np.log(np.maximum(r, 1e-30)/w)-X[0])/(X[1]-X[0]), 0, len(X)-1.000001); j = y.astype(int); b = y-j
    v = (1-a)*((1-b)*T[i, j]+b*T[i, j+1])+a*((1-b)*T[i+1, j]+b*T[i+1, j+1])
    return np.exp(v)*-np.expm1(-g)


rows = []; worst_rec = top = 0
th = (np.arange(48)+.5)*2*pi/48
for h in (13, 27, 91, 138, 280, 808):
    for length in (300, 1000, 10000, 100000):
        for nm in (400, 550, 700):
            for ang in (0, 30, 60, 75, 85, 89):
                mu, st, s, k = cos(radians(ang)), sin(radians(ang)), length/nm, 2*pi*h/nm
                R = np.geomspace(2e-3/s, 2, 150)[:, None]
                x, y = -st+R*np.cos(th), R*np.sin(th); z2 = 1-x*x-y*y; ok = z2 > 1e-8
                dA = (R*R*np.gradient(np.log(R[:, 0]))[:, None]*2*pi/48*np.ones_like(x))[ok]
                x, y, b = x[ok], y[ok], np.sqrt(z2[ok]); q = (R*np.ones(48))[ok]
                wi = np.stack([x, y, b], -1).astype(np.float32); wi = np.ascontiguousarray(wi)
                v = np.array([st, 0, mu], np.float32); val = np.empty(len(b), np.float32); pdf = val.copy()
                g = (k*(mu+b))**2
                for f0 in (.04, .9):
                    fr = f0+(1-f0)*(1-np.clip(np.sqrt((mu+b)**2+q*q)/2, 0, 1))**5
                    ref = s*s*reference(g, s*q)*fr; d0 = (f0+(1-f0)*(1-mu)**5)*np.exp(-(2*k*mu)**2)
                    r = [h, length, nm, ang, f0, d0+(ref*dA).sum()]
                    for o in (0, 1):
                        d = lib.wave_eval(f0, h, length, nm, o, v, wi, len(b), val, pdf)
                        p = val/b                                   # per projected area
                        r += [d+(p*dA).sum(), (abs(p-ref)*dA).sum()+abs(d-d0)]
                        if o:
                            for n in range(0, len(b), 977):          # swap the directions
                                back = np.empty(1, np.float32); e = back.copy()
                                lib.wave_eval(f0, h, length, nm, 1, wi[n].copy(), v[None].copy(), 1, back, e)
                                c, c2 = val[n]/wi[n, 2], back[0]/v[2]
                                if max(c, c2) > 1e-6: worst_rec = max(worst_rec, abs(c-c2)/max(c, c2))
                    top = max(top, r[8]); rows.append(r)
                    if args.verbose: print(' '.join(f'{t:.4g}' for t in r))
a = np.array(rows)
for name, m in (('reference albedo <= 1', a[:, 5] <= 1), ('reference albedo > 1', a[:, 5] > 1)):
    for f0 in (.04, .9):
        t = a[m & (a[:, 4] == f0)]
        if not len(t): continue
        print(f'{name}, F0 {f0}: {len(t)} cases, mean L1 first order {t[:,7].mean():.4f} all orders {t[:,9].mean():.4f}; '
              f'max {t[:,7].max():.3f} / {t[:,9].max():.3f}; all orders worse by > 0.02 in {(t[:,9]>t[:,7]+.02).sum()}, better in {(t[:,9]<t[:,7]-.02).sum()}')
w = a[np.argsort(a[:, 7]-a[:, 9])[:6]]
print('worst regressions: h, L, nm, angle, F0, reference, first-order albedo, L1, all-order albedo, L1')
for t in w: print('  '+' '.join(f'{v:.4g}' for v in t))
print(f'all orders: max albedo {top:.6f}, binary32 reciprocity {worst_rec:.2e}')
assert top < 1.002 and worst_rec < 1e-3           # quadrature and binary32 allowance


def pdf_mass(h, length, nm, ang, nr=3000, nt=1000):
    """Mirror probability plus integrated pdf; fine cells, since the horizon cuts wide lobes."""
    mu, st, s = cos(radians(ang)), sin(radians(ang)), length/nm
    e = np.geomspace(2e-4/s, 2, nr+1); R = np.sqrt(e[1:]*e[:-1])[:, None]; t = (np.arange(nt)+.5)*2*pi/nt
    x, y = -st+R*np.cos(t), R*np.sin(t); z2 = 1-x*x-y*y; ok = z2 > 1e-10
    dA = (((e[1:]**2-e[:-1]**2)/2)[:, None]*2*pi/nt*np.ones(nt))[ok]
    wi = np.ascontiguousarray(np.stack([x[ok], y[ok], np.sqrt(z2[ok])], -1).astype(np.float32))
    val = np.empty(len(wi), np.float32); pdf = val.copy()
    lib.wave_eval(.9, h, length, nm, 1, np.array([st, 0, mu], np.float32), wi, len(wi), val, pdf)
    return .5+(pdf/wi[:, 2]*dA).sum()


for c in ((808, 300, 700, 0), (808, 10000, 400, 0), (138, 300, 700, 0), (138, 10000, 550, 60), (280, 1000, 550, 85)):
    m = pdf_mass(*c); print(f'pdf mass {c}: {m:.5f}'); assert m < 1.002
out = np.empty(3); n = 1000000
for h, length, ang, f0 in ((27, 1000, 0, .9), (138, 1000, 60, .9), (280, 10000, 75, .9), (808, 1000, 30, .9), (808, 300, 85, .04), (280, 100000, 45, .9)):
    v = np.array([sin(radians(ang)), 0, cos(radians(ang))], np.float32)
    lib.wave_sample(f0, h, length, 550, 1, v, n, out)
    e = a[(a[:, 0] == h) & (a[:, 1] == length) & (a[:, 2] == 550) & (a[:, 3] == ang) & (a[:, 4] == f0)]
    q = e[0, 8] if len(e) else float('nan')
    print(f'sampling h {h} L {length} angle {ang} F0 {f0}: mean {out[0]:.5f} se {out[1]:.5f} quadrature {q:.5f} max weight {out[2]:.3f}')
    if len(e): assert abs(out[0]-q) < 5*out[1]+2e-3

# Two scales: coarse height, length, fine height, length, nm, angle. Both widths need fine cells.
top = rec = err = mass = 0; rng = np.random.default_rng(1)
for h, length in ((138, 10000), (808, 30000), (27, 3000)):
    for hf, lf in ((27, 550), (44, 1400), (90, 400)):
        for nm in (450, 700):
            for ang in (0, 60, 85):
                lib.wave_fine(hf, lf)
                mu, st, s = cos(radians(ang)), sin(radians(ang)), length/nm
                e = np.geomspace(2e-3/s, 2, 1201); R = np.sqrt(e[1:]*e[:-1])[:, None]; t = (np.arange(360)+.5)*2*pi/360
                x, y = -st+R*np.cos(t), R*np.sin(t); z2 = 1-x*x-y*y; ok = z2 > 1e-10
                dA = (((e[1:]**2-e[:-1]**2)/2)[:, None]*2*pi/360*np.ones(360))[ok]
                wi = np.ascontiguousarray(np.stack([x[ok], y[ok], np.sqrt(z2[ok])], -1).astype(np.float32))
                v = np.array([st, 0, mu], np.float32); val = np.empty(len(wi), np.float32); pdf = val.copy()
                d = lib.wave_eval(1, h, length, nm, 1, v, wi, len(wi), val, pdf)
                albedo = d+(val/wi[:, 2]*dA).sum(); top = max(top, albedo); mass = max(mass, .5+(pdf/wi[:, 2]*dA).sum())
                for n in rng.integers(0, len(wi), 100):
                    back = np.empty(1, np.float32); q = back.copy()
                    lib.wave_eval(1, h, length, nm, 1, wi[n].copy(), v[None].copy(), 1, back, q)
                    c, c2 = val[n]/wi[n, 2], back[0]/v[2]
                    if max(c, c2) > 1e-6: rec = max(rec, abs(c-c2)/max(c, c2))
                out = np.empty(3); lib.wave_sample(1, h, length, nm, 1, v, 200000, out)
                err = max(err, abs(out[0]-albedo)/(5*out[1]+3e-3))
print(f'two scales: max albedo {top:.6f}, binary32 reciprocity {rec:.2e}, max pdf mass {mass:.5f}, sampled albedo within {err:.2f} of the tolerance')
assert top < 1.002 and rec < 1e-3 and mass < 1.003 and err < 1
# no fine field, and one without height: the kernel above, bit for bit; the scattered light grows with it
lib.wave_fine(0, 0); base = np.empty(len(wi), np.float32); lib.wave_eval(1, 138, 10000, 550, 1, v, wi, len(wi), base, pdf)
lib.wave_fine(0, 500); same = base.copy(); lib.wave_eval(1, 138, 10000, 550, 1, v, wi, len(wi), same, pdf)
assert (same == base).all()
