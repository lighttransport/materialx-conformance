"""EXT-006 against a measured metal surface: heights in, scattering out, nothing fitted to light.

Data: Dong, Walter, Marschner and Greenberg, "Predicting Appearance from Measured
Microgeometry of Metal Surfaces", ACM TOG 35(1), 2015. The authors' archive (1.8 GB) is at
https://www.cs.cornell.edu/projects/metalappearance/ and states no licence, so it is not
copied here. Pass the unpacked QPanel_10x10 directory, or any directory with some of its
Patches/*.txt, QPanelGonioNDF550.txt and QPanel_10X10_KirchhoffNDF.txt. The archive's other four samples are brushed;
EXT-006 is isotropic and cannot represent them.

1. The structure function H(t) = <(z(x) - z(x+t))^2> of the height maps, in x and y.
2. The model's height and correlation length from a fit of the KC3 form to H.
3. The scattering at 550 nm: transform of H itself, transform of the fit, and LightRT's
   compiled first-order and all-order kernels.
4. The normal distribution the authors derived from their gonioreflectometer, against the
   same quantity of each prediction, D = 4 cos_i cos_o f, each scaled to unit mass over the
   measured angles. The authors' own Kirchhoff distribution, computed from the same height
   maps without assuming Gaussian heights, separates the model's error from the
   difference between the height maps and the optical measurement.

Needs numpy and scipy, and the sibling LightRT and lightusd-assets checkouts.
"""
import argparse, ctypes, subprocess, sys, tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from scipy.special import j0, k1

root = Path(__file__).resolve().parents[1]
DX, NM = .11, 550.                       # micrometres per pixel, wavelength


def matrix(path):
    head, body = path.read_text().split('\n', 1)
    w, h = map(int, head.split()[1:3])
    return np.array(body.split(), float).reshape(h, w)


def structure(path):
    """Sums of squared height differences and pair counts at each lag, along x and y."""
    z = matrix(path)
    ok = np.isfinite(z)
    y, x = np.mgrid[:z.shape[0], :z.shape[1]]
    basis = np.stack([x[ok], y[ok], np.ones(ok.sum())], 1)
    c = np.linalg.lstsq(basis, z[ok], rcond=None)[0]
    z = z-c[0]*x-c[1]*y-c[2]
    out = []
    for a, m in ((z, ok), (z.T, ok.T)):
        a = np.where(m, a, 0.)
        for lag in LAGS:
            both = m[:, lag:] & m[:, :-lag]
            d = (a[:, lag:]-a[:, :-lag])[both]
            out += [(d*d).sum(), d.size]
    return np.array(out).reshape(2, len(LAGS), 2), z[ok].std()


LAGS = np.unique(np.round(np.geomspace(1, 300, 40)).astype(int))


def kc(t, sigma, ell):
    x = np.maximum(t, 1e-9)/ell
    return 2*sigma**2*(1-x*k1(x))


def transform(h, cz, q):
    """Scattering per projected solid angle at offsets q for a structure function h."""
    k = 2*np.pi/(NM*1e-3)
    t = np.linspace(0, 40, 160001)+1e-9
    e = np.exp(-.5*(k*cz)**2*h(t))
    e -= e[-1]                           # what is left at 40 um belongs to the mirror
    w = t*e*(t[1]-t[0])
    return np.array([(w*j0(k*s*t)).sum() for s in q])*k*k/(2*np.pi)


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('data', type=Path); a = ap.parse_args()
    files = [p for p in sorted(a.data.rglob('*QPanel_*.txt')) if 'NDF' not in p.name and p.stat().st_size]
    with ProcessPoolExecutor(8) as pool:
        parts = list(pool.map(structure, files))
    s = np.sum([p[0] for p in parts], 0); H = s[..., 0]/s[..., 1]; t = LAGS*DX
    each = np.array([p[0][..., 0]/p[0][..., 1] for p in parts]).mean(1)
    se = each.std(0)/np.sqrt(len(parts))/each.mean(0)
    print(f'{len(parts)} height maps; rms height {np.sqrt(np.mean([p[1]**2 for p in parts]))*1e3:.0f} nm; '
          f'H along x over y {np.exp(np.log(H[0]/H[1]).mean()):.2f}; standard error of H {se.max():.0%}')
    H = H.mean(0)
    fit = least_squares(lambda v: np.log(kc(t, *np.exp(v))/H), np.log([.4, 5.]))
    sigma, ell = np.exp(fit.x)
    print(f'KC3 fit: sigma {sigma*1e3:.0f} nm, correlation length L = 2 pi l = {2*np.pi*ell:.1f} um, '
          f'rms error of H {np.sqrt(np.mean(np.expm1(fit.fun)**2)):.1%}, worst {np.abs(np.expm1(fit.fun)).max():.1%}')
    print('   lag um  '+' '.join(f'{x:7.2f}' for x in t[::5])+'\n   H um^2  '+' '.join(f'{x:7.4f}' for x in H[::5]) +
          '\n   fit     '+' '.join(f'{x:7.4f}' for x in kc(t, sigma, ell)[::5]))
    lt, lh = np.log(t), np.log(H)
    def measured(x):
        l = np.log(np.maximum(x, 1e-9))
        low = lh[0]+(lh[1]-lh[0])/(lt[1]-lt[0])*(l-lt[0])
        return np.exp(np.where(l < lt[0], low, np.interp(l, lt, lh)))

    edge = np.concatenate([[0], np.arange(.006, .262, .006)]); mid = (edge[1:]+edge[:-1])/2
    def rings(path):                          # mean over all azimuths
        g = matrix(path); c = (np.arange(len(g))+.5)/len(g)*2-1; R = np.hypot(*np.meshgrid(c, c))
        return np.array([g[(R >= lo) & (R < hi)].mean() for lo, hi in zip(edge, edge[1:])])
    gonio, kirchhoff = (rings(next(a.data.rglob(f'*QPanel*{k}*.txt'))) for k in ('Gonio', 'Kirchhoff'))

    with tempfile.TemporaryDirectory() as tmp:
        so = Path(tmp)/'w.so'
        subprocess.run(['cc', '-O2', '-w', '-fopenmp', '-shared', '-fPIC', '-I', root.parent/'lightrt/examples/mtlxrender',
                        root/'tests/lightbsdf_wave_orders.c', '-lm', '-o', so], check=True)
        lib = ctypes.CDLL(str(so)); F = ctypes.c_float; P = np.ctypeslib.ndpointer(np.float32)
        lib.wave_eval.argtypes = [F]*5+[P, P, ctypes.c_int, P, P]; lib.wave_eval.restype = F

        def kernel(orders, wo, wi):
            v = np.empty(len(wi), np.float32); pdf = v.copy()
            lib.wave_eval(1., sigma*1e3, 2*np.pi*ell*1e3, NM, orders, np.array(wo, np.float32),
                          np.ascontiguousarray(wi, np.float32), len(wi), v, pdf)
            return v/wi[:, 2]

        area = 2*np.pi*mid*np.diff(edge)      # projected solid angle of each ring of normals
        unit = lambda d: d/(d*area).sum()
        target, heights = unit(gonio), unit(kirchhoff); res = {}
        for deg in (0, 45):                   # incidence; the bisector is tilted across the plane
            ci, si = np.cos(np.radians(deg)), np.sin(np.radians(deg))
            m = np.stack([0*mid, mid, np.sqrt(1-mid**2)], 1); i = np.array([si, 0, ci])
            o = 2*(m@i)[:, None]*m-i; q = np.hypot(o[:, 0]+si, o[:, 1]); cz = ci+o[:, 2]
            J = 4*ci*o[:, 2]
            rows = {'transform of the measured heights': np.array([transform(measured, z, [s])[0] for z, s in zip(cz, q)]),
                    'transform of the KC3 fit': np.array([transform(lambda x: kc(x, sigma, ell), z, [s])[0] for z, s in zip(cz, q)]),
                    'LightRT all orders': kernel(1, i, o), 'LightRT first order': kernel(0, i, o)}
            print(f'incidence {deg}: D at sin = '+' '.join(f'{x:.3f}' for x in mid[::7])+'\n  '+f'{"measured":36}'+' '.join(f'{x:7.2f}' for x in target[::7]))
            print(f'  {"":36}'+' '*56+'   L1 to measured, to Kirchhoff; width over measured')
            for name, f in [("authors' Kirchhoff, same heights", kirchhoff/J)]+list(rows.items()):
                d = unit(f*J); e, e2 = ((abs(d-x)*area).sum() for x in (target, heights)); res[deg, name] = e, e2
                rms = lambda d: np.sqrt((d*area*mid**2).sum())
                print(f'  {name:36}'+' '.join(f'{x:7.2f}' for x in d[::7])+f'   {e:.3f}  {e2:.3f}   {rms(d)/rms(target):.2f}')
    for deg in (0, 45):
        assert res[deg, 'transform of the measured heights'][1] < .2
        assert res[deg, 'LightRT all orders'][1] < .4 < 1.5 < res[deg, 'LightRT first order'][1]


if __name__ == '__main__':
    main()
