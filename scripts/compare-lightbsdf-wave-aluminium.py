"""EXT-006 against measured aluminium at many wavelengths and angles.

Data: Clausen, Chen, Fuhrmann and Marroquim, "Investigation and Simulation of Diffraction on
Rough Surfaces", Computer Graphics Forum 42(1), 2023. The multi-modal dataset (8 GB) is linked
from https://cg.web.th-koeln.de/mmd/, "freely usable for research purposes"; it is not copied here.
Pass a directory that holds, at any depth or with the folders in the names, its
Aluminium_*_brdf.json and Microgeometries Aluminium_*.txt files.

Six sandblasted workshop samples and a polished one: height maps of about 1.1 mm at 0.625 um, and the BRDF in the
plane of incidence, 380-800 nm, on a 10 degree grid of both angles.

1. Heights alone: height and correlation length from a KC3 fit to the structure function of the
   map, then the BRDF from LightRT's compiled all-order kernel.
2. One condition: height, length and reflectance fitted at 550 nm and normal incidence only. The
   other wavelengths and incidences are predictions.
   For normal incidence the full transform of the measured height differences is printed too.
   The second run adds a finer height field: its height and length and the reflectance are fitted
   to the same view, now also with the log error of the light at least 40 degrees from the mirror.
   The maps do not resolve that scale, so it is a fit and not a prediction.
3. The same for GGX, whose shape does not depend on the wavelength.

The metal's own colour is taken from the measured light in the mirror direction at 30 degrees, for all
models alike. The errors are L1 over view directions at least 5 degrees from the mirror
direction and up to 70 degrees, weighted like the energy of a round lobe. The last columns are
medians over views at least 40 degrees from the mirror direction: the level at 550 nm over the
measured one, and blue over red, f(450 nm) / f(700 nm), after dividing out the metal's colour.

Needs numpy and scipy, and the sibling LightRT checkout.
"""
import argparse, ctypes, json, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares, minimize
from scipy.special import j0, k1

root = Path(__file__).resolve().parents[1]
NAMES = ('mirror', '1bar_200mm', '1bar_100mm', '2bar_100mm', '3bar_100mm', '4bar_100mm', '65bar_100mm')
BANDS, ANGLES, DX = (450., 550., 650., 700., 750.), (0, 10, 20, 30, 40, 50, 60), .625


def brdf(path):
    """{incidence: (signed view angles, values[view, band])}; views on the mirror side are positive."""
    x = json.loads(path.read_text()); wl = np.array(x[0]['wavelengths']); rows = {}
    pick = [np.abs(wl-b) < 10 for b in BANDS]; tint = []
    for r in x[1:]:
        i = r['thetaIn'] if r['phiIn'] == 0 else -r['thetaIn']; o = r['thetaOut'] if r['phiOut'] == 0 else -r['thetaOut']
        s = np.array(r['spectrum']); v = [s[p].mean() for p in pick]
        if i < 0 or (i == 0 and o < 0): i, o = -i, -o            # isotropic: both halves of the plane
        if i == 30 and o == -30: tint.append(v)
        if abs(-o-i) >= 5 and abs(o) <= 70: rows.setdefault((i, -o), []).append(v)
    out = {}
    for i in ANGLES:
        o = sorted(b for a, b in rows if a == i)
        out[i] = np.array(o, float), np.array([np.mean(rows[i, b], 0) for b in o])
    tint = np.mean(tint, 0)
    return out, tint/tint[1]


def heights(path):
    lines = [l.split() for l in path.read_text().split('\n')[2:]]
    w = min(len(l) for l in lines if len(l) > 100)
    z = np.array([l[1:w] for l in lines if len(l) >= w], float)
    y, x = np.meshgrid(np.linspace(-1, 1, z.shape[0]), np.linspace(-1, 1, z.shape[1]), indexing='ij')
    a = np.stack([x**i*y**j for i in range(3) for j in range(3-i)], -1).reshape(-1, 6)
    z = z-(a@np.linalg.lstsq(a[::7], z.ravel()[::7], rcond=None)[0]).reshape(z.shape)
    lags = np.unique(np.round(np.geomspace(1, 200, 30)).astype(int))
    return z.std(), lags*DX, np.array([(np.mean((z[:, k:]-z[:, :-k])**2)+np.mean((z[k:]-z[:-k])**2))/2 for k in lags])


def transform(t, H, view, nm, smooth):
    """BRDF of a unit reflector at normal incidence from the measured height differences (Gaussian heights).
    Below one pixel the map says nothing: continue its power law, or a smooth surface's square law."""
    x = np.arange(0, t[-1], .02)+1e-6
    h = np.exp(np.interp(np.log(x), np.log(t), np.log(H)))
    h[x < t[0]] = H[0]*(x[x < t[0]]/t[0])**(2 if smooth else np.log(H[1]/H[0])/np.log(t[1]/t[0]))
    k = 2*np.pi/(nm*1e-3); out = []
    for o in np.radians(view):
        e = np.exp(-.5*(k*(1+np.cos(o)))**2*h)
        e = (e-e[-1])*np.cos(np.pi/2*x/x[-1])**2      # the rest is the mirror; no edge ringing
        out.append((x*e*j0(k*abs(np.sin(o))*x)).sum()*.02*k*k/(2*np.pi))
    return np.maximum(out, 0)


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('data', type=Path); a = ap.parse_args()
    find = lambda s: next(p for p in a.data.rglob('*') if p.name.endswith(s) and 'raw' not in p.name)
    with tempfile.TemporaryDirectory() as tmp:
        so = Path(tmp)/'b.so'
        subprocess.run(['cc', '-O2', '-w', '-shared', '-fPIC', '-I', root.parent/'lightrt/examples/mtlxrender',
                        root/'tests/lightbsdf_wave_brushed.c', '-lm', '-o', so], check=True)
        lib = ctypes.CDLL(str(so)); F = ctypes.c_float; P = np.ctypeslib.ndpointer(np.float32)
        lib.brushed_eval.argtypes = [F]*5+[P, P, ctypes.c_int, P]; lib.ggx_eval.argtypes = [F]*2+[P, P, ctypes.c_int, P]
        lib.two_scale_eval.argtypes = [F]*6+[P, P, ctypes.c_int, P]
        lib.brushed_eval.restype = lib.ggx_eval.restype = lib.two_scale_eval.restype = None

        def run(call, inc, view):
            i, o = np.radians(inc), np.radians(view)
            v = np.array([-np.sin(i), 0, np.cos(i)], np.float32)
            w = np.ascontiguousarray(np.stack([np.sin(o), 0*o, np.cos(o)], 1).astype(np.float32)); r = np.empty(len(o), np.float32)
            call(v, w, len(o), r)
            return r/np.cos(o)

        def wave(p, inc, view, nm):              # reflectance, height nm, length um
            return run(lambda *x: lib.brushed_eval(p[0], p[1], p[2]*1e3, 0, nm, *x), inc, view)

        def two(p, inc, view, nm):               # and the fine height nm, length um
            return run(lambda *x: lib.two_scale_eval(p[0], p[1], p[2]*1e3, p[3], p[4]*1e3, nm, *x), inc, view)

        def ggx(p, inc, view, nm):
            return run(lambda *x: lib.ggx_eval(p[0], p[1], *x), inc, view)

        def study(name):
            m, tint = brdf(find(f'Aluminium_{name}_brdf.json')); rms, t, H = heights(find(f'Aluminium_{name}.txt'))
            weight = lambda i, o: np.abs(np.sin(np.radians(o))-np.sin(np.radians(i)))*np.cos(np.radians(o))**2
            err = lambda f, i, b: (np.abs(f-m[i][1][:, b])*weight(i, m[i][0])).sum()/(m[i][1][:, b]*weight(i, m[i][0])).sum()

            def fit(model, starts, clip):
                f = lambda p: err(model(clip(np.exp(p)), 0, m[0][0], 550.), 0, 1)
                return clip(np.exp(min((minimize(f, np.log(s), method='Nelder-Mead', options=dict(maxiter=400)) for s in starts),
                                       key=lambda r: r.fun).x))
            kc = lambda x: 2*x[0]**2*(1-(q := t/x[1])*k1(q))
            h = np.exp(least_squares(lambda x: np.log(kc(np.exp(x))/H), np.log([rms, 5.]), loss='soft_l1', f_scale=.1).x)
            misfit = np.sqrt(np.mean((kc(h)/H-1)**2))
            models = {'heights': (wave, np.array([.9, h[0]*1e3, 2*np.pi*h[1]])),
                      'fitted': (wave, fit(wave, [(.9, s, l) for s in (100, 500, 1500) for l in (20, 80, 250)],
                                           lambda p: np.array([min(p[0], 1), min(p[1], 1e5), min(p[2], 999)]))),
                      'ggx': (ggx, fit(ggx, [(.9, r) for r in (.1, .3, .5)], lambda p: np.minimum(p, 1)))}
            coarse, far, got = models['fitted'][1], np.abs(m[0][0]) >= 40, m[0][1][:, 1]
            full_p = lambda q: np.r_[min(q[0], 1), coarse[1:], min(q[1], 300), np.clip(q[2], .05, 5)]

            def loss(q):
                y = two(full_p(np.exp(q)), 0, m[0][0], 550.)
                return err(y, 0, 1)+.1*np.abs(np.log(np.maximum(y, 1e-9)/got))[far].mean()
            q = min((minimize(loss, np.log([coarse[0], a, b]), method='Nelder-Mead', options=dict(maxiter=500))
                     for a in (15, 40) for b in (.2, .6, 1.5)), key=lambda r: r.fun).x
            models['two'] = two, full_p(np.exp(q))
            rows = {}
            for k, (model, p) in models.items():
                pred = {i: np.stack([model(np.r_[min(p[0]*c, 1), p[1:]], i, m[i][0], nm) for c, nm in zip(tint, BANDS)], 1) for i in ANGLES}
                e = np.array([[err(pred[i][:, b], i, b) for b in range(len(BANDS))] for i in ANGLES])
                far = {i: np.abs(m[i][0]-i) >= 40 for i in ANGLES}
                med = lambda f: np.exp(np.median(np.concatenate([np.log(np.maximum(f(i), 1e-9))[far[i]] for i in ANGLES])))
                blue = lambda x: x[:, 0]/np.maximum(x[:, 3], 1e-12)*tint[3]/tint[0]
                rows[k] = (p, e[0, 1], np.delete(e[0], 1).mean(), e[1:].mean(), e[ANGLES.index(60)].mean(),
                           med(lambda i: pred[i][:, 1]/m[i][1][:, 1]), med(lambda i: blue(pred[i])), med(lambda i: blue(m[i][1])))
            full = [err(.9*transform(t, H, m[0][0], 550., s), 0, 1) for s in (False, True)]
            return name, rms, misfit, rows, full

        with ThreadPoolExecutor(7) as pool:
            res = list(pool.map(study, NAMES))
    print('sample        model     parameters                      fit   other nm  other angles   60 deg | tail level  blue/red  measured')
    for name, rms, misfit, rows, full in res:
        for k, (p, *e) in rows.items():
            par = f'R {p[0]:.2f} roughness {p[1]:.2f}' if k == 'ggx' else f'R {p[0]:.2f} {p[1]:5.0f} nm {p[2]:4.0f} um'
            if k == 'two': par = f'R {p[0]:.2f} + {p[3]:.0f} nm {p[4]:.2f} um'
            print(f'{name:12}  {k:8}  {par:28} {e[0]:6.3f} {e[1]:9.3f} {e[2]:12.3f} {e[3]:9.3f}  | {e[4]:9.3f} {e[5]:9.2f} {e[6]:9.2f}'
                  + (f'   KC3 to heights {misfit:.0%}' if k == 'heights' else ''))
        print(f'{name:12}  full transform of the heights, 550 nm, normal incidence: {full[0]:.3f}, or {full[1]:.3f} if smooth below a pixel')
    rough = [r[3] for r in res if r[0] in ('2bar_100mm', '3bar_100mm', '4bar_100mm', '65bar_100mm')]
    assert all(r['heights'][3] < .35 and r['fitted'][1] < r['ggx'][1] for r in rough)
    assert all(abs(np.log(r['two'][5])) < abs(np.log(r['fitted'][5])) for r in rough)


if __name__ == '__main__':
    main()
