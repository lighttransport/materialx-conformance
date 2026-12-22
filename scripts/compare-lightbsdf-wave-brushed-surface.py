"""EXT-006 with two correlation lengths against four measured brushed metals.

Data: the brushed samples of Dong, Walter, Marschner and Greenberg, "Predicting Appearance from
Measured Microgeometry of Metal Surfaces", ACM TOG 35(1), 2015 (see
compare-lightbsdf-wave-measured-surface.py for the archive and its terms). Pass a directory that
holds the *Gonio*.txt files of Al#4, Cu#4, S#3 and S#4.

This is a fit, not a prediction: the RMS height and the two lengths are chosen so that the
distribution of normals of LightRT's compiled all-order kernel at 550 nm and normal incidence is
closest to the one the authors derived from their gonioreflectometer. Scratches are not a Gaussian
surface, so the height maps do not give these numbers. It answers whether a stretched lobe has the
right shape at all; the same fit with one length shows what an isotropic model can do.

Needs numpy and scipy, and the sibling LightRT checkout.
"""
import argparse, ctypes, importlib, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).parent))
root = Path(__file__).resolve().parents[1]
matrix = importlib.import_module('compare-lightbsdf-wave-measured-surface').matrix
EDGE = np.concatenate([[0], np.geomspace(.002, .6, 22)]); MID = (EDGE[1:]+EDGE[:-1])/2; N = len(MID)
X, Y = np.meshgrid(MID, MID); AREA = np.outer(np.diff(EDGE), np.diff(EDGE))


def measured(path):
    """Mean of the four quadrants on a grid that is fine near the mirror direction."""
    g = matrix(path); n = len(g); c = (np.arange(n)+.5)/n*2-1
    i = np.searchsorted(EDGE, np.abs(c), 'right')-1
    h, v = np.meshgrid(i, i); ok = (h < N) & (v < N)
    at = (v*N+h)[ok]; count = np.bincount(at, minlength=N*N)
    keep = (count > 0).reshape(N, N) & (np.hypot(X, Y) < .6)
    return (np.bincount(at, g[ok], N*N)/np.maximum(count, 1)).reshape(N, N), keep


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('data', type=Path); a = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        so = Path(tmp)/'b.so'
        subprocess.run(['cc', '-O2', '-w', '-shared', '-fPIC', '-I', root.parent/'lightrt/examples/mtlxrender',
                        root/'tests/lightbsdf_wave_brushed.c', '-lm', '-o', so], check=True)
        lib = ctypes.CDLL(str(so)); F = ctypes.c_float; P = np.ctypeslib.ndpointer(np.float32)
        lib.brushed_eval.argtypes = [F]*5+[P, P, ctypes.c_int, P]; lib.brushed_eval.restype = None
        mz = np.sqrt(np.maximum(1-X**2-Y**2, 0))
        wi = np.stack([2*mz*X, 2*mz*Y, 2*mz*mz-1], -1).reshape(-1, 3).astype(np.float32)
        up = np.array([0, 0, 1], np.float32)

        def kernel(s, lx, ly):
            v = np.empty(len(wi), np.float32)
            lib.brushed_eval(1., s, lx, ly, 550., up, np.ascontiguousarray(wi), len(wi), v)
            return np.where(wi[:, 2] > 0, v, 0).reshape(N, N)*4

        def fit(name):
            d, keep = measured(next(a.data.rglob(f'*{name}*Gonio*')))
            unit = lambda x: x/max((x*AREA)[keep].sum(), 1e-30)
            d = unit(d); L = lambda x: (np.abs(unit(x)-d)*AREA)[keep].sum()
            run = lambda f, starts: min((minimize(f, np.log(s), method='Nelder-Mead', options=dict(maxiter=300))
                                         for s in starts), key=lambda r: r.fun)
            two = run(lambda p: L(kernel(*np.exp(np.minimum(p, 13.8)))), ((200, 2e5, 6e3), (200, 6e3, 2e5), (120, 4e5, 3e3), (300, 1e5, 1e4)))
            one = run(lambda p: L(kernel(np.exp(p[0]), np.exp(min(p[1], 13.8)), 0)), ((200, 2e5), (200, 6e3)))
            return name, np.exp(two.x), two.fun, one.fun

        with ThreadPoolExecutor(4) as pool:
            rows = list(pool.map(fit, ('Al#4', 'Cu#4', 'S#3', 'S#4')))
    print('sample  height nm  lengths um        L1 brushed   L1 isotropic')
    for name, (s, lx, ly), e, e1 in rows:
        print(f'{name:6} {s:8.0f}  {max(lx, ly)/1e3:7.0f} x {min(lx, ly)/1e3:<6.1f} {e:9.3f} {e1:13.3f}')
        assert e < .35 and e < .6*e1, name


if __name__ == '__main__':
    main()
