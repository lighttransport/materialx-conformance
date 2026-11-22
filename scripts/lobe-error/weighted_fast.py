"""Direction-weighted proved-style relative error of the transmission lobe, float version of weighted.py.
Same formulas as chain.py (floats instead of Fractions), for fine grids and small alpha."""
import math, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'chain.py')).read().split("def lobeT")[0]
src = src.replace("from fractions import Fraction as Fr", "Fr = lambda a, b=1: a / b")
exec(src)
exec(open(os.path.join(HERE, 'badset.py')).read().split("def integrate")[0])
EXACT = os.environ.get('EXACT', '0') == '1'
vnd = None
if EXACT:
    import importlib.util
    _spec = importlib.util.spec_from_file_location('wv', os.path.join(HERE, 'weighted_vndf.py')); vnd = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(vnd)
B, M_ = 1.5, 0.499
eh, eH2, E = hE(B, M_)
d0 = dotErr(0.0)
def rho_dir(eta, a2, nv, nl, oh, ih):
    env = d0 / nv; enl = d0 / nl
    eoh = dotErr(eh) / oh; eih = dotErr(eh) / abs(ih)
    eG = epsG(max(env, enl))
    eT = vnd.fres_exact(eta, eoh, oh)[1] if EXACT else fres(eta, oh, 1 - eta * eta, 0.7, 1 - eta * eta, eoh)[0]
    eD = epsD(E, a2)
    eMask = (1 + eG) * (1 + u) - 1; eF2 = (1 + eMask) * (1 + eT) * (1 + u) - 1
    eD1 = (1 + eD) * (1 + u) - 1; eD2 = (1 + eD1) * (1 + eoh) * (1 + u) - 1
    eDens = ((1 + eD2) * (1 + u) + env - 1) / (1 - env); eF3 = (1 + eF2) * (1 + eDens) * (1 + u) - 1
    eDen = (1 + u) * (1 + eH2) * (1 + u) - 1; eJac = ((1 + eih) * (1 + u) + eDen - 1) / (1 - eDen)
    eF4 = (1 + eF3) * (1 + eJac) * (1 + u) - 1
    return ((1 + eF4) * (1 + u) + enl - 1) / (1 - enl)
def weighted(eta, a, mu, N=400, M=120):
    a2 = a * a
    wo = (math.sqrt(1 - mu * mu), 0.0, mu)
    tot = 0.0; err = 0.0; bad = 0.0
    for i in range(N):
        ml = (i + .5) / N; sl = math.sqrt(1 - ml * ml)
        for j in range(M):
            ph = 2 * math.pi * (j + .5) / M
            wi = (sl * math.cos(ph), sl * math.sin(ph), -ml)
            hx = wo[0] + wi[0] / eta; hy = wi[1] / eta; hz = wo[2] + wi[2] / eta
            h2 = hx * hx + hy * hy + hz * hz; hl = math.sqrt(h2); hx, hy, hz = hx / hl, hy / hl, hz / hl
            if hz < 0: hx, hy, hz = -hx, -hy, -hz
            nv = wo[2]; nl = ml; nh = hz
            oh = wo[0] * hx + wo[2] * hz; ih = wi[0] * hx + wi[1] * hy + wi[2] * hz
            if not (nh > 0 and oh > 0 and ih < 0): continue
            F = fd(oh, eta)
            if F >= 1: continue
            root = math.sqrt(a2 + (1 - a2) * nv * nv); g1 = 2 * nv / (nv + root)
            dens = Dg(nh, a) * g1 * oh / nv; jac = -ih / (eta * eta * h2)
            f = Gg(nv, nl, a) / g1 * (1 - F) * dens * jac / nl
            w = f * nl * (1.0 / N) * (2 * math.pi / M)
            r = rho_dir(eta, a2, nv, nl, oh, ih)
            tot += w
            if r <= 1: err += r * w
            else: bad += w
    return tot, err / tot, bad / tot
if __name__ == "__main__":
    alphas = [float(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [0.09, 0.2, 0.3, 0.5, 0.707]
    mus = [float(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [0.25, 0.5, 0.9]
    for a in alphas:
        for mu in mus:
            T, rb, bad = weighted(2 / 3, a, mu)
            print("alpha=%.3f mu=%.3f  T=%.4f  rho_bar_T=%.3e  mass with rho>1: %.2e" % (a, mu, T, rb, bad), flush=True)
