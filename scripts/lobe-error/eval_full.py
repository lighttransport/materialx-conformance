"""Evaluation path (lobe evaluated at wi, with the D term), both lobes, both IOR directions, exact per-direction
Fresnel magnitudes.  Output per (alpha, mu): rho_sum = (rho_R R + rho_T T)/(R + T) plus the lobe-weighted mass of the
directions whose pointwise bound is unusable (rho > 1)."""
import os, sys, math, importlib.util
os.environ['EXACT'] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py")); mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod); return mod
v = load("weighted_vndf"); u = v.u
exec(open(os.path.join(HERE, 'badset.py')).read().split("def integrate")[0])
d0 = v.d0
PERM = os.environ.get('PERM', '0') == '1'
ABS = os.environ.get('ABS', '0') == '1'
PERD = os.environ.get('PERD', '0') == '1'   # relative error of d from the actual d(x) instead of d >= a^2 (or d >= 1)
def errDR(en, a2):
    A1 = en * (2 + en); Bv = u * (1 + en) ** 2 + u * (1 + (1 + en) ** 2 * (1 + u)) + A1
    return (Bv + (2 * u + u * u) * (1 + Bv)) / a2 + A1
def run(eta, a, mu, N=240, M=80):
    a2 = a * a
    Bt, mt = 1 / eta, abs(1 - 1 / eta) - 0.002          # transmission half vector wo + wi/eta
    eh_t, eH2_t, E_t = v.hE(Bt, mt)
    wo = (math.sqrt(1 - mu * mu), 0.0, mu); nv = mu
    Rm = Tm = eRs = eTs = badR = badT = 0.0
    for i in range(N):
        ml = (i + .5) / N; sl = math.sqrt(1 - ml * ml)
        for j in range(M):
            ph = 2 * math.pi * (j + .5) / M; cp, sp = math.cos(ph), math.sin(ph)
            # ---- reflection: wi above the surface
            wi = (sl * cp, sl * sp, ml)
            hx, hy, hz = wo[0] + wi[0], wo[1] + wi[1], wo[2] + wi[2]
            hl = math.sqrt(hx * hx + hy * hy + hz * hz); hx, hy, hz = hx / hl, hy / hl, hz / hl
            vh = wo[0] * hx + wo[2] * hz
            if vh > 0:
                Fr_ = fd(vh, eta); f = Fr_ * Dg(hz, a) * Gg(nv, ml, a) / (4 * nv * ml); w = f * ml * (1.0 / N) * (2 * math.pi / M)
                m_ = min(max(2 * vh, 0.05), 1.0); eh, eH2, Er = v.hE(1.0, m_); en = v.dotErr(eh)
                ec = en / vh; Delta = 1 - eta * eta * (1 - vh * vh)
                if Delta > 0 and Fr_ < 1:
                    eF = v.fres_exact(eta, ec, vh)[0]
                else:
                    eF = 0.0 if Delta <= 0 else 1e9
                ev = d0 / nv; el = d0 / ml; e1 = max(ev, el); q = 2 * e1 + e1 * e1
                eG = ((1 + e1) ** 2 - 1 + (1 + e1) * (1 + q) - 1 - 0) ; eG = ((1 + ((1 + e1) ** 2 - 1)) + ((1 + e1) * (1 + q) - 1) - 1) / (1 - ((1 + e1) * (1 + q) - 1))
                ed = errDR(en, a2)
                if PERD: ed = ed / ((1 - hz * hz) / a2 + hz * hz)
                b = (1 + ed) ** 2 - 1
                eDi = b / (1 - b) if b < 1 else 1e9
                eVL = (1 + ev) * (1 + el) - 1
                r = ((1 + ((1 + ((1 + eF) * (1 + eDi) - 1)) * (1 + eG) - 1)) + eVL - 1) / (1 - eVL)
                Rm += w
                if 0 <= r <= 1: eRs += r * w
                else: badR += w
            # ---- transmission: wi below the surface
            wi = (sl * cp, sl * sp, -ml)
            hx = wo[0] + wi[0] / eta; hy = wi[1] / eta; hz = wo[2] + wi[2] / eta
            h2 = hx * hx + hy * hy + hz * hz; hl = math.sqrt(h2)
            if PERM: eh_t, eH2_t, E_t = v.hE(Bt, min(hl, 4.0))   # per-direction |hraw| (E is decreasing in m)
            hx, hy, hz = hx / hl, hy / hl, hz / hl
            if hz < 0: hx, hy, hz = -hx, -hy, -hz
            nh = hz; oh = wo[0] * hx + wo[2] * hz; ih = wi[0] * hx + wi[1] * hy + wi[2] * hz
            if nh > 0 and oh > 0 and ih < 0:
                F = fd(oh, eta)
                if F < 1:
                    root = math.sqrt(a2 + (1 - a2) * nv * nv); g1 = 2 * nv / (nv + root)
                    dens = Dg(nh, a) * g1 * oh / nv; jac = -ih / (eta * eta * h2)
                    f = Gg(nv, ml, a) / g1 * (1 - F) * dens * jac / ml; w = f * ml * (1.0 / N) * (2 * math.pi / M)
                    env = d0 / nv; enl = d0 / ml; eoh = v.dotErr(eh_t) / oh; eih = v.dotErr(eh_t) / abs(ih)
                    Tm += w
                    try:
                        eG = v.epsG(max(env, enl)); eT = v.fres_exact(eta, eoh, oh)[1]; eD = v.epsD(E_t, ((1 - nh * nh) + a2 * nh * nh) if PERD else a2)
                        eMask = (1 + eG) * (1 + u) - 1; eF2 = (1 + eMask) * (1 + eT) * (1 + u) - 1
                        eD1 = (1 + eD) * (1 + u) - 1; eD2 = (1 + eD1) * (1 + eoh) * (1 + u) - 1
                        eDens = ((1 + eD2) * (1 + u) + env - 1) / (1 - env); eF3 = (1 + eF2) * (1 + eDens) * (1 + u) - 1
                        eDen = (1 + u) * (1 + eH2_t) * (1 + u) - 1; eJac = ((1 + eih) * (1 + u) + eDen - 1) / (1 - eDen)
                        eF4 = (1 + eF3) * (1 + eJac) * (1 + u) - 1; r = ((1 + eF4) * (1 + u) + enl - 1) / (1 - enl)
                    except (ZeroDivisionError, ValueError): r = 1e9
                    if 0 <= r <= 1: eTs += r * w
                    else: badT += w
    return Rm, Tm, eRs / max(Rm, 1e-12), eTs / max(Tm, 1e-12), (badR + badT) / max(Rm + Tm, 1e-12)
if __name__ == "__main__":
    alphas = (0.09, 0.15, 0.3, 0.5, 0.707, 1.0); mus = (1 / 16, 1 / 4, 1 / 2, 0.9)
    ein = float(os.environ.get("ETA_IN", 2 / 3)); eout = float(os.environ.get("ETA_OUT", 1.5))
    for eta, label in ((ein, "entering eta=%.4f" % ein), (eout, "exiting eta=%.4f" % eout)):
        print("evaluation path, %s: rho_sum + bad mass (* above 1.5e-3)" % label)
        print("alpha  " + "  ".join("mu=%.4f" % mu for mu in mus))
        for a in alphas:
            cells = []
            for mu in mus:
                R, T, rR, rT, bad = run(eta, a, mu)
                val = (rR * R + rT * T + bad * (R + T)) if ABS else (rR * R + rT * T) / (R + T) + bad
                cells.append("%.2e%s" % (val, "*" if val > 1.5e-3 else " "))
            print("%.3f  " % a + "  ".join(cells), flush=True)
