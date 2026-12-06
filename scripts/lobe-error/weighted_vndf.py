"""Sampling-estimator accounting.  The BSDF-sampling path draws the microfacet normal h from the
visible-normal measure mu and weighs a sample by F-hat * (G2/G1) (reflection) or (1 - F-hat) * (G2/G1)
(transmission).  D is never evaluated, so the 1/a^2 term of the lobe evaluation is absent.  The relative error of
the sample weight is a function of (oh, nv, nl) only; this averages it over mu (the measure of
`AlbedoTableCert.interface_albedo_le_one`)."""
import math, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'chain.py')).read().split("def lobeT")[0]
src = src.replace("from fractions import Fraction as Fr", "Fr = lambda a, b=1: a / b")
exec(src)
exec(open(os.path.join(HERE, 'badset.py')).read().split("def integrate")[0])
PERDIR = os.environ.get('PERDIR', '0') == '1'   # use the exact per-direction F as Fm (and S = sqrt(2/F))
B, M_ = 1.0, 0.499          # half vector of the sampled normal: B = 1 (eta = 1) style
eh, eH2, E = hE(B, M_)
d0 = dotErr(0.0)
def sharpR(eta, ec, L, delta0, kappa, S, Fmin):
    eC2 = (1 + ec) ** 2 * (1 + u) - 1; Am = eC2 + u * (1 + eC2); As = eta * eta * (Am + u * (1 + Am) * (2 + u)); AD = As + u * (1 + As)
    a = AD / delta0; et = a + u * (1 + a); eEC = (1 + ec) * (1 + u) - 1
    errNum = (eEC * eta + et) + u * ((eta + 1) + (eEC * eta + et)); eDen = max(eEC, et) + u * (1 + max(eEC, et))
    eRs = ((1 + errNum / (kappa / (eta + 1))) * (1 + u) + eDen - 1) / (1 - eDen); eRs2 = (1 + eRs) ** 2 * (1 + u) - 1
    eET = (1 + et) * (1 + u) - 1; errPn = (ec + eET * eta) + u * ((1 + eta) + (ec + eET * eta)); ePd = max(ec, eET) + u * (1 + max(ec, eET))
    kP = (errPn / L + ePd) / (1 - ePd); A = kP + u * (1 + kP)
    T = A * S + A * A / (2 * Fmin); ey = T + u * (1 + T)
    return eRs2 + ey + u * (1 + eRs2 + ey)
EXACT = os.environ.get('EXACT', '0') == '1'   # per-direction exact rs^2, rp, F, T instead of |.| <= 1, T >= Tmin
def fres_exact(eta, ec, c):
    """Per-direction error of F and T using the exact magnitudes at this direction (same algebra as sharp_F with
    rho = |rp| and Tmin = 1 - F).  Returns (relative error of F, relative error of T)."""
    Delta = 1 - eta * eta * (1 - c * c)
    t = math.sqrt(Delta); kappa = abs(eta * eta - 1)
    eC2 = (1 + ec) ** 2 * (1 + u) - 1; Am = eC2 + u * (1 + eC2); As = eta * eta * (Am + u * (1 + Am) * (2 + u)); AD = As + u * (1 + As)
    et = AD / Delta + u * (1 + AD / Delta); eEC = (1 + ec) * (1 + u) - 1
    errNum = (eEC * eta + et) + u * ((eta + 1) + (eEC * eta + et)); eDen = max(eEC, et) + u * (1 + max(eEC, et))
    eRs = ((1 + errNum / (kappa / (eta + 1))) * (1 + u) + eDen - 1) / (1 - eDen); eRs2 = (1 + eRs) ** 2 * (1 + u) - 1
    eET = (1 + et) * (1 + u) - 1; errPn = (ec + eET * eta) + u * ((1 + eta) + (ec + eET * eta)); ePd = max(ec, eET) + u * (1 + max(ec, eET))
    A = (errPn / (c + eta * t) + ePd) / (1 - ePd); A = A + u * (1 + A)
    rs = (eta * c - t) / (eta * c + t); rp = (c - eta * t) / (c + eta * t)
    x = rs * rs; F = .5 * (x + rp * rp); Ey = A * (2 * abs(rp) + A) + u * (abs(rp) + A) ** 2
    errF = .5 * ((1 + u) * (eRs2 * x + Ey) + 2 * u * F)
    return errF / F, (errF + u * (1 + errF)) / (1 - F)
def run(eta, a, mu, N=500, M=160):
    a2 = a * a
    wo = (math.sqrt(1 - mu * mu), 0.0, mu); nv = mu
    root = math.sqrt(a2 + (1 - a2) * nv * nv); g1 = 2 * nv / (nv + root)
    F0 = ((eta - 1) / (eta + 1)) ** 2; S = 1.5
    while S * S * F0 < 2: S += .5
    Rt = Tt = 0.0; eRsum = eTsum = 0.0; badT = 0.0
    for i in range(N):
        nh = (i + .5) / N; sn = math.sqrt(1 - nh * nh)
        for j in range(M):
            ph = 2 * math.pi * (j + .5) / M
            h = (sn * math.cos(ph), sn * math.sin(ph), nh)
            vh = wo[0] * h[0] + wo[2] * h[2]
            if vh <= 0: continue
            w = Dg(nh, a) * g1 * vh / nv * (1.0 / N) * (2 * math.pi / M)
            F = fd(vh, eta)
            # reflection
            lr = (2 * vh * h[0] - wo[0], 2 * vh * h[1], 2 * vh * h[2] - wo[2])
            if lr[2] > 0:
                nl = lr[2]; mask = Gg(nv, nl, a) / g1
                ev = d0 / nv; el = d0 / nl
                eG = epsG(max(ev, el)); eMask = (1 + eG) * (1 + u) - 1
                ec = dotErr(eh) / vh
                eF = fres_exact(eta, ec, vh)[0] if EXACT else sharpR(eta, ec, vh + eta * 0.7, 1 - eta * eta, 1 - eta * eta, (math.sqrt(2 / F) if PERDIR else S), (F if PERDIR else F0))
                rr = (1 + eF) * (1 + eMask) * (1 + u) - 1
                Rt += w * F * mask; eRsum += w * F * mask * rr
            # transmission
            if F < 1:
                t = math.sqrt(max(0.0, 1 - eta * eta * (1 - vh * vh)))
                wi = tuple(-eta * wo[k] + (eta * vh - t) * h[k] for k in range(3))
                nl = -wi[2]
                if nl > 0:
                    mask = Gg(nv, nl, a) / g1
                    ev = d0 / nv; el = d0 / nl
                    eG = epsG(max(ev, el)); eMask = (1 + eG) * (1 + u) - 1
                    eoh = dotErr(eh) / vh
                    eT = fres_exact(eta, eoh, vh)[1] if EXACT else fres(eta, vh, 1 - eta * eta, 0.7, 1 - eta * eta, eoh)[0]
                    rr = (1 + eMask) * (1 + eT) * (1 + u) - 1
                    Tt += w * (1 - F) * mask
                    if rr <= 1: eTsum += w * (1 - F) * mask * rr
                    else: badT += w * (1 - F) * mask
    return Rt, Tt, eRsum / max(Rt, 1e-12), eTsum / max(Tt, 1e-12), badT / max(Tt, 1e-12)
if __name__ == "__main__":
    alphas = [float(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [0.09, 0.3, 0.707]
    mus = [float(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [0.0625, 0.25, 0.9]
    for a in alphas:
        for mu in mus:
            R, T, rR, rT, bad = run(2 / 3, a, mu)
            print("alpha=%.3f mu=%.4f  R=%.4f T=%.4f  R+T=%.4f  rho_bar_R=%.3e rho_bar_T=%.3e  bad T mass=%.1e  lambda=%.3f" % (a, mu, R, T, R + T, rR, rT, bad, R / (R + T)), flush=True)
