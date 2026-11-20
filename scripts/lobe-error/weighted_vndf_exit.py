"""Sampling-path accounting for the exiting side (eta = n_i/n_t > 1, view from inside the glass), including total
internal reflection.  The Fresnel margin Delta = 1 - eta^2 (1 - vh^2) is taken *per direction* (delta0 = Delta,
tmin = sqrt(Delta)), so the 1/Delta growth near the critical angle is integrated instead of cut off."""
import math, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
import importlib.util
spec = importlib.util.spec_from_file_location("wv", os.path.join(HERE, "weighted_vndf.py"))
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
u = m.u
def run(eta, a, mu, N=500, M=160, tir_guard=8 * float(u)):
    a2 = a * a
    wo = (math.sqrt(1 - mu * mu), 0.0, mu); nv = mu
    root = math.sqrt(a2 + (1 - a2) * nv * nv); g1 = 2 * nv / (nv + root)
    F0 = ((eta - 1) / (eta + 1)) ** 2; S = 1.5
    while S * S * F0 < 2: S += .5
    kappa = eta * eta - 1
    R = T = 0.0; eR = eT = 0.0; bad = 0.0; sliver = 0.0; tir = 0.0
    for i in range(N):
        nh = (i + .5) / N; sn = math.sqrt(1 - nh * nh)
        for j in range(M):
            ph = 2 * math.pi * (j + .5) / M; h = (sn * math.cos(ph), sn * math.sin(ph), nh)
            vh = wo[0] * h[0] + wo[2] * h[2]
            if vh <= 0: continue
            w = m.Dg(nh, a) * g1 * vh / nv * (1.0 / N) * (2 * math.pi / M)
            Delta = 1 - eta * eta * (1 - vh * vh); badflag = False
            ev = m.d0 / nv
            lr = (2 * vh * h[0] - wo[0], 2 * vh * h[1], 2 * vh * h[2] - wo[2])
            if abs(Delta) <= tir_guard:      # branch can flip: treat as bad set (weight <= 1)
                sliver += w; bad += w
                F = m.fd(vh, eta)
                if lr[2] > 0: R += w * F * m.Gg(nv, lr[2], a) / g1
                continue
            if Delta < 0:                    # total internal reflection: F = 1 exactly, float branch agrees
                if lr[2] > 0:
                    nl = lr[2]; mask = m.Gg(nv, nl, a) / g1; el = m.d0 / nl
                    eG = m.epsG(max(ev, el)); eMask = (1 + eG) * (1 + u) - 1
                    R += w * mask; eR += w * mask * eMask; tir += w * mask
                continue
            F = m.fd(vh, eta); t = math.sqrt(Delta)
            ec = m.dotErr(m.eh) / vh
            if lr[2] > 0:
                nl = lr[2]; mask = m.Gg(nv, nl, a) / g1; el = m.d0 / nl
                eG = m.epsG(max(ev, el)); eMask = (1 + eG) * (1 + u) - 1
                try:
                    eF = m.fres_exact(eta, ec, vh)[0] if m.EXACT else m.sharpR(eta, ec, vh + eta * t, Delta, kappa, (math.sqrt(2 / F) if m.PERDIR else S), (F if m.PERDIR else F0))
                    rr = (1 + eF) * (1 + eMask) * (1 + u) - 1
                except ZeroDivisionError: rr = 1e9
                R += w * F * mask
                if 0 <= rr <= 1: eR += w * F * mask * rr
                else: badflag = True
            wi = tuple(-eta * wo[k] + (eta * vh - t) * h[k] for k in range(3)); nl = -wi[2]
            if nl > 0:
                mask = m.Gg(nv, nl, a) / g1; el = m.d0 / nl
                eG = m.epsG(max(ev, el)); eMask = (1 + eG) * (1 + u) - 1
                try:
                    eTt = m.fres_exact(eta, ec, vh)[1] if m.EXACT else m.fres(eta, vh, Delta, t, kappa, ec)[0]
                    rr = (1 + eMask) * (1 + eTt) * (1 + u) - 1
                except ZeroDivisionError: rr = 1e9
                T += w * (1 - F) * mask
                if 0 <= rr <= 1: eT += w * (1 - F) * mask * rr
                else: badflag = True
            if badflag: bad += w
    return R, T, eR / max(R, 1e-12), eT / max(T, 1e-12), bad, sliver, tir
if __name__ == "__main__":
    print("exiting eta=3/2: alpha mu | R  T  R+T | rhoR rhoT | beta(bad mass) sliver | TIR share of R")
    for a in (0.3, 0.707, 1.0):
        for mu in (0.25, 0.5, 0.9):
            R, T, rR, rT, bad, sl, tir = run(1.5, a, mu, N=300, M=100)
            print("%.3f %.3f | %.4f %.4f %.4f | %.2e %.2e | %.2e %.1e | %.2f" % (a, mu, R, T, R + T, rR, rT, bad, sl, tir / max(R, 1e-12)), flush=True)
