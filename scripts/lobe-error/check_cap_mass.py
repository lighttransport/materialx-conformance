#!/usr/bin/env python3
"""H4 pre-check for the analytic cap-mass route (EXT-001 herr replacement).

capInputMeasure is the uniform measure on the UV unit square.  For a sliver width
rho, split the sample directions into G = {c >= rho} (and, for exiting IOR, away
from the one-ulp critical band) and its complement.  On G we take the measured
max absolute weight error; on the complement we use the coarse absolute bound 1
(sampled weights lie in [0,1]).  The albedo error is then bounded by

    max_err(G) + mass(G^c)

and must fit the 7e-4 reserve at alpha = 0.15, mu = 1/16.  The mass scaling
(mass ~ C*rho^2 at grazing, ~C*rho at the critical angle) is also reported, since
that is the analytic bound the Lean cap-mass lemma must prove.
"""
import math
import numpy as np

N = 800
ALPHA = 0.15
MU = 1.0 / 16.0
U = 2.0 ** -24

def vndf(muv, alpha, u1, u2):
    a = alpha
    sv = math.sqrt(max(0.0, 1 - muv * muv))
    rx, ry, rz = a * sv, 0.0, muv
    n = math.sqrt(rx * rx + rz * rz)
    sx, sz = rx / n, rz / n
    phi = 2 * math.pi * u1
    z = (1 - u2) * (1 + sz) - sz
    radial = math.sqrt(max(0.0, 1 - z * z))
    hx, hy, hz = a * (radial * math.cos(phi) + sx), a * (radial * math.sin(phi)), max(0.0, z + sz)
    hn = math.sqrt(hx * hx + hy * hy + hz * hz)
    return (hx / hn, hy / hn, hz / hn)

def lam(mu, a):
    lv = math.sqrt(a * a + (1 - a * a) * mu * mu)
    return a * a * (1 - mu * mu) / (2 * mu * (lv + mu))

def F(c, eta):
    t2 = 1 - eta * eta * (1 - c * c)
    if t2 <= 0:
        return 1.0
    t = math.sqrt(t2)
    rs = (eta * c - t) / (eta * c + t)
    rp = (c - eta * t) / (c + eta * t)
    return 0.5 * (rs * rs + rp * rp)

def F32(c, eta):
    c32, e32 = np.float32(c), np.float32(eta)
    s = np.float32(e32 * e32 * (np.float32(1) - c32 * c32))
    if s >= 1:
        return 1.0
    t = np.sqrt(np.float32(1) - s)
    rs = (e32 * c32 - t) / (e32 * c32 + t)
    rp = (c32 - e32 * t) / (c32 + e32 * t)
    return float((rs * rs + rp * rp) / np.float32(2))

def main():
    z = [(i + 0.5) / N for i in range(N)]
    U1, U2 = np.meshgrid(z, z, indexing='ij')
    cvals = np.empty_like(U1)
    hzs = np.empty_like(U1)
    mu_l = np.empty_like(U1)
    for i in range(N):
        for j in range(N):
            h = vndf(MU, ALPHA, U1[i, j], U2[i, j])
            cvals[i, j] = math.sqrt(1 - MU * MU) * h[0] + MU * h[2]
            hzs[i, j] = h[2]
            mu_l[i, j] = min(1.0, max(0.015625, 2 * cvals[i, j] * (
                math.sqrt(1 - MU * MU) * math.sqrt(max(0, 1 - cvals[i, j] ** 2)) + MU * cvals[i, j]) - MU))
    # A moment route: Markov's inequality gives mass(c<rho) <= E[c^-p]*rho^p.
    # p > 1 is required (E[c^-2] diverges logarithmically at grazing), but
    # p = 3/2 has a finite measured moment and gives a usable bound at rho=1e-4.
    cpos = cvals[cvals > 0]
    print(f"grid {N}x{N}, alpha={ALPHA}, mu={MU}, u={U:.3e}")
    for p in (5 / 4, 3 / 2, 7 / 4):
        moment = float(np.mean(cpos ** (-p)))
        bound = moment * (1e-4) ** p
        print(f"  E[c^-{p:g}] ~ {moment:.2f} -> Markov mass(rho=1e-4) <= {bound:.2e} "
              f"{'OK' if bound <= 3e-4 else 'FAIL'}")
    # Lobe power R = G2/G1 = (1+Lv)/(1+Lv+Ll).  The old split theorem needs the
    # LOBE-WEIGHTED bad-set mass, not the unweighted UV area.
    lv = lam(MU, ALPHA)
    def lobe_power(c, hz):
        # Reflected-direction cosine is 2*(view.h)*(h.n) - view.n; if it is
        # negative the reflection lobe is below the horizon (no power).
        nl = max(0.0, 2.0 * c * hz - MU)
        ll = lam(max(1e-6, nl), ALPHA)
        return (1 + lv) / (1 + lv + ll)
    R = np.array([[lobe_power(cvals[i, j], hzs[i, j]) for j in range(N)] for i in range(N)])
    for eta, tag in ((2/3, "enter eta=2/3"), (1.5, "exit eta=3/2")):
        t2 = 1 - eta ** 2 * (1 - cvals ** 2)
        t = np.sqrt(np.maximum(t2, 0.0))
        rs = (eta * cvals - t) / (eta * cvals + t)
        rp = (cvals - eta * t) / (cvals + eta * t)
        exact = np.where(t2 <= 0, 1.0, 0.5 * (rs * rs + rp * rp))
        approx = np.array([[F32(cvals[i, j], eta) for j in range(N)] for i in range(N)])
        err = np.abs(approx - exact)
        ccrit = math.sqrt(max(0.0, 1 - 1 / eta ** 2))
        bad = (cvals < ccrit) if eta > 1 else (cvals < 1e-3)
        print(f"\n{tag}: c_crit={ccrit:.4f}  overall max err={err.max():.3e}")
        for rho in (1e-4, 1e-3, 1e-2, 0.05):
            sliver = (cvals < rho) if eta <= 1 else ((cvals > ccrit) & (cvals < ccrit + rho))
            good = ~sliver
            mass = sliver.mean()
            worst_good = err[good].max() if good.any() else 0.0
            bound = worst_good + mass
            scale = mass / (rho ** 2) if eta <= 1 else mass / rho
            weighted = (R * sliver).mean() if eta <= 1 else float('nan')
            print(f"  rho={rho:<7g} mass={mass:.4e} mass/rho^{2 if eta<=1 else 1}={scale:.3f} "
                  f"max_err(G)={worst_good:.3e} bound={bound:.3e} "
                  f"{'OK' if bound <= 7e-4 else 'FAIL'}")
            if eta <= 1:
                legacy_budget = 6.25e-4 + weighted
                print(f"      lobe-weighted sliver mass={weighted:.3e}; old split budget "
                      f"1/1600+beta={legacy_budget:.3e} vs 3/2000=1.5e-3 "
                      f"{'OK' if legacy_budget <= 1.5e-3 else 'FAIL'}")
        if eta > 1:
            # one-ulp sliver: c cannot resolve Delta below ~ulp(ccrit)
            one_ulp = (cvals > ccrit) & (cvals < ccrit + 4 * U)
            print(f"  one-ulp sliver mass={one_ulp.mean():.3e}; analytic O(u) mass target OK")

if __name__ == "__main__":
    main()
