#!/usr/bin/env python3
"""Numerical albedo of the PBRSpec EON diffuse and sheen BRDFs (the Lean `Bsdf.lean` formulas).

EON (PBRSpec L2186-2230): the single-scatter albedo of the model equals the closed form
`eonDirectionalAlbedo` exactly, the multi-scatter term then makes the total albedo
`rho E + M (1 - E)` with `M = rho^2 Eavg / (1 - rho (1 - Eavg))`, which is at most `rho <= 1`.
The sheen BRDF of the specification (PBRSpec L781-790) has no energy guarantee: with unit tint
its directional albedo exceeds 1 at low roughness (recorded as a specification finding, LEAN-701).

Exit status 1 when an EON bound fails or the sheen finding disappears. Needs numpy (else 77).
"""
import sys
try:
    import numpy as np
except ImportError:
    print('numpy is not available')
    sys.exit(77)

N = 500
th = (np.arange(N) + 0.5) * (np.pi / 2 / N)
ph = (np.arange(2 * N) + 0.5) * (np.pi / N)
T, P = np.meshgrid(th, ph, indexing='ij')
W = np.sin(T) * (np.pi / 2 / N) * (np.pi / N)
WI = np.stack([np.sin(T) * np.cos(P), np.sin(T) * np.sin(P), np.cos(T)], -1)
C1 = 0.5 - 2 / (3 * np.pi)
C2 = 2 / 3 - 28 / (15 * np.pi)


def eon_g(t):
    return np.sin(t) * (t - np.sin(t) * np.cos(t)) + (2 / 3) * (np.sin(t) * (1 - np.sin(t) ** 3) / np.cos(t) - np.sin(t))


def eon_dir(theta, sigma):
    a = 1 / (1 + C1 * sigma)
    return a + sigma * a / np.pi * eon_g(theta)


def main():
    ok = True
    worst_ss = worst_total = 0.0
    for sigma in (0.0, 0.1, 0.5, 1.0):
        eavg = (1 + C2 * sigma) / (1 + C1 * sigma)
        for rho in (0.25, 0.5, 0.9, 1.0):
            m = rho ** 2 * eavg / (1 - rho * (1 - eavg))
            for tho in (0.0, 0.4, 0.9, 1.3, 1.5):
                wo = np.array([np.sin(tho), 0.0, np.cos(tho)])
                ci = WI[..., 2]
                co = np.cos(tho)
                s = WI @ wo - ci * co
                sot = np.where(s > 0, s / np.maximum(ci, co), s)
                a = 1 / (1 + C1 * sigma)
                e_ss = np.sum(a / np.pi * (1 + sigma * sot) * ci * W)      # rho = 1 single scatter
                worst_ss = max(worst_ss, abs(e_ss - eon_dir(tho, sigma)))
                e_in = eon_dir(WI[..., 2] * 0 + np.arccos(ci), sigma)
                ms = m / np.pi * (1 - eon_dir(tho, sigma)) * np.sum((1 - e_in) * ci * W) / (1 - eavg) \
                    if eavg < 1 else 0.0
                total = rho * e_ss + ms
                worst_total = max(worst_total, total - rho)
                if total > 1 + 2e-3:
                    ok = False
                    print(f'EON albedo {total:.4f} > 1 (sigma={sigma}, rho={rho}, theta_o={tho})')
    print(f'EON: max |single-scatter - closed form| = {worst_ss:.2e}; max (total - rho) = {worst_total:.2e}')
    if worst_ss > 2e-3 or worst_total > 2e-3:
        ok = False
    # sheen finding
    top = 0.0
    for r in (0.05, 0.1, 0.3, 0.5, 1.0):
        peak = 0.0
        for tho in (0.0, 0.5, 1.0, 1.4, 1.5, 1.55):
            wo = np.array([np.sin(tho), 0.0, np.cos(tho)])
            h = WI + wo
            h = h / np.linalg.norm(h, axis=-1, keepdims=True)
            ch = h[..., 2]
            ci = WI[..., 2]
            d = (2 + 1 / r) * np.maximum(1 - ch ** 2, 0) ** (1 / (2 * r)) / (2 * np.pi)
            f = d / (4 * (ci + np.cos(tho) - ci * np.cos(tho)))
            peak = max(peak, float(np.sum(f * ci * W)))
        print(f'sheen (unit tint) roughness {r}: max directional albedo {peak:.4f}')
        top = max(top, peak)
    if top <= 1.0:
        ok = False
        print('sheen albedo no longer exceeds 1: update LEAN-701 and STATUS.md')
    print('lobe energy check: ' + ('OK' if ok else 'FAILED'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
