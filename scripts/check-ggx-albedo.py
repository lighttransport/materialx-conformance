#!/usr/bin/env python3
"""CPU quadrature check of the two sphere facts behind verif/lean/MtlxSpec/EnergyGeneral.lean.

`ggxAlbedo_le_one` assumes
  (J) the reflection Jacobian: integral g(wi) dS(wi) = integral g(reflect_wo(h)) * 4*max(0, wo.h) dS(h)
  (V) the Smith visible-normal integral:
      integral D(n.h) max(0, wo.h) dS(h) = (n.wo + sqrt(a^2 + (1-a^2)(n.wo)^2)) / 2
and concludes the directional albedo of LightRT's GGX specular lobe is at most 1. This script
integrates each over the sphere with a midpoint rule in (theta, phi) and reports the largest
relative error of (J) and (V) and the largest albedo found, over a grid of roughness a and polar
angle of wo. Exit status is 1 when a tolerance is exceeded. It is numerical evidence, not a proof.
"""
import sys
try:
    import numpy as np
except ImportError:
    print('numpy is not available')
    sys.exit(77)

N = 1200  # theta cells; phi uses 2N


def sphere_grid(n):
    th = (np.arange(n) + 0.5) * (np.pi / n)
    ph = (np.arange(2 * n) + 0.5) * (np.pi / n)
    T, P = np.meshgrid(th, ph, indexing='ij')
    w = np.sin(T) * (np.pi / n) ** 2
    d = np.stack([np.sin(T) * np.cos(P), np.sin(T) * np.sin(P), np.cos(T)], axis=-1)
    return d, w


def ggx_d(a, c):
    out = np.zeros_like(c)
    m = c > 0
    out[m] = a * a / (np.pi * (c[m] ** 2 * (a * a - 1) + 1) ** 2)
    return out


def smith_g2(a, nv, nl):
    lv = np.sqrt(a * a + (1 - a * a) * nv * nv)
    ll = np.sqrt(a * a + (1 - a * a) * nl * nl)
    return np.where((nv > 0) & (nl > 0), 2 * nv * nl / (nv * ll + nl * lv + 1e-300), 0.0)


def schlick(f0, f90, c):
    m = np.clip(1 - c, 0, 1)
    return f0 + (f90 - f0) * m ** 5


def main():
    dirs, w = sphere_grid(N)
    n = np.array([0.0, 0.0, 1.0])
    worst_v = worst_j = worst_e = 0.0
    for a in (0.05, 0.1, 0.3, 0.6, 1.0, 1.5):
        for tho in (0.0, 0.3, 0.7, 1.0, 1.3, 1.5):
            wo = np.array([np.sin(tho), 0.0, np.cos(tho)])
            c = float(n @ wo)
            lo = np.sqrt(a * a + (1 - a * a) * c * c)
            # (V)
            nh = dirs @ n
            woh = dirs @ wo
            v_num = np.sum(ggx_d(a, nh) * np.maximum(0, woh) * w)
            v_ref = (c + lo) / 2
            worst_v = max(worst_v, abs(v_num - v_ref) / v_ref)
            # (J) with a smooth test function g(wi) = 1 + wi.z^2 + 0.5*wi.x
            def g(x):
                return 1 + x[..., 2] ** 2 + 0.5 * x[..., 0]
            lhs = np.sum(g(dirs) * w)
            refl = 2 * woh[..., None] * dirs - wo
            rhs = np.sum(g(refl) * 4 * np.maximum(0, woh) * w)
            worst_j = max(worst_j, abs(lhs - rhs) / abs(lhs))
            # albedo of the lobe with f0 = f90 = 1 (largest Fresnel) in the wi parameterisation
            wi = dirs
            nl = wi @ n
            hv = wi + wo
            hn = np.linalg.norm(hv, axis=-1)
            nh_i = (hv @ n) / np.maximum(hn, 1e-300)
            vh = (hv @ wo) / np.maximum(hn, 1e-300)
            f = schlick(1.0, 1.0, vh) * ggx_d(a, nh_i) * smith_g2(a, c, nl) / (4 * c * np.maximum(nl, 1e-300))
            e = np.sum(np.where(nl > 0, f * nl, 0.0) * w)
            worst_e = max(worst_e, e)
            print(f"a={a:4.2f} theta_o={tho:3.1f}: albedo={e:.5f}  V err={abs(v_num - v_ref) / v_ref:.1e}"
                  f"  J err={abs(lhs - rhs) / abs(lhs):.1e}", flush=True)
    print(f"max albedo {worst_e:.5f}; max relative error: (V) {worst_v:.2e}, (J) {worst_j:.2e}")
    ok = worst_e <= 1.0 + 1e-3 and worst_v < 5e-3 and worst_j < 5e-3
    print('GGX albedo facts: ' + ('OK' if ok else 'FAILED'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
