#!/usr/bin/env python3
"""Float feasibility of point-plus-Lipschitz albedo certificates (untrusted estimate only).

For a table cell with parameter box θ ∈ c ± h (μ, α, η), the claim E(θ) ≤ upper follows from
    E(c) + Σ_k L_k h_k ≤ upper,
with L_k = ∫ sup_{θ ∈ box} |∂f/∂θ_k| du dv (VNDF unit-square measure; the form a mean-value
proof yields). This script estimates E(c) by midpoint quadrature and L_k by central differences
at the box corners and centre, and reports the cells where the Lipschitz term uses at most half
of the margin `upper − E(c)` (the other half is left for the point-integral certificate).

The integrand is the spherical-cap VNDF map of Lean's real model (`integrand_cap` in
scripts/certify-albedo.py), evaluated in binary64 without rounding control.
"""
import argparse
import glob
import itertools
import json
import os
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'verif/lean'


def response(c, mz, mu, al, eta):
    sint2 = eta**2 * (1 - c**2)
    cost = np.sqrt(np.maximum(0.0, 1 - sint2))
    ec = eta * c
    rs = (ec - cost) / np.maximum(ec + cost, 1e-300)
    rp = (c - eta * cost) / np.maximum(c + eta * cost, 1e-300)
    F = np.clip((rs**2 + rp**2) * 0.5, 0.0, 1.0)
    a2 = al**2
    lam_v = np.sqrt(a2 + (1 - a2) * mu**2)

    def g2_over_g1(l):
        l = np.clip(l, 0.0, 1.0)
        lam_l = np.sqrt(a2 + (1 - a2) * l**2)
        return np.clip(l * (mu + lam_v) / np.maximum(mu * lam_l + l * lam_v, 1e-300), 0.0, 1.0)

    A = g2_over_g1(2 * c * mz - mu)
    B = g2_over_g1(-((ec - cost) * mz - eta * mu))
    return F * A + (1 - F) * B


def integrand(u1, u2, mu, al, eta):
    s = np.sqrt(np.maximum(0.0, 1 - mu**2))
    vx, vz = al * s, mu
    length = np.sqrt(vx**2 + vz**2)
    sx, sz = vx / length, vz / length
    z = (1 - u2) * (1 + sz) - sz
    radial = np.sqrt(np.maximum(0.0, 1 - z**2))
    phase = 2 * np.pi * u1
    hx, hy, hz = radial * np.cos(phase) + sx, radial * np.sin(phase), (1 - u2) * (1 + sz)
    ex, ey, ez = al * hx, al * hy, hz
    norm = np.sqrt(ex**2 + ey**2 + ez**2)
    mx, mz = ex / norm, ez / norm
    c = np.clip(mx * s + mz * mu, 0.0, 1.0)
    return response(c, mz, mu, al, eta)


def grid(n):
    t = (np.arange(n) + 0.5) / n
    return np.meshgrid(t, t, indexing='ij')


def albedo(theta, u1, u2):
    return float(integrand(u1, u2, *theta).mean())


def lipschitz(lo, hi, u1, u2, step=1e-6):
    """L_k ≈ mean over (u,v) of max over sample θ of |∂f/∂θ_k|."""
    samples = [np.array(p) for p in itertools.product(*zip(lo, hi))] + [(np.array(lo) + np.array(hi)) / 2]
    out = []
    for k in range(3):
        worst = np.zeros_like(u1)
        for p in samples:
            a, b = p.copy(), p.copy()
            a[k] -= step
            b[k] += step
            a[0] = min(max(a[0], 0.0), 1.0)
            b[0] = min(max(b[0], 0.0), 1.0)
            d = np.abs(integrand(u1, u2, *b) - integrand(u1, u2, *a)) / (b[k] - a[k])
            worst = np.maximum(worst, d)
        out.append(float(worst.mean()))
    return out


def cells():
    manifest = json.loads((LEAN / 'certificates/albedo/installed-manifest.json').read_text())
    upper = {tuple(e['cell']): e['upper'][0] / e['upper'][1] for e in manifest['useful_entries']}
    slabs = [((a[0] / a[1]) + (b[0] / b[1])) / 2 for a, b in manifest['eta_closed_slabs']]
    halfwidths = [((b[0] / b[1]) - (a[0] / a[1])) / 2 for a, b in manifest['eta_closed_slabs']]
    for path in sorted(glob.glob(str(LEAN / 'certificates/albedo/shards/Cell*.json'))):
        e, j, i = map(int, Path(path).stem.removeprefix('Cell').split('_'))
        yield (e, j, i), upper[(e, j, i)], slabs[e], halfwidths[e]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--n', type=int, default=512, help='quadrature grid per axis')
    parser.add_argument('--json', type=Path)
    args = parser.parse_args()
    u1, u2 = grid(args.n)
    v1, v2 = grid(2 * args.n)
    rows = []
    for (e, j, i), upper, eta, eta_h in cells():
        lo = [i / 64, j / 64, eta - eta_h]
        hi = [(i + 1) / 64, (j + 1) / 64, eta + eta_h]
        centre = [(a + b) / 2 for a, b in zip(lo, hi)]
        E = albedo(centre, u1, u2)
        quad = abs(albedo(centre, v1, v2) - E)
        L = lipschitz(lo, hi, u1, u2)
        h = [(b - a) / 2 for a, b in zip(lo, hi)]
        need = sum(l * w for l, w in zip(L, h))
        margin = upper - E
        rows.append({'cell': [e, j, i], 'upper': upper, 'E_centre': E, 'quadrature': quad,
                     'margin': margin, 'L': L, 'lipschitz_term': need,
                     'feasible': need <= margin / 2})
        print(f'Cell{e}_{j}_{i}: E={E:.5f} margin={margin:.2e} L=({L[0]:.3f},{L[1]:.3f},{L[2]:.3f}) '
              f'term={need:.2e} {"ok" if need <= margin / 2 else "NO"}', flush=True)
    ok = sum(r['feasible'] for r in rows)
    print(f'feasible: {ok} of {len(rows)} cells (Lipschitz term ≤ half the margin)')
    if args.json:
        args.json.write_text(json.dumps(rows, indent=1))


if __name__ == '__main__':
    main()
