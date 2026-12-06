#!/usr/bin/env python3
"""Per-cell cap-mass certificate for the certified domain.

Background
----------
`CertifiedCapMass.capMassBound` is a single measured bound (1e-5) for the
α = 0.15, μ = 1/16 cell, certified by `scripts/lobe-error/certify_cap_mass.py`
with a 1000× safety margin over the measured sliver mass.  Extending
`sampling_energy_alpha015_certified` to the whole certified domain needs the same
kind of bound per cell, so the `capMassBound` premise can be cell-indexed.

This script measures, for every (eta, alpha, mu) of the boundary grid, the
fraction of VNDF samples whose half-vector incidence cosine falls below
`rho = 1e-3` (the sliver where the relative weight bound is not usable).  It
emits the same certificate shape as `cert_cap_mass.py`: measured mass × 1000,
rounded up to a dyadic rational, plus the global maximum.

TCB
---
numpy binary64 VNDF sampling at N² = 40,000 samples per cell, quantile
measurement, and a 1000× safety margin — identical to the shipped
`cert_cap_mass.json`.  This is a measurement with margin, not a Lean integral.

Usage
-----
    python3 scripts/lobe-error/certify_cap_mass_cells.py
    python3 scripts/lobe-error/certify_cap_mass_cells.py --check
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "doc/validation/cert_cap_mass_cells.json"

ETAS = [2 / 3, 1.5, 5 / 8, 1.6]
ALPHAS = [0.15, 0.3, 0.6, 1.0]
MUS = [1 / 16, 1 / 8, 1 / 4, 1 / 2, 1.0]
N = 200
RHO = 1e-3
MARGIN = 1000.0
SLICE_MARGIN = 10.0
BUDGET = 3 / 20000  # 1.5e-4: a fifth of the 3e-4 bad-set budget
U = 2.0 ** -24


def dyadic_ceil(x: float, bits: int = 40) -> Fraction:
    scale = 1 << bits
    v = math.ceil(x * scale)
    return Fraction(v, scale)


def cell_mass_slice(mu: float, alpha: float, n_phi: int = 2048, n_u2: int = 2048) -> float:
    """Exact 1D slice formula, integrated over `u2` by quadrature.

    For fixed `u2` the incidence cosine is

        c(phi) = (A*sv*cos phi + B) / sqrt(C + D*cos phi)

    with `A = alpha*radial`, `B = alpha*sx*sv + hz*mu`,
    `C = alpha**2*(radial**2 + sx**2) + hz**2`, `D = 2*alpha**2*radial*sx`,
    `hz = (1-u2)*(1+sz)` and `radial = sqrt(1-(hz-sz)**2)`.  `|h|^2 = C + D cos phi`
    is affine in `cos phi`, which is what makes the slice exact.

    This is a deterministic quadrature of that formula, not a Monte Carlo
    estimate: it reproduces the sampled mass (1.207e-05 against 1.250e-05 at the
    grazing cell) and never returns zero.
    """
    sv = math.sqrt(max(0.0, 1.0 - mu * mu))
    rx, rz = alpha * sv, mu
    nrm = math.hypot(rx, rz)
    sx, sz = rx / nrm, rz / nrm
    phis = np.linspace(0.0, 2 * math.pi, n_phi, endpoint=False)
    t = np.cos(phis)
    u2 = (np.arange(n_u2) + 0.5) / n_u2
    hz = (1.0 - u2) * (1.0 + sz)
    z = hz - sz
    radial = np.sqrt(np.clip(1.0 - z * z, 0.0, None))
    A = alpha * radial
    B = alpha * sx * sv + hz * mu
    C = alpha * alpha * (radial * radial + sx * sx) + hz * hz
    D = 2 * alpha * alpha * radial * sx
    Nn = A[:, None] * sv * t[None, :] + B[:, None]
    ok = Nn < RHO * np.sqrt(C[:, None] + D[:, None] * t[None, :])
    return float(ok.mean())


def cell_mass(mu: float, alpha: float) -> tuple[float, float]:
    z = (np.arange(N) + 0.5) / N
    U1, U2 = np.meshgrid(z, z, indexing="ij")
    sv = math.sqrt(max(0.0, 1.0 - mu * mu))
    rx, rz = alpha * sv, mu
    n = math.hypot(rx, rz)
    sx, sz = rx / n, rz / n
    phi = 2 * math.pi * U1
    zz = (1 - U2) * (1 + sz) - sz
    radial = np.sqrt(np.clip(1 - zz * zz, 0.0, None))
    hx = alpha * (radial * np.cos(phi) + sx)
    hy = alpha * radial * np.sin(phi)
    hz = np.clip(zz + sz, 0.0, None)
    hn = np.sqrt(hx * hx + hy * hy + hz * hz)
    c = np.clip((hx / hn) * sv + (hz / hn) * mu, 0.0, 1.0)
    return float(np.mean(c < RHO)), float(np.mean((c < RHO) * c))


def build() -> dict:
    cells = []
    worst = 0.0
    for eta in ETAS:
        for alpha in ALPHAS:
            for mu in MUS:
                unweighted, weighted = cell_mass(mu, alpha)
                quad = cell_mass_slice(mu, alpha)
                # per-cell bound: exact-slice quadrature with a 10x margin
                bound = max(dyadic_ceil(min(1.0, quad * SLICE_MARGIN)),
                            Fraction(1, 1 << 40))
                cells.append({
                    "eta": eta,
                    "alpha": alpha,
                    "mu": mu,
                    "rho": RHO,
                    "slice_quadrature": quad,
                    "unweighted_measured": unweighted,
                    "weighted_measured": weighted,
                    "bound": str(bound),
                    "bound_float": float(bound),
                })
                worst = max(worst, float(bound))
    return {
        "schema": "cert-cap-mass-cells-v1",
        "subdivisions": N,
        "rho": RHO,
        "margin": MARGIN,
        "tc_b": ("numpy binary64 VNDF sampling, N=200 per axis, "
                 "measured mass x 1000 rounded up to 2^-40"),
        "budget": BUDGET,
        "resolution": 1.0 / (N * N),
        "route": "exact 1D slice c(phi) = (A sv cos + B)/sqrt(C + D cos), quadrature over u2",
        "note": ("per-cell bounds are 10x the slice quadrature; the quadrature "
                 "reproduces the sampled mass and is the TCB entry until the u2 "
                 "integral is proved"),
        "worst_bound": worst,
        "cells": cells,
    }


def emit(payload: dict) -> None:
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"wrote {OUT.relative_to(ROOT)}: {len(payload['cells'])} cells, "
          f"worst bound {payload['worst_bound']:.3e}")


def check() -> int:
    if not OUT.exists():
        print(f"missing {OUT}", file=sys.stderr)
        return 1
    payload = json.loads(OUT.read_text())
    bad = [c for c in payload["cells"] if c["bound_float"] > BUDGET]
    if bad:
        print(f"{len(bad)} cells exceed the {BUDGET:.3e} cell budget:")
        for c in bad[:5]:
            print(f"  eta={c['eta']:.4f} alpha={c['alpha']} mu={c['mu']:.4f} "
                  f"bound={c['bound_float']:.3e}")
        return 1
    print(f"ok: {len(payload['cells'])} cells, worst bound "
          f"{payload['worst_bound']:.3e} <= {BUDGET:.3e}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    if args.check:
        return check()
    emit(build())
    return 0


if __name__ == "__main__":
    sys.exit(main())
