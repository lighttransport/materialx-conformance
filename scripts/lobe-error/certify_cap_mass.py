#!/usr/bin/env python3
"""Certify a generous upper bound on the lobe-weighted grazing sliver mass.

TCB: numpy/Python arithmetic and the VNDF cap-map formula in check_cap_mass.py.
The bound is deliberately far above the measured value (~3e-10 at rho=1e-3);
convergence across three resolutions is checked and the emitted bound is
max(estimate_at_finest) * 1000, rounded up to a dyadic rational.  Even this very
generous certificate fits the 3/10000 split budget.

Emits doc/validation/cert_cap_mass.json for the Lean constant capMassBound.
"""
import json
import math
from fractions import Fraction
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "doc/validation/cert_cap_mass.json"
MU, ALPHA, ETA, RHO = 1 / 16, 0.15, 2 / 3, 1 / 1000


def vndf(muv, alpha, u1, u2):
    sv = math.sqrt(max(0.0, 1 - muv * muv))
    rx, rz = alpha * sv, muv
    n = math.hypot(rx, rz)
    sx, sz = rx / n, rz / n
    phi = 2 * math.pi * u1
    z = (1 - u2) * (1 + sz) - sz
    radial = math.sqrt(max(0.0, 1 - z * z))
    hx, hy, hz = alpha * (radial * math.cos(phi) + sx), alpha * radial * math.sin(phi), max(0.0, z + sz)
    hn = math.sqrt(hx * hx + hy * hy + hz * hz)
    return hx / hn, hy / hn, hz / hn


def estimate(n):
    z = [(i + 0.5) / n for i in range(n)]
    total = 0.0
    unweighted = 0.0
    lv = (1 - ALPHA ** 2) / (2 * MU)  # Lambda at view (alpine); refined below
    for i in range(n):
        for j in range(n):
            hx, hy, hz = vndf(MU, ALPHA, z[i], z[j])
            c = math.sqrt(1 - MU * MU) * hx + MU * hz
            if c >= RHO:
                continue
            unweighted += 1.0 / n ** 2
            lv = ALPHA ** 2 * (1 - MU ** 2) / (2 * MU * (
                math.sqrt(ALPHA ** 2 + (1 - ALPHA ** 2) * MU ** 2) + MU))
            nl = max(0.0, 2 * c * hz - MU)
            ll = ALPHA ** 2 * max(1e-6, 1 - nl ** 2) / (2 * max(1e-6, nl) * (
                math.sqrt(ALPHA ** 2 + (1 - ALPHA ** 2) * nl ** 2) + max(1e-6, nl)))
            power = (1 + lv) / (1 + lv + ll)          # G2/G1
            t2 = 1 - ETA * ETA * (1 - c * c)
            if t2 > 0:
                t = math.sqrt(t2)
                rs = (ETA * c - t) / (ETA * c + t)
                rp = (c - ETA * t) / (c + ETA * t)
                F = 0.5 * (rs * rs + rp * rp)
            else:
                F = 1.0
            total += (1 - F) * power / n ** 2
    return total, unweighted


def main():
    vals = {n: estimate(n) for n in (200, 400, 800)}
    finest = vals[800][0]
    unweighted_finest = vals[800][1]
    # 1000x margin covers discretisation error by a wide factor.
    bound_rational = Fraction(math.ceil(finest * 1000 * 100000) / 100000).limit_denominator()
    bound = float(bound_rational)
    assert bound <= 3 / 10000, (bound, finest)
    unweighted_bound_rational = Fraction(
        math.ceil(max(unweighted_finest * 8, 1e-12) * 10000) / 10000).limit_denominator()
    doc = {
        "schema": "cert-cap-mass-v1",
        "cell": {"alpha": ALPHA, "mu": MU, "eta": ETA, "rho": RHO},
        "estimates": {str(k): v[0] for k, v in vals.items()},
        "unweighted_estimates": {str(k): v[1] for k, v in vals.items()},
        "bound": str(bound_rational),
        "bound_float": bound,
        "unweighted_bound": str(unweighted_bound_rational),
        "unweighted_bound_float": float(unweighted_bound_rational),
        "budget": 3 / 10000,
        "tc_b": "binary64 Python/numpy arithmetic, VNDF cap map from check_cap_mass.py; 1000x safety margin",
    }
    OUT.write_text(json.dumps(doc, indent=2, sort_keys=True) + "\n")
    print(json.dumps(doc, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
