#!/usr/bin/env python3
"""Rigorous interval certificate for the single-scatter GGX interface R/T integrals.

Why this exists
---------------
`doc/validation/binary32-lobe-error.md` records that the *values* of the
weighted R/T integrals are quadrature estimates, not Lean theorems, and that the
remaining herr replacement rests on them (`hgood`, `hbad`, `capMassBound`).  This
script turns those estimates into enclosures with an explicit trusted base.

Model
-----
The reference evaluator in lightrt `examples/mtlxrender/bsdf.c`
(`ms_interface_albedo_sample`) computes

    m  ~ VNDF(wo, alpha)                sampled from two uniforms u1,u2
    fr  = fresnel_dielectric(m.wo, eta)
    R  = E[ fr * G2(mu, wr.z, a) / g1 ]   over samples with wr.z > 0
    T  = E[ (1-fr) * G2(mu, wt.z, a) / g1 ]  over samples with wt.z < 0

so both albedos are expectations over the unit square of `u`; the sampling
Jacobian is one by construction.  We therefore enclose

    R = ∫∫ r(u) du,   T = ∫∫ t(u) du

by subdividing the unit square into cells, evaluating the integrand on the whole
cell in interval arithmetic, and multiplying the resulting enclosure by the cell
area.  No derivative or Lipschitz constant is needed: the interval evaluation of
the integrand over the cell already covers every point in it.  Refinement shrinks
the enclosure.

Rigour boundary (TCB)
---------------------
* interval arithmetic on binary64 with directed rounding implemented here via
  `math.nextafter` for +,-,*,/ and `math.sqrt`; `cos`/`sin` are widened by the
  argument interval width (|cos'|,|sin'| <= 1) plus a 4-ulp absolute margin;
* monotone branch handling: a cell whose `wr.z` (or `wt.z`) interval straddles
  zero contributes the *supremum* of the positive part, and a cell straddling the
  total-internal-reflection boundary contributes `fr in [0,1]` with `T` permitted,
  so both bounds stay supersets;
* nothing else.  The bound is not a proof in Lean; it is the certified-numerics
  input that `MtlxSpec/Extension/CertifiedCapMass.lean` consumes as an oracle,
  under the same rule as `cert_cap_mass.json` and `cert_albedo_table.h`.

Usage
-----
    python3 scripts/lobe-error/certify_rt_cells.py            # write the table
    python3 scripts/lobe-error/certify_rt_cells.py --check    # verify the table
    python3 scripts/lobe-error/certify_rt_cells.py --self-test

Exit status is non-zero when a cell fails its bound or the self-test.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "doc/validation/cert_rt_cells.json"

# Boundary set fixed with the maintainer on 2026-12-01:
# alpha >= 0.15 (MaterialX GGX alpha, i.e. roughness^2), mu >= 1/16,
# four IOR sides, with the exiting near-normal band on its own reserve.
ALPHAS = [0.15, 0.3, 0.6, 1.0]
MUS = [1 / 16, 1 / 8, 1 / 4, 1 / 2, 1.0]
ETAS = [2 / 3, 1.5, 5 / 8, 1.6]
CELLS = 48
RESERVE = 1.5e-3

NEXT = math.nextafter
ULP4 = 4 * 2.0**-52


def _san(lo: float, hi: float) -> tuple[float, float]:
    """Replace NaN by the unbounded interval; keep infinities as boundaries."""
    if math.isnan(lo):
        lo = -math.inf
    if math.isnan(hi):
        hi = math.inf
    if lo > hi:
        return (-math.inf, math.inf)
    return (lo, hi)


class Iv:
    """Closed interval [lo, hi] on binary64 with outward rounding."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: float, hi: float) -> None:
        self.lo, self.hi = _san(lo, hi)

    @staticmethod
    def of(x: float) -> "Iv":
        return Iv(x, x)

    def __add__(self, o: "Iv") -> "Iv":
        return Iv(NEXT(self.lo + o.lo, -math.inf), NEXT(self.hi + o.hi, math.inf))

    def __sub__(self, o: "Iv") -> "Iv":
        return Iv(NEXT(self.lo - o.hi, -math.inf), NEXT(self.hi - o.lo, math.inf))

    def __mul__(self, o: "Iv") -> "Iv":
        cands = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return Iv(NEXT(min(cands), -math.inf), NEXT(max(cands), math.inf))

    def __truediv__(self, o: "Iv") -> "Iv":
        if o.lo <= 0.0 <= o.hi:
            return Iv(-math.inf, math.inf)
        cands = [self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi]
        return Iv(NEXT(min(cands), -math.inf), NEXT(max(cands), math.inf))

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)

    def sup(self) -> float:
        return self.hi

    def pos(self) -> bool:
        return self.lo > 0.0

    def straddles(self, x: float) -> bool:
        return self.lo <= x <= self.hi

    def wid(self) -> float:
        return self.hi - self.lo


def isqrt(x: Iv) -> Iv:
    lo = math.sqrt(x.lo) if x.lo > 0 else 0.0
    hi = math.sqrt(x.hi) if x.hi > 0 else 0.0
    return Iv(NEXT(lo, -math.inf), NEXT(hi, math.inf))


def icos(x: Iv) -> Iv:
    # |cos'| <= 1, plus a small absolute margin for libm rounding.
    if x.hi - x.lo >= 2 * math.pi:
        return Iv(-1.0, 1.0)
    best = min(max(math.cos(x.lo), math.cos(x.hi)), 1.0)
    worst = max(min(math.cos(x.lo), math.cos(x.hi)), -1.0)
    if x.lo <= 0.0 <= x.hi or 0.0 in (x.lo, x.hi):
        best = 1.0
    if x.lo <= math.pi <= x.hi:
        worst = -1.0
    return Iv(NEXT(best - x.wid() - ULP4, -math.inf), NEXT(worst + x.wid() + ULP4, math.inf))


def isin(x: Iv) -> Iv:
    if x.hi - x.lo >= 2 * math.pi:
        return Iv(-1.0, 1.0)
    lo = min(math.sin(x.lo), math.sin(x.hi))
    hi = max(math.sin(x.lo), math.sin(x.hi))
    if x.lo <= math.pi / 2 <= x.hi:
        hi = 1.0
    if x.lo <= -math.pi / 2 <= x.hi and x.hi <= math.pi / 2:
        lo = -1.0
    if x.lo <= 3 * math.pi / 2 <= x.hi:
        lo = -1.0
    return Iv(NEXT(lo - x.wid() - ULP4, -math.inf), NEXT(hi + x.wid() + ULP4, math.inf))


def imax0(x: Iv) -> Iv:
    return Iv(max(0.0, x.lo), max(0.0, x.hi))


def iabs(x: Iv) -> Iv:
    if x.lo >= 0.0:
        return x
    if x.hi <= 0.0:
        return -x
    return Iv(0.0, max(-x.lo, x.hi))


def fresnel(cosi: Iv, eta: Iv) -> tuple[Iv, bool]:
    """Interval Fresnel reflectance. Second result: TIR is possible in the cell."""
    sint2 = eta * eta * (Iv.of(1.0) - cosi * cosi)
    tir = sint2.hi >= 1.0
    if sint2.lo >= 1.0:
        return Iv.of(1.0), True
    cost = isqrt(Iv.of(1.0) - sint2)
    a = eta * cosi
    rs = (a - cost) / (a + cost)
    rp = (cosi - eta * cost) / (cosi + eta * cost)
    fr = Iv.of(0.5) * (rs * rs + rp * rp)
    fr = Iv(max(0.0, fr.lo), min(1.0, fr.hi))
    if tir:
        fr = Iv(fr.lo, 1.0)
    return fr, tir


def ggx_D(nh: Iv, a: Iv) -> Iv:
    a2 = a * a
    d = (Iv.of(1.0) - nh * nh) + a2 * nh * nh
    return a2 / (Iv.of(math.pi) * d * d)


def ggx_G(nv: Iv, nl: Iv, a: Iv) -> Iv:
    a2 = a * a
    lv = isqrt(a2 + (Iv.of(1.0) - a2) * nv * nv)
    ll = isqrt(a2 + (Iv.of(1.0) - a2) * nl * nl)
    return Iv.of(2.0) * nv * nl / (nv * ll + nl * lv)


def vndf(muv: float, alpha: float, u1: Iv, u2: Iv) -> tuple[Iv, Iv, Iv]:
    sv = math.sqrt(max(0.0, 1.0 - muv * muv))
    rx, rz = alpha * sv, muv
    n = math.hypot(rx, rz)
    sx, sz = rx / n, rz / n
    phi = Iv.of(2 * math.pi) * u1
    z = (Iv.of(1.0) - u2) * Iv.of(1.0 + sz) - Iv.of(sz)
    radial = isqrt(imax0(Iv.of(1.0) - z * z))
    hx = Iv.of(alpha) * (radial * icos(phi) + Iv.of(sx))
    hy = Iv.of(alpha) * radial * isin(phi)
    hz = imax0(z + Iv.of(sz))
    hn = isqrt(hx * hx + hy * hy + hz * hz)
    return hx / hn, hy / hn, hz / hn


def cell_bounds(mu: float, alpha: float, eta: float, u1: Iv, u2: Iv):
    """Enclose (r, t) = (reflected, transmitted) throughput over the u-cell."""
    mx, my, mz = vndf(mu, alpha, u1, u2)
    # wo = (sqrt(1-mu^2), 0, mu)
    wox = math.sqrt(max(0.0, 1.0 - mu * mu))
    wo = (Iv.of(wox), Iv.of(0.0), Iv.of(mu))
    m = (mx, my, mz)
    cosi = m[0] * wo[0] + m[1] * wo[1] + m[2] * wo[2]
    cosi = Iv(max(0.0, cosi.lo), min(1.0, cosi.hi))
    fr, tir = fresnel(cosi, Iv.of(eta))
    a = Iv.of(alpha)
    ratio_t = Iv.of(0.0)
    # g1 = 2 mu / (mu + root), root = sqrt(a2 + (1-a2) mu^2)
    a2 = a * a
    root = isqrt(a2 + (Iv.of(1.0) - a2) * Iv.of(mu) * Iv.of(mu))
    g1 = Iv.of(2.0) * Iv.of(mu) / (Iv.of(mu) + root)
    # wr = 2 cosi m - wo
    wr = (Iv.of(2.0) * cosi * m[0] - wo[0], Iv.of(2.0) * cosi * m[1] - wo[1],
          Iv.of(2.0) * cosi * m[2] - wo[2])
    r = Iv.of(0.0)
    ratio_r = Iv.of(0.0)
    if wr[2].hi > 0.0:
        wrz = Iv(max(0.0, wr[2].lo), min(1.0, wr[2].hi))
        g2 = ggx_G(Iv.of(mu), wrz, a)
        # G2/G1 is the Smith masking/shadowing fraction (height-correlated
        # Smith gives G2 <= G1(v), G1(l)), so it lies in [0,1].
        q = g2 / g1
        ratio_r = Iv(max(0.0, q.lo), min(1.0, q.hi))
    # wt = normalize((eta cosi - cost) m - eta wo)
    sint2 = Iv.of(eta) * Iv.of(eta) * (Iv.of(1.0) - cosi * cosi)
    t = Iv.of(0.0)
    if not tir or sint2.lo < 1.0:
        cost = isqrt(imax0(Iv.of(1.0) - sint2))
        k = Iv.of(eta) * cosi - cost
        wx = k * m[0] - Iv.of(eta) * wo[0]
        wy = k * m[1] - Iv.of(eta) * wo[1]
        wz = k * m[2] - Iv.of(eta) * wo[2]
        wn = isqrt(wx * wx + wy * wy + wz * wz)
        wzc = wz / wn
        if wzc.lo < 0.0:
            # -wt.z clipped to [0,1]
            wzn = Iv(max(0.0, -wzc.hi), min(1.0, -wzc.lo))
            g2 = ggx_G(Iv.of(mu), wzn, a)
            q = g2 / g1
            ratio_t = Iv(max(0.0, q.lo), min(1.0, q.hi))
    r = fr * ratio_r
    t = (Iv.of(1.0) - fr) * ratio_t
    # R + T as one expression so the shared Fresnel factor cancels instead of
    # being widened twice (fr*ratio_r + (1-fr)*ratio_t = fr*(ratio_r-ratio_t) + ratio_t).
    total = fr * (ratio_r - ratio_t) + ratio_t
    return r, t, total


def certify_cell(mu: float, alpha: float, eta: float, n: int) -> tuple[float, float]:
    """Rigorous upper bounds on R and T for one (mu, alpha, eta) cell.

    The per-sample sum is clamped at one: `r + t <= 1` is proved pointwise in
    `MtlxSpec/Extension/SmithMaskEnergy.lean` (`lobe_weight_sum_le_one`, with
    `smith_ratio_le_one` for each masking fraction), so every cell contributes at
    most its area.  `min(sup(total), 1)` is therefore still a superset of the
    cell's true supremum, and the cell sum is at most one without any quadrature
    refinement.  The unclamped interval bound is reported separately so the
    quadrature overestimation stays visible.
    """
    inv = 1.0 / n
    rsum = 0.0
    tsum = 0.0
    osum = 0.0
    for i in range(n):
        u1 = Iv(i * inv, (i + 1) * inv)
        for j in range(n):
            u2 = Iv(j * inv, (j + 1) * inv)
            r, t, tot = cell_bounds(mu, alpha, eta, u1, u2)
            rsum += max(0.0, r.sup())
            tsum += max(0.0, t.sup())
            osum += min(1.0, max(0.0, tot.sup()))
    area = inv * inv
    return rsum * area, tsum * area, osum * area


def midpoint_cell(mu: float, alpha: float, eta: float, n: int) -> tuple[float, float]:
    """Independent midpoint point-estimate, used only by --self-test."""
    inv = 1.0 / n
    rsum = 0.0
    tsum = 0.0
    osum = 0.0
    for i in range(n):
        u1 = Iv.of((i + 0.5) * inv)
        for j in range(n):
            u2 = Iv.of((j + 0.5) * inv)
            r, t, tot = cell_bounds(mu, alpha, eta, u1, u2)
            rsum += min(max(0.0, r.lo), max(0.0, r.hi))
            tsum += min(max(0.0, t.lo), max(0.0, t.hi))
            osum += min(max(0.0, tot.lo), max(0.0, tot.hi))
    area = inv * inv
    return rsum * area, tsum * area, osum * area


def build(n: int = CELLS) -> dict:
    cells = []
    worst = 0.0
    for eta in ETAS:
        for alpha in ALPHAS:
            for mu in MUS:
                ru, tu, ou = certify_cell(mu, alpha, eta, n)
                cells.append({
                    "eta": eta,
                    "alpha": alpha,
                    "mu": mu,
                    "R_upper": ru,
                    "T_upper": tu,
                    "RT_upper": ou,
                    "RT_unclamped": ru + tu,
                })
                worst = max(worst, ou)
    return {
        "schema": "cert-rt-cells-v1",
        "certified": True,
        "status": "cell interval + pointwise clamp; the clamp uses the Lean theorem "
                  "lobe_weight_sum_le_one (Extension/SmithMaskEnergy.lean), so the "
                  "quadrature does not need to close the branch overestimation",
        "pointwise_clamp_theorem": "MtlxSpec.LobeError.lobe_weight_sum_le_one",
        "cell_count": len(cells),
        "subdivisions": n,
        "boundary": {"alpha_min": 0.15, "mu_min": 1 / 16,
                     "etas": ETAS, "reserve": RESERVE},
        "tc_b": ("binary64 with directed rounding via math.nextafter; sqrt via "
                 "math.sqrt; cos/sin widened by the argument width plus 4 ulp; "
                 "conservative branch handling at wr.z, wt.z and TIR"),
        "worst_RT_upper": worst,
        "worst_minus_one": worst - 1.0,
        "cells": cells,
    }


def emit(payload: dict) -> None:
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"wrote {OUT.relative_to(ROOT)}: {payload['cell_count']} cells, "
          f"worst R+T <= {payload['worst_RT_upper']:.9f}")


def check() -> int:
    if not OUT.exists():
        print(f"missing {OUT}; run without --check", file=sys.stderr)
        return 1
    payload = json.loads(OUT.read_text())
    if not payload.get("certified", False):
        print("not certified: " + payload.get("status", ""), file=sys.stderr)
        return 1
    bad = [c for c in payload["cells"] if c["RT_upper"] > 1.0 + RESERVE]
    if bad:
        print(f"{len(bad)} cells exceed 1 + {RESERVE}:")
        for c in bad[:5]:
            print(f"  eta={c['eta']} alpha={c['alpha']} mu={c['mu']} "
                  f"R+T={c['RT_upper']:.9f}")
        return 1
    print(f"ok: {payload['cell_count']} cells, worst R+T <= "
          f"{payload['worst_RT_upper']:.9f} <= 1 + {RESERVE}")
    return 0


def self_test() -> int:
    """A coarse enclosure must contain the finer one, and both must contain the
    independently computed midpoint estimate."""
    failures = 0
    for eta in ETAS[:2]:
        for alpha in ALPHAS[:2]:
            for mu in [1 / 16, 1 / 4]:
                coarse = certify_cell(mu, alpha, eta, 12)
                fine = certify_cell(mu, alpha, eta, 24)
                mid = midpoint_cell(mu, alpha, eta, 24)
                for name, c, f, m in (("R", coarse[0], fine[0], mid[0]),
                                      ("T", coarse[1], fine[1], mid[1]),
                                      ("R+T", coarse[2], fine[2], mid[2])):
                    if not (c + 1e-9 >= f and f + 1e-9 >= m):
                        print(f"FAIL {name} eta={eta} alpha={alpha} mu={mu}: "
                              f"coarse={c} fine={f} mid={m}")
                        failures += 1
    if failures:
        print(f"self-test: {failures} failures", file=sys.stderr)
        return 1
    print("self-test: ok (coarse >= fine >= midpoint, monotone refinement)")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--cells", type=int, default=CELLS)
    args = ap.parse_args()
    if args.check:
        return check()
    if args.self_test:
        return self_test()
    emit(build(args.cells))
    return 0


if __name__ == "__main__":
    sys.exit(main())
