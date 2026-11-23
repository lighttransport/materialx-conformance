#!/usr/bin/env python3
"""P3: emit the binary32 Chebyshev surrogate table for the certified-weight kernel.

Each piece is fitted in binary64 against a 60-digit reference, then its coefficients are
rounded to binary32.  The emitted C header carries a Clenshaw evaluator and a descriptor
table (range, inverse-variable flag, coefficients).  The self-test below evaluates the
*quantized* coefficients with a binary32 emulation of that exact Clenshaw loop and
requires every piece to meet the 2^-12 full-scale budget.

Output: tests/generated/cert_surrogate_table.h
Usage: python3 gen_surrogates.py
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import mpmath as mp

mp.mp.dps = 60
U = 2.0 ** -24
BUDGET = 2.0 ** -12
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "tests/generated/cert_surrogate_table.h"
MANIFEST = ROOT / "doc/validation/cert_surrogate_manifest.json"


def fresnel(c, eta):
    c, eta = mp.mpf(c), mp.mpf(eta)
    t2 = 1 - eta ** 2 * (1 - c ** 2)
    if t2 <= 0:
        return mp.mpf(1), mp.mpf(0)
    t = mp.sqrt(t2)
    rs = (eta * c - t) / (eta * c + t)
    rp = (c - eta * t) / (c + eta * t)
    F = (rs ** 2 + rp ** 2) / 2
    return F, 1 - F


def lam(x):
    x = mp.mpf(x)
    return x * x / (2 * (1 + mp.sqrt(1 + x * x)))


def qrad(r):
    r = mp.mpf(r)
    return 2 * r / (1 + r * r) ** 2


def fit(fn, lo, hi, degree):
    """Chebyshev coefficients on [lo,hi], rounded to binary32."""
    nodes = 0.5 * (hi - lo) * np.cos(np.pi * (np.arange(degree + 1) + 0.5) / (degree + 1)) + 0.5 * (hi + lo)
    vals = np.array([float(fn(float(x))) for x in nodes])
    co = np.polynomial.chebyshev.Chebyshev.fit(nodes, vals, degree, domain=[lo, hi])
    return np.float32(co.coef)


def cfloat(x):
    """C float literal, always with a decimal point (0 -> 0.0f, not invalid 0f)."""
    s = f"{float(x):.17g}f"
    return s.replace("f", ".0f", 1) if "." not in s and "e" not in s else s


def clenshaw_f32(coefs, t):
    """Binary32 emulation of the C evaluator below (t already mapped to [-1,1])."""
    b1, b2 = np.float32(0), np.float32(0)
    for k in range(len(coefs) - 1, 0, -1):
        b = np.float32(np.float32(np.float32(2) * t * b1) - b2 + coefs[k])
        b2, b1 = b1, b
    return np.float32(np.float32(t * b1) - b2 + coefs[0])


def check_piece(fn, lo, hi, coefs, inv):
    xs = np.linspace(lo, hi, 2001)
    ref = np.array([float(fn(float(x))) for x in xs])
    ts = (1 / xs) if inv else xs
    tm = np.float32((2 * ts - (lo + hi)) / (hi - lo))
    got = np.array([float(clenshaw_f32(coefs, np.float32(t))) for t in tm])
    scale = float(np.max(np.abs(ref)))
    return float(np.max(np.abs(got - ref)) / scale)


# (name, function, lo, hi, degree, inverse variable)
def pieces():
    p = [
        ("lambda_0_1", lam, 0.0, 1.0, 6, 0),
        ("lambda_1_4", lam, 1.0, 4.0, 6, 0),
        ("qrad_0_1", qrad, 0.0, 1.0, 8, 0),
        ("qrad_1_4", qrad, 1.0, 4.0, 8, 0),
    ]
    # Large-x tails: fit in t=1/x, returning the residual r(t) so that
    # lambda(x) = x/2 - 1/2 + r(t)/x, q(r) is fitted directly in t=1/r.
    p.append(("lambda_tail_r", lambda t: (lam(1 / t) - 1 / (2 * t) + 0.5) / t if t > 0
              else mp.mpf(1) / 4, 0.0, 1 / 32, 6, 0))
    # Like lambda_tail_r, this piece takes t = 1/r as its input (inv = 0).
    p.append(("qrad_tail_inv", lambda t: qrad(1 / t), 1 / 32, 1 / 4, 6, 0))
    for eta, tag in ((mp.mpf(2) / 3, "enter15"), (mp.mpf(5) / 8, "enter16"),
                     (mp.mpf(3) / 2, "exit15"), (mp.mpf(8) / 5, "exit16")):
        f = lambda c, e=eta: float(fresnel(c, e)[0])
        if eta > 1:
            cc = float(mp.sqrt(1 - 1 / eta ** 2))
            p += [(f"fres_{tag}_a", f, cc + 0.05, 0.9, 6, 0),
                  (f"fres_{tag}_b", f, 0.9, 1.0, 6, 0)]
            p += [(f"delta_{tag}", lambda v, e=eta, c0=cc: float(fresnel(c0 + v * v, e)[1]),
                   0.0, math.sqrt(0.05), 6, 0)]
        else:
            p += [(f"fres_{tag}_a", f, 0.0, 0.3, 6, 0),
                  (f"fres_{tag}_b", f, 0.3, 0.6, 6, 0),
                  (f"fres_{tag}_c", f, 0.6, 1.0, 6, 0)]
    return p


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true",
                    help="verify the committed header and manifest are reproducible")
    args = ap.parse_args()
    rows = []
    worst = 0.0
    for name, fn, lo, hi, degree, inv in pieces():
        # lambda_tail_r already takes t = 1/x as its input (inv = 0); the
        # kernel computes the reciprocal once and passes it in.
        co = fit(fn, lo, hi, degree)
        err = check_piece(fn, lo, hi, co, inv)
        worst = max(worst, err)
        rows.append((name, lo, hi, degree, inv, co, err))
        print(f"{name:<18} [{lo:.6g},{hi:.6g}] deg={degree} inv={inv} "
              f"binary32 err/full-scale={err:.2e}")
    if worst > BUDGET:
        raise SystemExit(f"surrogate budget failed: worst {worst:.2e} > {BUDGET:.2e}")

    lines = [
        "/* Generated by scripts/lobe-error/gen_surrogates.py -- DO NOT EDIT.",
        " * Certified-weight surrogate pieces (EXT-001). Coefficients are binary32.",
        " * Every piece is verified against a 60-digit reference at <= 2^-12 full-scale error.",
        " */",
        "#ifndef CERT_SURROGATE_TABLE_H",
        "#define CERT_SURROGATE_TABLE_H",
        "",
        "#define CERT_SURROGATE_BUDGET 0.000244140625f  /* 2^-12 */",
        "",
        "typedef struct {",
        "  const char *name; float lo, hi; int degree, inv; const float *coef;",
        "} cert_surrogate_piece;",
        "",
        "/* Clenshaw recurrence for Chebyshev coefficients on [-1,1]. */",
        "static inline float cert_cheb_eval(const float *c, int n, float t) {",
        "  float b1 = 0.0f, b2 = 0.0f;",
        "  for (int k = n - 1; k > 0; --k) {",
        "    float b = 2.0f * t * b1 - b2 + c[k];",
        "    b2 = b1; b1 = b;",
        "  }",
        "  return t * b1 - b2 + c[0];",
        "}",
        "",
        "static inline float cert_surrogate_eval(const cert_surrogate_piece *p, float x) {",
        "  float v = p->inv ? 1.0f / x : x;",
        "  float t = (2.0f * v - (p->lo + p->hi)) / (p->hi - p->lo);",
        "  return cert_cheb_eval(p->coef, p->degree + 1, t);",
        "}",
        "",
    ]
    for name, lo, hi, degree, inv, co, err in rows:
        lines.append(f"/* {name}: measured binary32 err/full-scale {err:.3e} */")
        lines.append(f"static const float cert_{name}_coef[{len(co)}] = {{")
        lines.append("  " + ", ".join(cfloat(c) for c in co))
        lines.append("};")
    lines.append("")
    lines.append("static const cert_surrogate_piece cert_surrogate_pieces[] = {")
    for name, lo, hi, degree, inv, co, err in rows:
        lines.append(f'  {{"{name}", {cfloat(lo)}, {cfloat(hi)}, {degree}, {inv}, cert_{name}_coef}},')
    lines.append("};")
    lines.append(f"#define CERT_SURROGATE_COUNT {len(rows)}")
    lines.append("#endif /* CERT_SURROGATE_TABLE_H */")
    header = "\n".join(lines) + "\n"
    manifest = {
        "schema": "cert-surrogate-table-v1",
        "generator": "scripts/lobe-error/gen_surrogates.py",
        "budget_full_scale": BUDGET,
        "worst_measured_error": worst,
        "piece_count": len(rows),
        "header_sha256": hashlib.sha256(header.encode()).hexdigest(),
        "pieces": [
            {"name": name, "lo": lo, "hi": hi, "degree": degree, "inv": inv,
             "binary32_error_full_scale": err}
            for name, lo, hi, degree, inv, co, err in rows
        ],
    }
    manifest_text = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    if args.check:
        problems = []
        if not OUT.exists() or OUT.read_text() != header:
            problems.append(f"header drift: {OUT}")
        if not MANIFEST.exists() or MANIFEST.read_text() != manifest_text:
            problems.append(f"manifest drift: {MANIFEST}")
        if problems:
            raise SystemExit("surrogate table check FAILED: " + "; ".join(problems))
        print(f"surrogate table: {len(rows)} pieces OK, worst {worst:.3e}, "
              f"sha256 {manifest['header_sha256'][:16]}... (reproducible)")
        return
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(header)
    MANIFEST.write_text(manifest_text)
    print(f"\nwrote {OUT} and {MANIFEST} ({len(rows)} pieces, worst {worst:.2e})")


if __name__ == "__main__":
    main()
