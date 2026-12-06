#!/usr/bin/env python3
"""P1 validation: joint absolute-error envelope of the composed GGX sampling weights.

The legacy chain in chain.py bounds every *factor* in relative error (dotErr/ohmin,
et/delta0, E/a2), which makes the envelope diverge at grazing views and at total
internal reflection.  This script checks the alternative P1 claim:

  the composed weights  W_R = F(c) * G2/G1,  W_T = (1-F(c)) * G2/G1
  have bounded absolute error under binary32 input perturbations, and the
  one remaining Holder point (F at the critical angle, dF/dc ~ 1/sqrt(Delta))
  is integrable against the visible-normal measure.

It also fits the piecewise surrogate pieces (Lambda~, projected GGX radial
density, Fresnel interior and Delta-spline near TIR) and reports their
binary32 evaluation errors against 60-digit references.

Usage: python3 joint_envelope.py
"""
import math
import numpy as np
import mpmath as mp

mp.mp.dps = 60
U = 2.0 ** -24
ETA_IN = [(2.0 / 3.0, "enter 1.5"), (5.0 / 8.0, "enter 1.6")]
ETA_OUT = [(1.5, "exit 1.5"), (1.6, "exit 1.6")]


# ---- exact (60-digit) reference functions ---------------------------------
def fresnel(c, eta):
    """Return (F, 1-F) for eta = n_incident / n_transmitted."""
    c, eta = mp.mpf(c), mp.mpf(eta)
    t2 = 1 - eta ** 2 * (1 - c ** 2)
    if t2 <= 0:
        return mp.mpf(1), mp.mpf(0)
    t = mp.sqrt(t2)
    rs = (eta * c - t) / (eta * c + t)
    rp = (c - eta * t) / (c + eta * t)
    F = (rs ** 2 + rp ** 2) / 2
    return F, 1 - F


def lambig(mu, alpha):
    """Smith Lambda in non-cancelling form."""
    mu, alpha = mp.mpf(mu), mp.mpf(alpha)
    lv = mp.sqrt(alpha ** 2 + (1 - alpha ** 2) * mu ** 2)
    return alpha ** 2 * (1 - mu ** 2) / (2 * mu * (lv + mu))


def ratio(muv, mul, alpha):
    lv, ll = lambig(muv, alpha), lambig(mul, alpha)
    return (1 + lv) / (1 + lv + ll)


def weights(muv, mul, c, alpha, eta):
    F, Tm = fresnel(c, eta)
    R = ratio(muv, mul, alpha)
    return F * R, Tm * R


# ---- binary32 counterparts, as a GPU would evaluate them ------------------
def f32(x):
    return np.float32(x)


def fresnel_f32(c, eta):
    c, eta = f32(c), f32(eta)
    t2 = f32(1) - eta * eta * (f32(1) - c * c)
    if t2 <= 0:
        return f32(1), f32(0)
    t = np.sqrt(t2)
    rs = (eta * c - t) / (eta * c + t)
    rp = (c - eta * t) / (c + eta * t)
    F = (rs * rs + rp * rp) / f32(2)
    return F, f32(1) - F


def lambig_f32(mu, alpha):
    """Non-cancelling form: no (lv - mu) subtraction."""
    mu, alpha = f32(mu), f32(alpha)
    lv = np.sqrt(alpha * alpha + (f32(1) - alpha * alpha) * mu * mu)
    return alpha * alpha * (f32(1) - mu * mu) / (f32(2) * mu * (lv + mu))


def ratio_f32(muv, mul, alpha):
    lv, ll = lambig_f32(muv, alpha), lambig_f32(mul, alpha)
    return (f32(1) + lv) / (f32(1) + lv + ll)


def vndf(muv, alpha, u1, u2, f32_math=False):
    """Spherical-cap VNDF sample; mirrors lightrt bsdf.c sample_conductor_vndf."""
    if f32_math:
        a, mv = f32(alpha), f32(muv)
        sv = np.sqrt(f32(1) - mv * mv)
        rx, ry, rz = a * sv, f32(0), mv
        n = np.sqrt(rx * rx + ry * ry + rz * rz)
        sx, sy, sz = rx / n, ry / n, rz / n
        phi = f32(2 * math.pi) * f32(u1)
        z = (f32(1) - f32(u2)) * (f32(1) + sz) - sz
        radial = np.sqrt(np.maximum(f32(0), f32(1) - z * z))
        hx, hy, hz = radial * np.cos(phi) + sx, radial * np.sin(phi) + sy, z + sz
        hx, hy, hz = a * hx, a * hy, np.maximum(f32(0), hz)
        hn = np.sqrt(hx * hx + hy * hy + hz * hz)
        return (float(hx / hn), float(hy / hn), float(hz / hn))
    a, mv = mp.mpf(alpha), mp.mpf(muv)
    sv = mp.sqrt(1 - mv ** 2)
    rx, ry, rz = a * sv, mp.mpf(0), mv
    n = mp.sqrt(rx ** 2 + ry ** 2 + rz ** 2)
    sx, sy, sz = rx / n, ry / n, rz / n
    phi = 2 * mp.pi * mp.mpf(u1)
    z = (1 - mp.mpf(u2)) * (1 + sz) - sz
    radial = mp.sqrt(max(mp.mpf(0), 1 - z ** 2))
    hx = radial * mp.cos(phi) + sx
    hy = radial * mp.sin(phi) + sy
    hz = z + sz
    hx, hy, hz = a * hx, a * hy, max(mp.mpf(0), hz)
    hn = mp.sqrt(hx ** 2 + hy ** 2 + hz ** 2)
    return (hx / hn, hy / hn, hz / hn)


def cos_v_h(muv, h):
    sv = mp.sqrt(1 - mp.mpf(muv) ** 2)
    return float(sv * h[0] + mp.mpf(muv) * h[2])


# ---- 1. joint envelope under binary32 input perturbation ------------------
def check_joint():
    rng = np.random.default_rng(20261123)
    print("== 1. composed-weight absolute error under binary32 inputs ==")
    print(f"{'case':<16} {'max |dW_R|':>12} {'max |dW_T|':>12} {'/u':>9} {'max |dc|/u':>11}")
    for eta, tag in ETA_IN + ETA_OUT:
        worst_r = worst_t = worst_dc = 0.0
        for alpha in (0.09, 0.3, 0.707, 1.0):
            for muv in (0.0625, 0.125, 0.25, 0.5, 0.9):
                for _ in range(300):
                    mul = float(rng.uniform(muv * 0.5, 1.0))
                    u1, u2 = rng.random(), rng.random()
                    hf = vndf(muv, alpha, u1, u2, True)
                    # Reference: the EXACT weight at the sampled float32 direction.
                    # The sampler-vs-ideal-map deviation is a separate measure
                    # obligation, not a weight-evaluation error.
                    c = cos_v_h(muv, tuple(mp.mpf(x) for x in hf))
                    cf = f32(math.sqrt(max(0.0, 1 - muv ** 2)) * f32(hf[0]) + f32(muv) * f32(hf[2]))
                    if c <= 0 or cf <= 0:
                        continue
                    wr, wt = weights(muv, mul, c, alpha, eta)
                    fr, ft = fresnel_f32(float(cf), eta)
                    rr = ratio_f32(muv, mul, alpha)
                    er = abs(float(fr) * float(rr) - float(wr))
                    et = abs(float(ft) * float(rr) - float(wt))
                    worst_r = max(worst_r, er)
                    worst_t = max(worst_t, et)
                    worst_dc = max(worst_dc, abs(float(cf) - c))
        print(f"{tag:<16} {worst_r:12.3e} {worst_t:12.3e} "
              f"{max(worst_r, worst_t) / U:9.2f} {worst_dc / U:11.2f}")


# ---- 2. the single Holder point and its measure ---------------------------
def check_tir():
    print("\n== 2. critical-angle Holder point (exiting eta=1.5) ==")
    eta = mp.mpf(3) / 2
    ccrit = mp.sqrt(1 - 1 / eta ** 2)
    print(f"c_crit = {float(ccrit):.12f}")
    print(f"{'Delta':>10} {'|d(1-F)/dc|':>14} {'u*|d|':>10}")
    for d in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, U):
        c = ccrit + mp.mpf(d)
        dT = float(mp.diff(lambda x: fresnel(x, eta)[1], c))
        print(f"{d:10.1e} {abs(dT):14.3e} {U * abs(dT):10.3e}")
    # Analytic integral of 1/sqrt(Delta) from the critical angle to normal:
    # int dc/sqrt(eta^2 c^2 - (eta^2-1)) = arccosh(eta c / sqrt(eta^2-1)) / eta.
    hi = mp.acosh(eta / mp.sqrt(eta ** 2 - 1)) / eta
    print(f"integral_c_crit^1 dc/sqrt(Delta) = {float(hi):.6f} (finite)")
    print(f"=> absolute albedo error from the sliver is O(u * {float(hi):.3f}) "
          f"= {U * float(hi):.3e}, versus reserve 1.5e-3")


# ---- 3. piecewise surrogate feasibility -----------------------------------
def cheb_fit(fn, lo, hi, degree):
    nodes = 0.5 * (hi - lo) * np.cos(np.pi * (np.arange(degree + 1) + 0.5) / (degree + 1)) + 0.5 * (hi + lo)
    vals = np.array([fn(float(x)) for x in nodes])
    return np.polynomial.chebyshev.Chebyshev.fit(nodes, vals, degree, domain=[lo, hi])


def report_fit(name, fn, ranges, degree, tail=False):
    """Scale-relative error: max|y-ref| / max|ref| on the piece (functions here
    vanish at endpoints, so a pointwise relative metric is meaningless).
    `tail=True` fits in t=1/x, the correct variable for a decaying tail."""
    print(f"\n{name}: degree {degree}{' (tail in 1/x)' if tail else ''}")
    for lo, hi in ranges:
        tl, th = (1 / hi, 1 / lo) if tail else (lo, hi)
        inv = (lambda t: 1 / t) if tail else (lambda t: t)
        co = cheb_fit(lambda t: fn(inv(t)), tl, th, degree)
        xs = np.linspace(lo, hi, 2001)
        ref = np.array([fn(float(x)) for x in xs])
        ts = (1 / xs) if tail else xs
        y64 = co(ts)
        # Chebyshev.fit maps its input domain to [-1,1]; reproduce that map
        # explicitly for the binary32 Horner evaluation.
        tm = (f32(2) * ts.astype(np.float32) - f32(tl + th)) / f32(th - tl)
        y32 = np.polynomial.chebyshev.chebval(tm, co.coef.astype(np.float32))
        scale = float(np.max(np.abs(ref)))
        e64 = float(np.max(np.abs(y64 - ref)) / scale)
        e32 = float(np.max(np.abs(y32.astype(float) - ref)) / scale)
        print(f"  [{lo:g},{hi:g}] err/full-scale: float64 {e64:.2e}  float32 {e32:.2e} "
              f"(target 2^-12 = {U*4096:.2e})")


def check_surrogates():
    print("\n== 3. piecewise surrogate fits ==")
    report_fit("Lambda~(x)=x^2/(2(1+sqrt(1+x^2)))",
               lambda x: x * x / (2 * (1 + math.sqrt(1 + x * x))),
               [(0, 1), (1, 4)], 6)
    # Large-x asymptotic: Lambda~(x) = x/2 - 1/2 + r(t)/x, t = 1/x,
    # r(t) = 1/4 - t^2/16 + ... is a smooth even polynomial in t.
    lam = lambda x: x * x / (2 * (1 + math.sqrt(1 + x * x)))
    def r(t):
        t = float(t)
        return 0.25 if t == 0 else (lam(1 / t) - 1 / (2 * t) + 0.5) / t
    report_fit("Lambda~ tail residual r(t)=1/4-t^2/16+...", r, [(0, 1 / 32)], 6)
    for lo, hi in ((4, 32), (32, 1e6)):
        ts = np.linspace(1 / hi, 1 / lo, 2001)
        ref = np.array([lam(1 / t) for t in ts])
        approx = np.array([1 / (2 * t) - 0.5 + float(r(t)) * t for t in ts])
        print(f"  Lambda~ asymptotic [{lo:g},{hi:g}] err/full-scale: "
              f"{float(np.max(np.abs(approx - ref)) / np.max(np.abs(ref))):.2e}")
    report_fit("projected GGX radial q(r)=2r/(1+r^2)^2",
               lambda r: 2 * r / (1 + r * r) ** 2,
               [(0, 1), (1, 4)], 8)
    report_fit("q tail in 1/r",
               lambda r: 2 * r / (1 + r * r) ** 2,
               [(4, 32), (32, 1e6)], 6, tail=True)
    for eta in (2 / 3, 1.5, 1.6):
        ccrit = math.sqrt(max(0.0, 1 - 1 / eta ** 2))
        if eta > 1:
            # TIR is c < ccrit (F = 1 exactly); the Delta band is just ABOVE ccrit.
            report_fit(f"F(c; eta={eta:g}) non-TIR interior [ccrit+0.05,1]",
                       lambda c: float(fresnel(c, eta)[0]),
                       [(ccrit + 0.05, 0.9), (0.9, 1.0)], 6)
            report_fit(f"1-F Delta band c=ccrit+q^2 (eta={eta:g})",
                       lambda q: float(fresnel(min(1.0, ccrit + q * q), eta)[1]),
                       [(0, math.sqrt(0.05))], 6)
        else:
            report_fit(f"F(c; eta={eta:g}) interior",
                       lambda c: float(fresnel(c, eta)[0]),
                       [(0.0, 0.3), (0.3, 0.6), (0.6, 1.0)], 6)


if __name__ == "__main__":
    check_joint()
    check_tir()
    check_surrogates()
