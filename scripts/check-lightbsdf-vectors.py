#!/usr/bin/env python3
"""EXT-SUPPORT: EXT-003 -- enclose the floating-point LightBSDF vector rows.

Evaluates the same formulas in outward-rounded interval arithmetic and bounds how far each
printed row is from them. The bound is rigorous for these 42 rows and these transcribed
formulas. It says nothing about the generator (Gen/Vectors/LightBsdf.lean) on other inputs,
and it is not a Lean proof. A comparison that an interval cannot decide fails the run.
"""
import re
import sys
from decimal import Context, Decimal as D, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F
from pathlib import Path

DOWN = Context(prec=50, rounding=ROUND_FLOOR)
UP = Context(prec=50, rounding=ROUND_CEILING)


class I:
    """A closed interval. Every operation rounds its endpoints outward."""

    def __init__(self, lo, hi=None):
        if isinstance(lo, str):
            lo = D(lo)
        self.lo = D(lo)
        self.hi = self.lo if hi is None else D(hi)
        assert self.lo <= self.hi

    @staticmethod
    def of(x):
        return x if isinstance(x, I) else I(x)

    def __add__(self, o):
        o = I.of(o)
        return I(DOWN.add(self.lo, o.lo), UP.add(self.hi, o.hi))

    def __neg__(self):
        return I(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, o):
        return self + (-I.of(o))

    def __rsub__(self, o):
        return I.of(o) - self

    def __mul__(self, o):
        o = I.of(o)
        ends = [(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return I(min(DOWN.multiply(a, b) for a, b in ends),
                 max(UP.multiply(a, b) for a, b in ends))

    def __truediv__(self, o):
        o = I.of(o)
        assert o.lo > 0 or o.hi < 0, "division by an interval containing zero"
        return self * I(DOWN.divide(1, o.hi), UP.divide(1, o.lo))

    def __rtruediv__(self, o):
        return I.of(o) / self

    __radd__ = __add__
    __rmul__ = __mul__

    def __pow__(self, n):
        out = I(1)
        for _ in range(n):
            out = out * self
        if n % 2 == 0:  # an even power is nonnegative
            out = I(max(out.lo, D(0)), out.hi)
        return out

    def sqrt(self):
        assert self.hi >= 0
        lo, hi = max(self.lo, D(0)), self.hi
        # Decimal.sqrt ignores the rounding mode, so step one unit outward.
        return I(max(D(0), DOWN.next_minus(DOWN.sqrt(lo))), UP.next_plus(UP.sqrt(hi)))

    def _cmp(self, o):
        o = I.of(o)
        if self.hi < o.lo:
            return -1
        if self.lo > o.hi:
            return 1
        if self.lo == self.hi == o.lo == o.hi:
            return 0
        raise ArithmeticError(f"undecided comparison {self.lo} {o.lo}")

    def __lt__(self, o):
        return self._cmp(o) < 0

    def __le__(self, o):
        return self._cmp(o) <= 0

    def __gt__(self, o):
        return self._cmp(o) > 0

    def __ge__(self, o):
        return self._cmp(o) >= 0

    @property
    def mid(self):
        return (self.lo + self.hi) / 2


PI = I("3.14159265358979323846264338327950288419716939937510",
       "3.14159265358979323846264338327950288419716939937511")


def dec(q):
    return I(q.numerator) / I(q.denominator)


def parse(token):
    token = token.strip()
    if "/" in token:
        a, b = token.split("/")
        return F(int(a), int(F(b)))
    return F(token)


def series(x, start):
    term = I(1) if start == 0 else x
    total, n = term, start
    while max(abs(term.lo), abs(term.hi)) > D("1e-45") or n < 20:
        term = term * (-(x * x)) / ((n + 1) * (n + 2))
        total += term
        n += 2
    # Alternating tail with decreasing terms (|x| <= 7, n >= 20): below the last term.
    last = max(abs(term.lo), abs(term.hi))
    return total + I(-last, last)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def normalize(a):
    n = dot(a, a).sqrt()
    return [x / n for x in a]


def view(mu):
    return [(1 - mu * mu).sqrt(), I(0), mu]


def cap_half(alpha, v, u, w):
    s = normalize([alpha * v[0], alpha * v[1], v[2]])
    z = (1 - w) * (1 + s[2]) - s[2]
    r = (1 - z * z).sqrt()
    phi = 2 * PI * u
    h = [r * series(phi, 0) + s[0], r * series(phi, 1) + s[1], z + s[2]]
    return normalize([alpha * h[0], alpha * h[1], h[2] if h[2] > 0 else I(0)])


def reflected(v, h):
    c = 2 * dot(v, h)
    return [c * b - a for a, b in zip(v, h)]


def tir(eta, c):
    return 1 - eta * eta * (1 - c * c) <= 0


def transmitted(eta, v, h):
    c = dot(v, h)
    s = eta * c - (1 - eta * eta * (1 - c * c)).sqrt()
    return [s * b - eta * a for a, b in zip(v, h)]


def fresnel(eta, c):
    if tir(eta, c):
        return I(1)
    t = (1 - eta * eta * (1 - c * c)).sqrt()
    ip = lambda a, b: ((a - b) / (a + b)) ** 2
    return (ip(eta * c, t) + ip(c, eta * t)) / 2


def root(alpha, x, y, z):
    return ((alpha * x) ** 2 + (alpha * y) ** 2 + z * z).sqrt()


def mask(alpha, v, lx, ly, cl):
    if cl <= 0:
        return I(0)
    rv = root(alpha, *v)
    return cl * (v[2] + rv) / (v[2] * root(alpha, lx, ly, cl) + cl * rv)


def schlick(f0, c):
    return f0 + (1 - f0) * (1 - c) ** 5


def ggx_d(alpha, hz):
    a2 = alpha * alpha
    t = hz * hz * (a2 - 1) + 1
    return a2 / (PI * t * t)


def visible_d(alpha, v, h):
    return ggx_d(alpha, h[2]) * dot(v, h) * (2 * v[2] / (v[2] + root(alpha, *v))) / v[2]


def refl_density(alpha, v, h):
    return visible_d(alpha, v, h) / (4 * dot(v, h))


# Exact parameter clamps and layer throughputs.
def clamp(x):
    return max(F(0), min(F(1), x))


def alpha_of(r):
    return max(clamp(r) ** 2, F(1, 64))


def ior_of(n):
    return max(F(21, 20), min(F(3), n))


def f0_of(n):
    n = ior_of(n)
    return ((n - 1) / (n + 1)) ** 2


def a_upper(mu, a):
    t = max(F(0), a - F(7, 25))
    return 1 - F(113, 100) * (mu / (mu + F(31, 50))) * (t * t / (t + F(3, 40)))


def b_upper(mu, a):
    o = 1 - mu
    return (F(17, 1000) + F(11, 250) * o + F(61, 500) * o * o
            + F(29, 25) * o ** 5 / (1 + (F(37, 50) * a + F(77, 10) * a * a) / (mu + F(87, 1000))))


def upper(a, mu, value):
    if not F(1, 64) <= a <= 1:
        return F(1)
    return min(F(1), max(clamp(2 - 64 * mu), value))


def albedo_upper(a, f, mu):
    return upper(a, mu, f * a_upper(mu, a) + (1 - f) * b_upper(mu, a))


def white_upper(a, mu):
    return upper(a, mu, a_upper(mu, a))


def refl_row(t):
    metal = t[1] == "1"
    rough, color, sw, ior, mu, u, w = map(parse, t[2:9])
    alpha = dec(alpha_of(rough))
    f0 = dec(clamp(color) if metal else clamp(sw) * f0_of(ior))
    v = view(dec(mu))
    h = cap_half(alpha, v, dec(u), dec(w))
    wi = reflected(v, h)
    return wi + [schlick(f0, dot(v, h)) * mask(alpha, v, *wi)], t[9:]


def glass_row(t):
    thin, inside = t[1] == "1", t[2] == "1"
    rough, ior, mu, u, w = map(parse, t[3:8])
    alpha, n = dec(alpha_of(rough)), dec(ior_of(ior))
    eta = n if inside and not thin else 1 / n
    v = view(dec(mu))
    h = cap_half(alpha, v, dec(u), dec(w))
    c = dot(v, h)
    wr = reflected(v, h)
    f = fresnel(eta, c)
    mr = mask(alpha, v, *wr)
    total = tir(eta, c)
    if thin:
        wt = [wr[0], wr[1], -wr[2]]
    else:
        wt = [I(0), I(0), I(-1)] if total else transmitted(eta, v, h)
    mt = mr if thin else I(0) if total else mask(alpha, v, wt[0], wt[1], -wt[2])
    return wr + wt + [f, mr, mt, f * mr + (1 - f) * mt], t[8:]


def eval_row(t):
    p = [parse(x) for x in t[1:28]]
    bw, col = p[0], p[1:4]
    metal, sw, rough, ior, tw = p[4:9]
    tcol, ssw, scol = p[9:12], p[12], p[13:16]
    cw, ccol, crough, cior = p[16], p[17:20], p[20], p[21]
    thin = t[23] == "1"
    # the parameter list has 22 numbers and the thin flag
    inside = t[24] == "1"
    wo = [dec(parse(x)) for x in t[25:28]]
    wi = [dec(parse(x)) for x in t[28:31]]
    flip = -1 if inside else 1
    v = [wo[0], wo[1], flip * wo[2]]
    wi = [wi[0], wi[1], flip * wi[2]]
    mu = F(round(v[2].mid * 10**6), 10**6)  # the generator's mu is this short rational
    alpha, alpha_c = dec(alpha_of(rough)), dec(alpha_of(crough))
    f0s = dec(clamp(sw) * f0_of(ior))
    f0c = dec(f0_of(cior))
    n = dec(ior_of(ior))
    eta = n if inside and not thin else 1 / n
    ts = dec(max(F(0), 1 - albedo_upper(alpha_of(rough), clamp(sw) * f0_of(ior), mu)))
    twh = dec(max(F(0), 1 - white_upper(alpha_of(rough), mu)))
    coat_pass = max(F(0), 1 - clamp(cw) * albedo_upper(alpha_of(crough), f0_of(cior), mu))
    back = fresnel(eta, v[2])
    m, tw, ssw, cw = (dec(clamp(x)) for x in (metal, tw, ssw, cw))
    out = []
    for i in range(3):
        below = dec((1 - clamp(p[16]) * (1 - clamp(ccol[i]))) * coat_pass)
        bc = dec(clamp(col[i]))
        rho = (1 - ssw) * dec(clamp(bw)) * bc + ssw * dec(clamp(scol[i]))
        tc = dec(clamp(tcol[i]))
        if wi[2] > 0:
            h = normalize([a + b for a, b in zip(v, wi)])
            voh, lam = dot(v, h), wi[2] / PI
            g = mask(alpha, v, *wi) * refl_density(alpha, v, h)
            coat = cw * schlick(f0c, voh) * mask(alpha_c, v, *wi) * refl_density(alpha_c, v, h)
            above = fresnel(eta, voh) * g + (twh * back * lam if thin else 0)
            out.append(coat + below * ((1 - m) * ((1 - tw) * (schlick(f0s, voh) * g + ts * rho * lam)
                                                  + tw * above)
                                       + m * (schlick(bc, voh) * g + twh * bc * lam)))
            continue
        ci = -wi[2]
        if thin:
            h = normalize([v[0] + wi[0], v[1] + wi[1], v[2] + ci])
            voh = dot(v, h)
            val = (1 - fresnel(eta, voh)) * mask(alpha, v, wi[0], wi[1], ci) * refl_density(alpha, v, h)
            out.append(below * (1 - m) * tw * tc * (val + twh * (1 - back) * ci / PI))
            continue
        e = 1 / eta
        raw = [a + e * b for a, b in zip(v, wi)]
        s = -1 if raw[2] < 0 else 1
        h = [s * x for x in normalize(raw)]
        voh, vih = dot(v, h), dot(wi, h)
        if voh > 0 and vih < 0:
            jac = e * e * -vih / (voh + e * vih) ** 2
            out.append(below * (1 - m) * tw * (1 - fresnel(eta, voh)) * mask(alpha, v, wi[0], wi[1], ci)
                       * visible_d(alpha, v, h) * jac)
        else:
            out.append(I(0))
    return out, t[31:]


def main():
    path = Path(sys.argv[1] if len(sys.argv) > 1 else "tests/generated/lean/lightbsdf.inc")
    kinds = {"REFL": refl_row, "GLASS": glass_row, "EVAL": eval_row}
    worst = {k: (D(0), None) for k in kinds}
    count = dict.fromkeys(kinds, 0)
    for line in path.read_text().splitlines():
        m = re.match(r"MTLX_LIGHTBSDF_(REFL|GLASS|EVAL)\((.*)\)$", line)
        if not m:
            continue
        kind, t = m.group(1), [x.strip() for x in m.group(2).split(",")]
        got, want = kinds[kind](t)
        assert len(got) == len(want), (kind, t[0], len(got), len(want))
        count[kind] += 1
        for x, y in zip(got, want):
            diff = x - dec(parse(y))
            size = D(0) if x.lo <= 0 <= x.hi else min(abs(x.lo), abs(x.hi))
            err = UP.divide(max(abs(diff.lo), abs(diff.hi)), max(D(1), size))
            if err > worst[kind][0]:
                worst[kind] = (err, t[0])
    for kind in kinds:
        print(f"{kind}: {count[kind]} rows, error at most {worst[kind][0]:.2e} (row {worst[kind][1]})")
    if sum(count.values()) != 42 or any(w[0] > D("1e-8") for w in worst.values()):
        sys.exit("FAIL")


if __name__ == "__main__":
    main()
