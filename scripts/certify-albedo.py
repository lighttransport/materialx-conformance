#!/usr/bin/env python3
"""Certified upper/lower bounds of the single-scatter rough-dielectric interface albedo

    E(mu, alpha, eta) = R(mu) + T(mu)
                      = int_{VNDF_wo} [ F(o.m) G2(mu, l_r)/G1(mu) + (1-F(o.m)) G2(mu, l_t)/G1(mu) ] dm

for the exact ideal-math lobes used by LightRT mtlxrender (fresnel_dielectric, isotropic GGX,
height-correlated Smith G2, ideal reflection/refraction), uniformly over table cells
[mu0,mu1] x [alpha0,alpha1] x [eta0,eta1].

Method: the 2018 Heitz VNDF map (u1,u2) in [0,1]^2 -> m pushes Lebesgue measure to D_wo, so
E = int_{[0,1]^2} g(u; mu, alpha, eta) du.  The square is partitioned into boxes; on each box,
with the cell parameters as intervals, g is enclosed by outward-rounded interval arithmetic and
E is enclosed by sum(area * [lo, hi]).  Boxes with the largest width contribution are bisected
until the cell enclosure width is below the tolerance or the box budget is exhausted.  g is
in [0,1] (G2 <= G1 and F in [0,1]), which also clamps every enclosure.

Rigor: +,-,*,/,sqrt are IEEE-754 binary64 correctly rounded, so one nextafter outward per
operation encloses the real result.  sin/cos come from libm, which is not guaranteed correctly
rounded; their results are widened by 4 ulp plus 1e-15 absolute.  The libm accuracy and the
Python/numpy execution are the trusted computing base of this certificate (see doc STATUS TCB).

Output: JSON certificate with exact rational (hex float) bounds per cell.
"""
import argparse, json, math, sys, time
from fractions import Fraction
from pathlib import Path
from contextlib import nullcontext
import numpy as np

UP, DN = np.inf, -np.inf


def _dn(x):
    return np.nextafter(x, DN)


def _up(x):
    return np.nextafter(x, UP)


class I:
    """Vectorised closed interval [lo, hi] over numpy arrays, outward rounded."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=np.float64)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=np.float64)

    def __add__(a, b):
        if isinstance(b, D):
            return NotImplemented
        b = _c(b)
        return I(_dn(a.lo + b.lo), _up(a.hi + b.hi))
    __radd__ = __add__

    def __sub__(a, b):
        if isinstance(b, D):
            return NotImplemented
        b = _c(b)
        return I(_dn(a.lo - b.hi), _up(a.hi - b.lo))

    def __rsub__(a, b):
        return _c(b) - a

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __mul__(a, b):
        if isinstance(b, D):
            return NotImplemented
        b = _c(b)
        with np.errstate(invalid='ignore', over='ignore'):
            p = [_m0(a.lo, b.lo), _m0(a.lo, b.hi), _m0(a.hi, b.lo), _m0(a.hi, b.hi)]
        return I(_dn(np.minimum.reduce(p)), _up(np.maximum.reduce(p)))
    __rmul__ = __mul__

    def __truediv__(a, b):
        if isinstance(b, D):
            return NotImplemented
        b = _c(b)
        assert np.all((b.lo > 0) | (b.hi < 0)), 'division by an interval containing zero'
        q = [a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi]
        return I(_dn(np.minimum.reduce(q)), _up(np.maximum.reduce(q)))

    def sqr(a):
        lo2, hi2 = a.lo * a.lo, a.hi * a.hi
        mn = np.where((a.lo <= 0) & (a.hi >= 0), 0.0, np.minimum(lo2, hi2))
        return I(np.maximum(_dn(mn), 0.0), _up(np.maximum(lo2, hi2)))

    def sqrt(a):
        lo = np.maximum(a.lo, 0.0)
        hi = np.maximum(a.hi, 0.0)
        return I(np.maximum(_dn(np.sqrt(lo)), 0.0), _up(np.sqrt(hi)))

    def maxc(a, c):  # max(c, x)
        return I(np.maximum(a.lo, c), np.maximum(a.hi, c))

    def pos(a):  # max(0, x)
        return I(np.maximum(a.lo, 0.0), np.maximum(a.hi, 0.0))

    def clamp(a, lo, hi):
        return I(np.clip(a.lo, lo, hi), np.clip(a.hi, lo, hi))

    def hull(a, b):
        return I(np.minimum(a.lo, b.lo), np.maximum(a.hi, b.hi))


def _c(x):
    return x if isinstance(x, I) else I(x)


def _m0(x, y):
    """x*y with the interval convention 0*inf = 0."""
    with np.errstate(invalid='ignore', over='ignore'):
        p = x * y
    return np.where((x == 0) | (y == 0), 0.0, p)


FULL = None  # marker for an unbounded derivative


def _unb(n):
    return I(np.full(n, -np.inf), np.full(n, np.inf))


class D:
    """Interval value plus interval gradient (Clarke enclosure) w.r.t. NV variables.

    Every rule encloses the generalised gradient of a locally Lipschitz composite, so the
    mean-value form f(X) in f(c) + sum_i g_i(X) (X_i - c_i) holds (Lebourg).  A derivative
    that is unbounded on the box (sqrt at 0, division) becomes [-inf, inf], which makes the
    centred enclosure useless but still valid; the caller intersects with the plain one."""
    __slots__ = ('v', 'g')

    def __init__(self, v, g):
        self.v, self.g = v, g

    @staticmethod
    def const(x, n):
        x = _c(x)
        return D(x, [I(np.zeros(n)) for _ in range(NV)])

    def _lift(self, b):
        return b if isinstance(b, D) else D.const(b, self.v.lo.size)

    def __add__(a, b):
        b = a._lift(b); return D(a.v + b.v, [x + y for x, y in zip(a.g, b.g)])
    __radd__ = __add__

    def __sub__(a, b):
        b = a._lift(b); return D(a.v - b.v, [x - y for x, y in zip(a.g, b.g)])

    def __rsub__(a, b):
        return a._lift(b) - a

    def __neg__(a):
        return D(-a.v, [-x for x in a.g])

    def __mul__(a, b):
        b = a._lift(b)
        return D(a.v * b.v, [x * b.v + a.v * y for x, y in zip(a.g, b.g)])
    __rmul__ = __mul__

    def __truediv__(a, b):
        b = a._lift(b)
        q = a.v / b.v
        return D(q, [(x - q * y) / b.v for x, y in zip(a.g, b.g)])

    def __rtruediv__(a, b):
        return a._lift(b) / a

    def sqr(a):
        t = a.v * 2.0
        return D(a.v.sqr(), [t * x for x in a.g])

    def sqrt(a):
        r = a.v.sqrt()
        ok = a.v.lo > 0
        n = a.v.lo.size
        safe = I(np.where(ok, r.lo, 1.0), np.where(ok, r.hi, 1.0)) * 2.0
        g = []
        for x in a.g:
            d = x / safe
            g.append(I(np.where(ok, d.lo, -np.inf), np.where(ok, d.hi, np.inf)))
        return D(r, g)

    def _kink(a, v, inside, outside):
        g = []
        for x in a.g:
            lo = np.where(inside, x.lo, np.where(outside, 0.0, np.minimum(x.lo, 0.0)))
            hi = np.where(inside, x.hi, np.where(outside, 0.0, np.maximum(x.hi, 0.0)))
            g.append(I(lo, hi))
        return D(v, g)

    def maxc(a, c):
        return a._kink(a.v.maxc(c), a.v.lo >= c, a.v.hi <= c)

    def pos(a):
        return a.maxc(0.0)

    def clamp(a, lo, hi):
        inside = (a.v.lo >= lo) & (a.v.hi <= hi)
        outside = (a.v.hi <= lo) | (a.v.lo >= hi)
        return a._kink(a.v.clamp(lo, hi), inside, outside)


NV = 5


def _widen_trig(lo, hi):
    e = 4 * np.spacing(np.maximum(np.abs(lo), np.abs(hi))) + 1e-15
    return np.maximum(lo - e, -1.0), np.minimum(hi + e, 1.0)


def icos(x):
    """cos over [x.lo, x.hi] with 0 <= x.lo <= x.hi <= 2*pi+eps (phi = 2*pi*u2)."""
    a, b = x.lo, x.hi
    ca, cb = np.cos(a), np.cos(b)
    lo, hi = np.minimum(ca, cb), np.maximum(ca, cb)
    # interior extrema: max at 0, 2pi; min at pi
    has_pi = (a <= math.pi) & (b >= math.pi)
    has_0 = (a <= 0) | (b >= 2 * math.pi)
    lo = np.where(has_pi, -1.0, lo)
    hi = np.where(has_0, 1.0, hi)
    # x.lo/x.hi are themselves rounded multiples of pi: treat near-extremum boxes conservatively
    near_pi = (a <= math.pi + 1e-12) & (b >= math.pi - 1e-12)
    lo = np.where(near_pi, -1.0, lo)
    lo, hi = _widen_trig(lo, hi)
    return I(lo, hi)


def isin(x):
    a, b = x.lo, x.hi
    sa, sb = np.sin(a), np.sin(b)
    lo, hi = np.minimum(sa, sb), np.maximum(sa, sb)
    h1, h3 = 0.5 * math.pi, 1.5 * math.pi
    hi = np.where((a <= h1 + 1e-12) & (b >= h1 - 1e-12), 1.0, hi)
    lo = np.where((a <= h3 + 1e-12) & (b >= h3 - 1e-12), -1.0, lo)
    lo, hi = _widen_trig(lo, hi)
    return I(lo, hi)


def tcos(x):
    if isinstance(x, D):
        sn = isin(x.v)
        return D(icos(x.v), [-(sn * g) for g in x.g])
    return icos(x)


def tsin(x):
    if isinstance(x, D):
        cs = icos(x.v)
        return D(isin(x.v), [cs * g for g in x.g])
    return isin(x)


TWO_PI = I(_dn(2 * math.pi), _up(2 * math.pi))


def integrand(u1, u2, mu, al, eta):
    """Interval enclosure of g on boxes u1 x u2 for cell parameters mu, al, eta (all I)."""
    one = I(1.0)
    s = (one - mu.sqr()).sqrt()                       # view sin, wo = (s, 0, mu)
    # stretched view Vh = normalize(al*s, 0, mu)
    vx, vz = al * s, mu
    vl = (vx.sqr() + vz.sqr()).sqrt()
    vhx, vhz = (vx / vl).clamp(0.0, 1.0), (vz / vl).clamp(0.0, 1.0)
    # orthonormal basis: T1 = (0,1,0) x ... for wo in xz-plane: T1 = (-vhz?)  use Heitz:
    # T1 = lensq>0 ? (-Vh.y, Vh.x, 0)/sqrt(lensq) = (0, 1, 0); T2 = Vh x T1 = (-vhz, 0, vhx)
    r = u1.sqrt()
    phi = TWO_PI * u2
    t1 = r * tcos(phi)
    t2 = r * tsin(phi)
    sw = (one + vhz) * 0.5
    t2 = (one - sw) * (one - t1.sqr()).sqrt() + sw * t2
    nz = (one - t1.sqr() - t2.sqr()).pos().sqrt()
    # Nh = t1*T1 + t2*T2 + nz*Vh
    nhx = -t2 * vhz + nz * vhx
    nhy = t1
    nhz = t2 * vhx + nz * vhz
    # Ne = normalize(al*nhx, al*nhy, max(0, nhz))
    ex, ey, ez = al * nhx, al * nhy, nhz.pos()
    el2 = ex.sqr() + ey.sqr() + ez.sqr()
    # el2 >= al^2 * |Nh|^2 > 0 when |Nh|=1; guard lower bound by min(al^2,1)*~1
    el2 = el2.maxc(_dn(np.minimum(_lo(al) * _lo(al), 1.0) * 0.999))
    el = el2.sqrt()
    mx, mz = ex / el, ez / el
    my = ey / el
    c = (mx * s + mz * mu).clamp(0.0, 1.0)            # o.m (VNDF: >= 0)
    return _response(c, mz, mu, al, eta)


def integrand_cap(u1, u2, mu, al, eta):
    """Ideal spherical-cap map used by native sampling and Lean's real model."""
    one = I(1.0)
    s = (one-mu.sqr()).sqrt()
    vx, vz = al*s, mu
    length = (vx.sqr()+vz.sqr()).sqrt()
    sx, sz = (vx/length).clamp(0.,1.), (vz/length).clamp(0.,1.)
    z = (one-u2)*(one+sz)-sz
    radial = (one-z.sqr()).pos().sqrt()
    phase = TWO_PI*u1
    hx, hy = radial*tcos(phase)+sx, radial*tsin(phase)
    # Algebraically z+sz, but retains its positive interior lower bound.
    hz = (one-u2)*(one+sz)
    ex, ey, ez = al*hx, al*hy, hz
    norm = (ex.sqr()+ey.sqr()+ez.sqr()).sqrt()
    mx, mz = ex/norm, ez/norm
    cosine = (mx*s+mz*mu).clamp(0.,1.)
    return _response(cosine,mz,mu,al,eta)


def _response(c, mz, mu, al, eta):
    """F * G2/G1(reflection) + (1-F) * G2/G1(refraction) for o.m = c, m.z = mz."""
    one = I(1.0)
    # Fresnel dielectric, eta = n_i/n_t
    sint2 = eta.sqr() * (one - c.sqr())
    cost = (one - sint2).pos().sqrt()
    ec = eta * c
    den_s = ec + cost
    den_p = c + eta * cost
    tiny = 1e-300
    den_s = den_s.maxc(tiny)
    den_p = den_p.maxc(tiny)
    rs = (ec - cost) / den_s
    rp = (c - eta * cost) / den_p
    F = ((rs.sqr() + rp.sqr()) * 0.5).clamp(0.0, 1.0)
    # TIR: cost = sqrt(max(0, 1 - sint2)) = 0 gives rs = rp = 1, so F = 1 continuously.
    a2 = al.sqr()
    lam_v = (a2 + (one - a2) * mu.sqr()).sqrt()

    def g2_over_g1(l):
        # G2/G1 = l (mu + lam_v) / (mu lam_l + l lam_v), l >= 0; equals 0 at l=0; <= 1
        l = l.pos().clamp(0.0, 1.0)
        lam_l = (a2 + (one - a2) * l.sqr()).sqrt()
        q = l * (mu + lam_v) / (mu * lam_l + l * lam_v)
        return q.clamp(0.0, 1.0)

    # reflection wr = 2 c m - wo: z = 2 c mz - mu
    lr = I(2.0) * c * mz - mu
    A = g2_over_g1(lr)
    # refraction wt = (eta c - cost) m - eta wo: z = (eta c - cost) mz - eta mu;  l_t = -z
    lt = -((ec - cost) * mz - eta * mu)
    B = g2_over_g1(lt)
    return F * A + (one - F) * B


HALF_PI = I(_dn(0.5 * math.pi), _up(0.5 * math.pi))
PI_I = I(_dn(math.pi), _up(math.pi))


def integrand_h(x, y, mu, al, eta):
    """Half-vector (slope-space) parametrisation, x, y in [0,1]:
    slope r = alpha tan(w), w = pi x / 2, phi = 2 pi y.  Then
        E = int int  pi / (mu + lam_v) * max(0, 2 s alpha sin^2 w cos phi + mu sin 2w)
                     * response(m) dx dy,
    with m = (sin t cos phi, sin t sin phi, cos t), cos t = cos w / rho,
    sin t = alpha sin w / rho, rho = sqrt(cos^2 w + alpha^2 sin^2 w).  Bounded (no tan)."""
    one = I(1.0)
    s = (one - mu.sqr()).sqrt()
    w = HALF_PI * x
    sw, cw = tsin(w), tcos(w)
    sw = sw.clamp(0.0, 1.0); cw = cw.clamp(0.0, 1.0)
    phi = TWO_PI * y
    cp = tcos(phi)
    rho2 = (cw.sqr() + al.sqr() * sw.sqr())
    rho2 = rho2.maxc(_dn(np.minimum(_lo(al) * _lo(al), 1.0) * 0.999))
    rho = rho2.sqrt()
    st = al * sw / rho
    ct = (cw / rho).clamp(0.0, 1.0)
    c = (s * st * cp + mu * ct).clamp(0.0, 1.0)
    q = (I(2.0) * s * al * sw.sqr() * cp + mu * I(2.0) * sw * cw).pos()
    a2 = al.sqr()
    lam_v = (a2 + (one - a2) * mu.sqr()).sqrt()
    weight = PI_I / (mu + lam_v) * q
    return weight * _response(c, ct, mu, al, eta)


def _lo(x):
    return x.v.lo if isinstance(x, D) else x.lo


def enclose(b, mu, al, eta, func=None, unit=True):
    """Enclosure [lo, hi] of g over each box (rows of b = u1lo,u1hi,u2lo,u2hi) and the cell
    parameters: plain interval form intersected with the mean-value (centred) form."""
    n = len(b)
    full = lambda v: I(np.full(n, v[0]), np.full(n, v[1]))
    X = [I(b[:, 0], b[:, 1]), I(b[:, 2], b[:, 3]), full(mu), full(al), full(eta)]
    # exact centres for the dyadic u boxes; parameter centres rounded, radii rounded up
    cs = [0.5 * (x.lo + x.hi) for x in X]
    rad = [np.maximum(_up(c - x.lo), _up(x.hi - c)) for c, x in zip(cs, X)]
    seeds = []
    for k, x in enumerate(X):
        g = [I(np.zeros(n)) for _ in range(NV)]
        g[k] = I(np.ones(n))
        seeds.append(D(x, g))
    func = func or integrand
    big = func(*seeds)
    plain = big.v
    fc = func(*[I(c) for c in cs])
    lo, hi = fc.lo.copy(), fc.hi.copy()
    for gi, r in zip(big.g, rad):
        t = gi * I(-r, r)
        lo = _dn(lo + t.lo); hi = _up(hi + t.hi)
    with np.errstate(invalid='ignore'):
        lo = np.where(np.isnan(lo), -np.inf, lo); hi = np.where(np.isnan(hi), np.inf, hi)
    lo = np.maximum(np.maximum(lo, plain.lo), 0.0)
    hi = np.minimum(hi, plain.hi)
    if unit:
        hi = np.minimum(hi, 1.0)
    return lo, hi


def enclose_cap(boxes, mu, al, eta):
    # The v=1 pole has no uniformly nonzero normalization denominator. Its
    # complete rectangle receives the analytic unit response enclosure.
    lo,hi = np.zeros(len(boxes)),np.ones(len(boxes))
    valid = boxes[:,3] < 1
    if np.any(valid):
        try:
            lo[valid],hi[valid] = enclose(boxes[valid],mu,al,eta,func=integrand_cap)
        except AssertionError:
            # Unresolved denominator: reject numerical refinement, retaining
            # the physical [0,1] bound, rather than divide through zero.
            pass
    return lo,hi


def certify_cell(mu, al, eta, tol, budget, n0=32, trace=False, param='vndf', witness=None):
    """Return (lo, hi, nevaluated) bounding E over the parameter cell.

    All boxes stay live; each round bisects (in both u1 and u2) the boxes with the largest
    width contribution until the total width is <= tol or `budget` evaluations are spent.
    """
    if n0 <= 0 or n0 & (n0-1):
        raise ValueError('integration grid size must be a positive power of two')
    paths = None
    if witness is not None:
        depth = n0.bit_length()-1
        paths = [''.join(str((i>>k)&1)+str((j>>k)&1) for k in reversed(range(depth)))
                 for i in range(n0) for j in range(n0)]
    g = np.arange(n0 + 1) / n0
    U1lo, U2lo = np.meshgrid(g[:-1], g[:-1], indexing='ij')
    boxes = np.stack([U1lo.ravel(), U1lo.ravel() + 1 / n0, U2lo.ravel(), U2lo.ravel() + 1 / n0], 1)
    P = lambda v, n: I(np.full(n, v[0]), np.full(n, v[1]))

    def ev(bx):
        if param == 'cap':
            lo, hi = enclose_cap(bx,mu,al,eta)
        elif param == 'vndf':
            lo, hi = enclose(bx, mu, al, eta)
        else:
            lo, hi = enclose(bx, mu, al, eta, func=integrand_h, unit=False)
        area = (bx[:, 1] - bx[:, 0]) * (bx[:, 3] - bx[:, 2])   # exact dyadic
        return _dn(area * lo), _up(area * hi)

    clo, chi = ev(boxes)
    evaluated = len(boxes)
    while True:
        tot_lo, tot_hi = math.fsum(clo), math.fsum(chi)
        if trace:
            print('  n=%d lo=%.6f hi=%.6f w=%.3e' % (evaluated, tot_lo, tot_hi, tot_hi - tot_lo), file=sys.stderr)
        if tot_hi - tot_lo <= tol or evaluated >= budget:
            # Floating totals choose refinement only. Reported sums are exact
            # rationals of outward-rounded per-leaf contributions.
            exact_lo = sum((Fraction(float(x)) for x in clo), Fraction(0))
            exact_hi = sum((Fraction(float(x)) for x in chi), Fraction(0))
            final_lo, final_hi = outward_domain(max(exact_lo,0),min(exact_hi,1))
            if not (0 <= final_lo <= final_hi <= 1):
                raise ArithmeticError("invalid final albedo enclosure")
            if witness is not None:
                rawlo, rawhi = enclose_cap(boxes,mu,al,eta) if param == 'cap' else (
                    enclose(boxes, mu, al, eta) if param == 'vndf' else enclose(
                    boxes, mu, al, eta, func=integrand_h, unit=False))
                leaves = {path: {'range': [float(lo).hex(),float(hi).hex()],
                                 'domain': [float(x).hex() for x in domain]}
                          for path,domain,lo,hi in zip(paths,boxes,rawlo,rawhi)}
                witness.update(version=2, kind='untrusted-albedo-partition-witness',
                    parameterization=param,
                    parameters={name:[float(x).hex() for x in bounds]
                                for name,bounds in [('mu',mu),('alpha',al),('eta',eta)]},
                    tree=partition_witness_tree(leaves),
                    summary=[float(final_lo).hex(),float(final_hi).hex()])
            return final_lo, final_hi, evaluated
        w = chi - clo
        k = max(1, min(len(w) // 4, (budget - evaluated) // 4))
        idx = np.argpartition(w, len(w) - k)[len(w) - k:]
        keep = np.ones(len(w), bool); keep[idx] = False
        b = boxes[idx]
        m1 = 0.5 * (b[:, 0] + b[:, 1]); m2 = 0.5 * (b[:, 2] + b[:, 3])
        nb = np.concatenate([
            np.stack([b[:, 0], m1, b[:, 2], m2], 1), np.stack([m1, b[:, 1], b[:, 2], m2], 1),
            np.stack([b[:, 0], m1, m2, b[:, 3]], 1), np.stack([m1, b[:, 1], m2, b[:, 3]], 1)])
        nlo, nhi = ev(nb)
        evaluated += len(nb)
        if paths is not None:
            selected = [paths[int(i)] for i in idx]
            paths = [paths[int(i)] for i in np.flatnonzero(keep)] + [
                path+suffix for suffix in ('00','10','01','11') for path in selected]
        boxes = np.concatenate([boxes[keep], nb])
        clo = np.concatenate([clo[keep], nlo]); chi = np.concatenate([chi[keep], nhi])


def ref_albedo(mu, al, eta, n=1024):
    """Independent float quadrature of E (shares no code with `integrand`).

    Integrates over microfacet normals m in spherical coordinates (theta, phi) with the
    visible-normal density D_wo(m) = G1(wo) max(0, wo.m) D(m) / mu, the textbook dielectric
    Fresnel, and explicit reflected / refracted directions.  theta uses a tan-map so that
    nodes concentrate where D is peaked.  Midpoint rule; non-rigorous cross-check only."""
    a2 = al * al
    wo = np.array([math.sqrt(max(0.0, 1 - mu * mu)), 0.0, mu])
    lam = lambda c: 0.5 * (np.sqrt(1 + a2 * (1 - c * c) / np.maximum(c * c, 1e-300)) - 1)
    g1 = 1 / (1 + lam(mu))
    # theta = atan(al * tan(pi/2 * x)), x in (0,1): dtheta = al*(pi/2)*sec^2(pi x/2)/(1+al^2 tan^2)
    x = (np.arange(n) + 0.5) / n
    tq = np.tan(0.5 * math.pi * x)
    th = np.arctan(al * tq)
    dth = al * 0.5 * math.pi / np.cos(0.5 * math.pi * x) ** 2 / (1 + (al * tq) ** 2) / n
    ph = (np.arange(2 * n) + 0.5) * (math.pi / n)
    TH, PH = np.meshgrid(th, ph, indexing='ij')
    W = np.meshgrid(dth, np.full(2 * n, math.pi / n), indexing='ij')
    w = W[0] * W[1] * np.sin(TH)
    m = np.stack([np.sin(TH) * np.cos(PH), np.sin(TH) * np.sin(PH), np.cos(TH)], -1)
    cz = m[..., 2]
    D = a2 / (math.pi * (cz * cz * (a2 - 1) + 1) ** 2)
    om = m @ wo
    dens = np.where(om > 0, g1 * om * D / mu, 0.0)
    # Fresnel: Snell with eta = n_i/n_t
    s2t = eta * eta * (1 - om * om)
    ct = np.sqrt(np.maximum(0.0, 1 - s2t))
    rs = (eta * om - ct) / (eta * om + ct + 1e-300)
    rp = (om - eta * ct) / (om + eta * ct + 1e-300)
    F = np.where(s2t >= 1, 1.0, 0.5 * (rs * rs + rp * rp))
    def g2g1(l):
        lp = np.maximum(l, 0.0)
        g2 = 1 / (1 + lam(mu) + lam(np.maximum(lp, 1e-300)))
        return np.where(l > 0, g2 / g1, 0.0)
    wr = 2 * om[..., None] * m - wo
    wt = (eta * om - ct)[..., None] * m - eta * wo
    R = F * g2g1(wr[..., 2])
    T = np.where(s2t < 1, (1 - F) * g2g1(-wt[..., 2]), 0.0)
    return float(np.sum(dens * (R + T) * w))


def partition_witness_tree(leaves, prefix='', bounds=(0.,1.,0.,1.)):
    """Retain exact dyadic split topology; numerical leaf bounds remain untrusted."""
    if prefix in leaves:
        return leaves[prefix]
    a,b,c,d = bounds
    axis = 'u' if len(prefix)%2 == 0 else 'v'
    q = (a+b)/2 if axis == 'u' else (c+d)/2
    left = (a,q,c,d) if axis == 'u' else (a,b,c,q)
    right = (q,b,c,d) if axis == 'u' else (a,b,q,d)
    return dict(axis=axis, split=q.hex(),
        left=partition_witness_tree(leaves,prefix+'0',left),
        right=partition_witness_tree(leaves,prefix+'1',right))


def certify_cell_sub(mu, al, eta, tol, budget, sub=(1, 1, 1), param='vndf'):
    """Certify a parameter cell by splitting it into sub-boxes.

    E is monotone in neither parameter in general, so the enclosure of the whole cell
    is [min sub.lower, max sub.upper].  Each sub-box uses the same proved `enclose`
    rules as `certify_cell`; only the parameter intervals get smaller, which is the
    one lever that helps where the centred-form gradient is unbounded (TIR / kinks).
    With sub=(1,1,1) this is exactly certify_cell.
    """
    pm, pa, pe = sub
    if min(pm, pa, pe) < 1:
        raise ValueError('sub-cell counts must be positive')
    lo, hi, nb = 1.0, 0.0, 0
    for ie in range(pe):
        e0 = eta[0] + (eta[1] - eta[0]) * ie / pe
        e1 = eta[0] + (eta[1] - eta[0]) * (ie + 1) / pe
        for ia in range(pa):
            a0 = al[0] + (al[1] - al[0]) * ia / pa
            a1 = al[0] + (al[1] - al[0]) * (ia + 1) / pa
            for im in range(pm):
                m0 = mu[0] + (mu[1] - mu[0]) * im / pm
                m1 = mu[0] + (mu[1] - mu[0]) * (im + 1) / pm
                l, h, n = certify_cell((m0, m1), (a0, a1), (e0, e1), tol, budget,
                                       param=param)
                lo = min(lo, l)
                hi = max(hi, h)
                nb += n
    return lo, hi, nb


def intersect_table(doc, new_cells):
    """Intersect a freshly computed table with an existing one, cell by cell.

    Returns True on success.  Grid geometry and eta centres must match; an old
    fallback cell is treated as the full range [0,1], so a new certificate can
    tighten it.  A new fallback keeps the old (possibly certified) bounds.
    """
    old = {(c['eta'], c['alpha'], c['mu']): c for c in doc['cells']}
    for k, v in new_cells.items():
        o = old.get(k)
        if o is None:
            return False
        if v is None:
            continue
        if o.get('fallback'):
            continue
        l, h = float.fromhex(o['lo']), float.fromhex(o['hi'])
        new_cells[k] = (max(v[0], l), min(v[1], h), v[2])
    return True


def _cell_job(args):
    k, mu, al, er, tol, budget, sub, param, witness_dir = args
    if witness_dir:
        if tuple(sub) != (1, 1, 1):
            raise ValueError('witness_dir requires sub=(1,1,1)')
        witness = {}
        lo, hi, nb = certify_cell(mu, al, er, tol, budget, witness=witness, param=param)
        witness['cell'] = list(k)
        Path(witness_dir, f'cell-{k[0]}-{k[1]}-{k[2]}.json').write_text(json.dumps(witness))
    else:
        lo, hi, nb = certify_cell_sub(mu, al, er, tol, budget, sub, param)
    return k, lo, hi, nb


def f32_up(x):
    """Smallest binary32 value >= x (x in [0,1])."""
    f = np.float32(x)
    if float(f) < x:
        f = np.nextafter(f, np.float32(np.inf))
    return f


def outward_domain(lower, upper):
    """Enclose exact rational endpoints with binary64 endpoints."""
    lo, hi = float(lower), float(upper)
    if Fraction(lo) > lower:
        lo = math.nextafter(lo, -math.inf)
    if Fraction(hi) < upper:
        hi = math.nextafter(hi, math.inf)
    return lo, hi


def outward_eta_domain(centre, halfwidth):
    """Enclose exact dyadic centre +/- halfwidth, including custom slabs."""
    c, h = Fraction(centre), Fraction(halfwidth)
    return outward_domain(c-h, c+h)


def full_cell_domain(mu, alpha, mu_min, alpha_min):
    """Only certify full closed cells; the native lookup has no clipped-cell metadata."""
    if mu[0] < mu_min or alpha[0] < alpha_min:
        return None
    return mu, alpha


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--mu', type=int, default=64, help='uniform mu cells on [0,1]')
    ap.add_argument('--alpha', type=int, default=64, help='uniform alpha cells on [0,1]')
    ap.add_argument('--eta', type=float, nargs='+', default=[1 / 1.5, 1.5],
                    help='relative IOR (incident/transmitted) cell centres')
    ap.add_argument('--eta-halfwidth', type=float, default=0.01)
    ap.add_argument('--mu-min', type=float, default=1 / 64,
                    help='cells not wholly at or above this view cosine use fallback')
    ap.add_argument('--alpha-min', type=float, default=1 / 64,
                    help='cells not wholly at or above this roughness use fallback')
    ap.add_argument('--tol', type=float, default=2e-3)
    ap.add_argument('--budget', type=int, default=1 << 16)
    ap.add_argument('--jobs', type=int, default=8)
    ap.add_argument('--sub', type=int, nargs=3, metavar=('MU', 'ALPHA', 'ETA'),
                    default=[1, 1, 1],
                    help='split each parameter cell into MU x ALPHA x ETA sub-boxes '
                         '(total cost scales with their product; default 1 1 1)')
    ap.add_argument('--param', choices=['vndf', 'half'], default='vndf',
                    help='sampling parameterisation: VNDF map (default) or experimental '
                         'half-vector slope map (cross-check with --self-test before use)')
    ap.add_argument('--intersect', help='JSON table to intersect with, cell by cell')
    ap.add_argument('--only', action='append', metavar='E,A,M',
                    help='recompute only cell (eta index, alpha index, mu index); '
                         'repeatable, requires --intersect; other cells are carried over')
    ap.add_argument('--json', help='write the JSON certificate here')
    ap.add_argument('--header', help='write the C table of binary32 upper bounds here')
    ap.add_argument('--parameterization', choices=['vndf','cap'], default='vndf')
    ap.add_argument('--witness-dir', help='export untrusted partition witnesses, not checked certificates')
    ap.add_argument('--self-test', action='store_true')
    a = ap.parse_args()
    if a.mu <= 0 or a.alpha <= 0:
        ap.error("table dimensions must be positive")
    if a.self_test:
        bad = 0
        rng = np.random.default_rng(1)
        for _ in range(6):
            mu, al = rng.uniform(0.1, 1.0), rng.uniform(0.05, 1.0)
            eta = float(rng.choice([1 / 1.5, 1.5, 1.33]))
            lo, hi, nb = certify_cell((mu, mu), (al, al), (eta, eta), 2e-3, 1 << 18)
            r = ref_albedo(mu, al, eta, 1024)
            ok = lo <= r <= hi
            bad += not ok
            print(f'mu={mu:.3f} a={al:.3f} eta={eta:.3f} [{lo:.6f},{hi:.6f}] ref={r:.6f} '
                  f'{"ok" if ok else "FAIL"}')
        # Parameter sub-cells: the enclosing interval must still contain an
        # independent quadrature, and intersecting with a coarser enclosure must
        # never widen it.
        for mu, al, eta in [(0.41, 0.37, 1 / 1.5), (0.63, 0.72, 1.5)]:
            coarse = certify_cell((mu, mu), (al, al), (eta, eta), 2e-3, 1 << 14)
            fine = certify_cell_sub((mu, mu), (al, al), (eta, eta), 2e-3, 1 << 14,
                                    (2, 2, 1))
            r = ref_albedo(mu, al, eta, 1024)
            ok = fine[0] <= r <= fine[1] and fine[0] >= coarse[0] and fine[1] <= coarse[1]
            bad += not ok
            print(f'subcells mu={mu:.3f} a={al:.3f} eta={eta:.3f} '
                  f'[{fine[0]:.6f},{fine[1]:.6f}] ref={r:.6f} {"ok" if ok else "FAIL"}')
        # Experimental half-vector slope map must enclose the same independent
        # quadrature as the default VNDF map before it may tighten a table.
        for mu, al, eta in [(0.61, 0.56, 1 / 1.5), (0.5, 0.56, 1.5),
                            (0.28, 0.56, 1.6)]:
            half = certify_cell((mu, mu), (al, al), (eta, eta), 2e-3, 1 << 15,
                                param='half')
            r = ref_albedo(mu, al, eta, 1024)
            ok = half[0] <= r <= half[1]
            bad += not ok
            print(f'half     mu={mu:.3f} a={al:.3f} eta={eta:.3f} '
                  f'[{half[0]:.6f},{half[1]:.6f}] ref={r:.6f} {"ok" if ok else "FAIL"}')
        sys.exit(1 if bad else 0)
    import multiprocessing as mp
    if a.only and not a.intersect:
        sys.exit('--only requires --intersect so carried-over cells are available')
    cells, old_doc = {}, None
    if a.intersect:
        with open(a.intersect) as f:
            old_doc = json.load(f)
        for c in old_doc['cells']:
            k = (c['eta'], c['alpha'], c['mu'])
            cells[k] = None if c.get('fallback') else \
                (float.fromhex(c['lo']), float.fromhex(c['hi']), int(c['evaluated']))
    only = set()
    for spec in a.only or []:
        try:
            e, j, i = (int(x) for x in spec.split(','))
        except ValueError:
            sys.exit(f'bad --only cell: {spec!r}')
        only.add((e, j, i))
    mus = [outward_domain(Fraction(i,a.mu),Fraction(i+1,a.mu)) for i in range(a.mu)]
    als = [outward_domain(Fraction(j,a.alpha),Fraction(j+1,a.alpha)) for j in range(a.alpha)]
    jobs = []
    if a.witness_dir:
        Path(a.witness_dir).mkdir(parents=True,exist_ok=True)
    for e, eta in enumerate(a.eta):
        er = outward_eta_domain(eta, a.eta_halfwidth)
        for j in range(a.alpha):
            for i in range(a.mu):
                k = (e, j, i)
                if only and k not in only:
                    continue
                if k not in cells:
                    domain = full_cell_domain(mus[i], als[j],
                                              a.mu_min, a.alpha_min)
                    if domain is None:
                        cells[k] = None
                        continue
                    mu, al = domain
                    jobs.append((k, mu, al, er, a.tol, a.budget,
                                 tuple(a.sub), a.param, a.witness_dir))
    t0 = time.time()
    with (mp.Pool(a.jobs) if a.jobs > 1 else nullcontext(None)) as pool:
        results = pool.imap_unordered(_cell_job, jobs, chunksize=4) if pool else map(_cell_job, jobs)
        for n, (k, lo, hi, nb) in enumerate(results):
            cells[k] = (float(lo), float(hi), int(nb))
            if n % 256 == 0:
                print(f'{n}/{len(jobs)} cells, {time.time() - t0:.0f}s', file=sys.stderr, flush=True)
    if a.intersect and old_doc is not None:
        if not intersect_table(old_doc, cells):
            sys.exit('intersect: table geometry or eta centres do not match')
    out = []
    for (e, j, i), v in sorted(cells.items()):
        rec = dict(eta=e, alpha=j, mu=i)
        if v is None:
            rec['fallback'] = True
        else:
            rec.update(lo=v[0].hex(), hi=v[1].hex(), evaluated=v[2])
        out.append(rec)
    doc = dict(parameterization=a.parameterization, kind='dielectric-interface-albedo', method='interval+centred-form, outward rounded',
               trusted=['IEEE-754 binary64 correctly rounded + - * / sqrt',
                        'libm sin/cos within 4 ulp + 1e-15', 'numpy/Python execution'],
               mu_cells=a.mu, alpha_cells=a.alpha, eta=a.eta, eta_halfwidth=a.eta_halfwidth,
               mu_min=a.mu_min, alpha_min=a.alpha_min, tol=a.tol, budget=a.budget,
               sub=a.sub, param=a.param, intersect=a.intersect,
               seconds=round(time.time() - t0, 1), cells=out)
    if a.json:
        with open(a.json, 'w') as f:
            json.dump(doc, f, indent=0)
    if a.header:
        with open(a.header, 'w') as f:
            f.write('/* Generated by materialx-conformance/scripts/certify-albedo.py; do not edit.\n'
                    ' * Certified upper bounds (rounded up to binary32) of the single-scatter\n'
                    ' * rough-dielectric interface albedo R+T over closed cells\n'
                    ' * mu in [i/MU, (i+1)/MU], alpha in [j/AL, (j+1)/AL], eta in [c-h, c+h].\n'
                    ' * 1.0f marks an uncertified (fallback) cell: no compensation. */\n')
            f.write('#pragma once\n')
            f.write(f'#define CERT_ALBEDO_MU {a.mu}\n#define CERT_ALBEDO_ALPHA {a.alpha}\n')
            f.write(f'#define CERT_ALBEDO_ETA_COUNT {len(a.eta)}\n')
            f.write(f'#define CERT_ALBEDO_ETA_HALFWIDTH {a.eta_halfwidth!r}\n')
            f.write('static const double cert_albedo_eta[CERT_ALBEDO_ETA_COUNT] = {'
                    + ', '.join(repr(x) for x in a.eta) + '};\n')
            f.write('static const float cert_albedo_upper_tab[CERT_ALBEDO_ETA_COUNT][CERT_ALBEDO_ALPHA]'
                    '[CERT_ALBEDO_MU] = {\n')
            for e in range(len(a.eta)):
                f.write(' {\n')
                for j in range(a.alpha):
                    row = []
                    for i in range(a.mu):
                        v = cells[(e, j, i)]
                        row.append('1.0f' if v is None else float(f32_up(v[1])).hex().join(['', 'f'])
                                   if False else ('%.9ef' % float(f32_up(v[1]))))
                    f.write('  {' + ', '.join(row) + '},\n')
                f.write(' },\n')
            f.write('};\n')
    print(f'done: {len(jobs)} certified cells in {time.time() - t0:.0f}s', file=sys.stderr)


if __name__ == '__main__':
    main()
