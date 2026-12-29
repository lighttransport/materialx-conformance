#!/usr/bin/env python3
"""EXT-006. Check uniform error budgets for wave_lobes.h and lightbsdf_wave.glsl.

Exact fractions throughout. Each bound is on the magnitude of the error,
not an estimate from samples. See LightBsdfWaveMass for the geometric proof.
Inputs are stored coordinates with |v.xy| <= 1.001, scales in [2^-16,4096],
and lobe constants c in {1,2,...,512} (powers of two). Outside the scale
range the implementation uses unit mass. Assume finite binary32 operations,
relative errors <= U for +,-,* and <= D for /,sqrt (including the error in
the corresponding rounded literal), and no reassociation. An FMA may omit
one of the charged roundings.
"""
from fractions import Fraction as Q

U, D = Q(1, 2**23), Q(1, 2**21)
# Extra absolute allowance for tiny components, including flushing to zero.
# Norms in the direction strip exceed 2^-21, scaled norms exceed 2^-33.
# Circle A in [2^-24,2^50], S^2 >= 2^-22, 1/S >= 2^-51.
# Normalizing an absolute 2^-126 loss by even 2^-70 costs <= 2^-56.
T = Q(1, 2**50)
PAD = Q(1, 2**14)


def mul(*errors):
    """Relative product error, including any rounding supplied by caller."""
    p = Q(1)
    for e in errors:
        p *= 1 + e
    return p - 1


def inv(e):
    assert 0 <= e < 1
    return e / (1 - e)


def root(e):
    # |sqrt(1+d)-1| <= |d|/(2-|d|) for |d| <= e < 1.
    assert 0 <= e < 1
    return mul(e / (2 - e), D)


def rounded(mag, err):
    return err + U * (mag + err) + T


class Bound:
    """Exact magnitude bound and additive error, possibly in common scaled units."""
    def __init__(self, mag, err=0):
        self.mag, self.err = mag, err

    def __add__(self, b):
        # Also bounds subtraction.
        mag = self.mag + b.mag
        return Bound(mag, rounded(mag, self.err + b.err))

    def __mul__(self, b):
        mag = self.mag * b.mag
        err = self.mag*b.err + b.mag*self.err + self.err*b.err
        return Bound(mag, rounded(mag, err))


def reserve(name, value):
    # The padding itself and final addition may round down. For strips the
    # factor min(1,k) uses the computed directional scale (relative error < 2^-17).
    allowance = PAD * (1-Q(1, 2**17)) * (1-U)
    error = rounded(value.mag + 2*PAD, value.err)
    assert error < allowance, (name, float(error), float(allowance))
    print(f'{name}: error <= {float(error):.9g}, reserve >= {float(allowance):.9g}')


def circle():
    # Squared projected radius. For the brushed case q_i=(s_i/s)*v_i.
    # H uses the computed r=s/c twice and two products.
    assert (1-D)**2*(1-U)**2 > 1-Q(1, 2**17)
    for component, shift in [(0, 20), (mul(D, U), 18)]:
        dot = Q(1001, 1000)**2 * mul(component, component, U, U) + T
        assert rounded(1, dot) < Q(1, 2**shift)
        # Rounding the addition of the shift cannot go below the true m if
        # charged too. Clamping to [0,1] preserves this one-sided inequality.
        assert rounded(2, rounded(1, dot)) < Q(1, 2**shift)

    # From here m is the shifted float in [0,1]. Normalize errors of A,
    # B=A-m, A+m by S. Both |B| and A+m are <= S since S²-(A+m)²=4A(1-m).
    ea = mul(D, D, U)
    eb = rounded(1, ea)
    # Square B, add 4A, then take sqrt and reciprocal. S²=B²+4A.
    es2 = rounded(1, mul(eb, eb, U) + ea + T)
    ei = mul(inv(root(es2)), D)
    ex = mul(eb, ei, U) + T
    ew = mul(ea, ei, ei, U, U) + T
    x = y = Bound(1, ex)
    # H=min(1,4(s/c)²). Exact w=4A/S² <= H since S² >= A².
    # Normalize h and the outer w by H. Inner w stays unscaled.
    w = Bound(1, ew)
    # If computed x > 0 then 1+x >= 1-ex. Otherwise H=1, since
    # A>4 would imply x >= (A-1)/(A+2) >= 1/2.
    assert ex < Q(1, 2)
    den = rounded(2, ex) / (1-ex)
    h = Bound(1, max(mul(ew, inv(den), D, U), rounded(2, ex)) + T)
    c = lambda p: Bound(Q(p, 32))
    inner = c(12)*x + c(4)*y + c(5)*w*y
    correction = c(2)*y + Bound(1, U+T)*inner
    four = h + w*(c(16)*y + c(8)*x + w*correction)
    reserve('circle / H', four)


def strips():
    # Directional strip: t=norm(v), e=v/t, se=1/norm(e/s).
    # For computed t <= 2^-20 the direction strip is omitted entirely.
    et = root(mul(U, U)+T)
    assert et < Q(1, 2)
    ee = mul(inv(et), D, D)
    ek = mul(inv(root(mul(ee, ee, U, U)+T)), D, D)
    assert ek < Q(1, 2**17)
    # Near and far offsets (1 +/- t). The positive shift pays for the
    # offset error. The enlarged k pays for the last product rounding.
    shift = Q(1, 2**19)
    assert rounded(3, rounded(3, Q(1001, 1000)*et)) < shift
    assert (1-ek)*(1+Q(1, 2**16))*(1-U)**2 > 1

    # Evaluate the monotone half mass at the enlarged float argument.
    # u=x/sqrt(1+x²), w=u². Normalize each result by L=min(1,k_exact).
    # |u|<=1 and the two |u|/L sum to <=2.01 (even for t up to 1.001).
    assert (2+Q(1, 1000)+2*shift+4*U)*(1+ek)*(1+Q(1, 2**16))*(1+U)**2 < Q(201, 100)
    eu = mul(inv(root(mul(U, U)+T)), D)
    w = Bound(1, mul(eu, eu, U)+T)
    poly = Bound(1) + w*(Bound(1) + w*(Bound(Q(3, 5), U) + w*Bound(Q(1, 7), D)))
    both = Bound(Q(35, 32))*Bound(Q(201, 100), Q(201, 100)*eu+2*T)*poly
    # Charge two absolute tiny terms per operation and the final sum.
    reserve('strip / L', Bound(both.mag, rounded(both.mag, both.err+16*T)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable Python assertions for the rounding check")
    circle()
    strips()
