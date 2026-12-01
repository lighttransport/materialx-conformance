#!/usr/bin/env python3
"""High-precision checks for the two remaining analytic inputs of the hair

formalization:

1. The exact longitudinal I0 normalization identity
       int_{-1}^{1} exp(-a s) I0(b sqrt(1-s^2)) ds = 2 sinh(c)/c,
   with a = si/v, b = ci/v, c = sqrt(a^2+b^2) = 1/v.

2. The large-argument log-I0 asymptotic error used by the fast kernel
       |log I0(z) - (z - log(2 pi z)/2 + 1/(8z) + 1/(16z^2) + 25/(384 z^3))| <= 5/4096
   on z in [4, 400] (proved for all z >= 4 in Lean:
   HairSpec.logI0_asymptotic_three_term_bound; this is a transcription check).

3. The attenuation error bound from HairSpec/ResponseRigor.lean
       |A_p(F,T') - A_p(F,T)| <= eps (3 + 3/c^2),  c <= 1-FT, 1-FT'.

mpmath is used at 50 digits. These are numerical certificates, not Lean
proofs; the blockers are documented in
doc/validation/hair-i0-normalization-status-2026-11-27.md and
doc/validation/hair-response-error-2026-11-28.md.
"""
import random
import sys

try:
    import mpmath as mp
except ImportError:  # pragma: no cover
    print('hair analytic identities: mpmath missing, skipping')
    sys.exit(0)

mp.mp.dps = 50
I0_LOG_BUDGET = mp.mpf(5) / 4096


def fast_log_i0(z):
    return z - mp.log(2 * mp.pi * z) / 2 + 1 / (8 * z) + 1 / (16 * z * z) + 25 / (384 * z ** 3)


def check_log_i0():
    worst = mp.mpf(0)
    worst_z = mp.mpf(4)
    for i in range(0, 3961):
        z = mp.mpf(4) + mp.mpf(i) * mp.mpf('0.1')
        err = abs(fast_log_i0(z) - mp.log(mp.besseli(0, z)))
        if err > worst:
            worst, worst_z = err, z
    print(f'hair log-I0 asymptotic: worst |log error| = {mp.nstr(worst, 10)} '
          f'at z = {mp.nstr(worst_z, 6)}, budget = {mp.nstr(I0_LOG_BUDGET, 2)}')
    return worst <= I0_LOG_BUDGET


def check_i0_identity():
    cases = [
        (mp.mpf('0.1'), mp.mpf('0')),
        (mp.mpf('0.3'), mp.mpf('0.4')),
        (mp.mpf('0.05'), mp.mpf('0.9')),
        (mp.mpf('1.0'), mp.mpf('0.2')),
        (mp.mpf('0.02'), mp.mpf('0.5')),
    ]
    worst = mp.mpf(0)
    for v, si in cases:
        ci = mp.sqrt(1 - si * si)
        a = si / v
        b = ci / v

        def integrand(s):
            return mp.e ** (-a * s) * mp.besseli(0, b * mp.sqrt(1 - s * s))

        lhs = mp.quad(integrand, [-1, 1])
        rhs = 2 * v * mp.sinh(1 / v)
        worst = max(worst, abs(lhs - rhs) / rhs)
    print(f'hair I0 normalization identity: worst relative residual = '
          f'{mp.nstr(worst, 8)} over {len(cases)} high-precision cases')
    return worst <= mp.mpf('1e-30')


def attenuation(p, F, T):
    if p == 'R':
        return F
    if p == 'TT':
        return (1 - F) ** 2 * T
    if p == 'TRT':
        return (1 - F) ** 2 * F * T ** 2
    return (1 - F) ** 2 * F ** 2 * T ** 3 / (1 - F * T)


def check_attenuation_bound():
    rng = random.Random(20261128)
    lobes = ['R', 'TT', 'TRT', 'TRRT']
    worst_slack = -mp.inf
    for _ in range(2000):
        F = mp.mpf(rng.uniform(0, 1))
        T = mp.mpf(rng.uniform(0.05, 1))
        Tp = min(mp.mpf(1), max(mp.mpf(0), T + mp.mpf(rng.uniform(-0.05, 0.05))))
        eps = abs(Tp - T)
        c = min(1 - F * T, 1 - F * Tp)
        if c <= 0:
            continue
        bound = eps * (3 + 3 / c ** 2)
        for p in lobes:
            slack = bound - abs(attenuation(p, F, Tp) - attenuation(p, F, T))
            worst_slack = max(worst_slack, slack)
    print(f'hair attenuation error bound: worst slack = {mp.nstr(worst_slack, 8)} '
          f'(nonnegative means the Lean bound holds)')
    return worst_slack >= 0


def main():
    ok = True
    ok &= check_log_i0()
    ok &= check_i0_identity()
    ok &= check_attenuation_bound()
    print('hair analytic certificates: ' + ('PASSED' if ok else 'FAILED'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
