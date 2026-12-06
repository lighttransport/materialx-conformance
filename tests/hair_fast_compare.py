#!/usr/bin/env python3
"""Validate the fast hair BSDF kernel against the exact denotation.

The exact helpers are imported from hair_full_reference.py. The fast evaluator
replaces exp(-x) in Beer-Lambert and the trimmed logistic with the fitted
piecewise-linear LUT in materialx/hair/1.0/hair_fast_table.json. Trigonometry,
I0 and sinh are still used here; removing those is the next optimization step.
The worst-case absolute error is checked against a declared budget.
"""
import importlib.util
import json
import math
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location(
    'hair_full_reference', ROOT / 'tests/hair_full_reference.py')
ref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ref)

TABLE = json.loads((ROOT / 'materialx/hair/1.0/hair_fast_table.json').read_text())
NODES = TABLE['nodes']
XMAX = TABLE['domain'][1]
CELLS = TABLE['cells']
BUDGET = 0.002  # declared absolute response budget; empirical, not proved
# Absolute log-I0 error budget for z >= 4.  Proved in Lean:
# HairSpec.logI0_asymptotic_three_term_bound gives |fast_log_i0 - log I0| <= 5/(16 z^4)
# <= 886e-6 for z >= 4 (logI0_asymptotic_three_term_bound_sharp), and
# HairSpec.hairMp_fast_branch3_error turns it into a
# relative kernel error exp(886e-6 + 1/2900) - 1 < 1/800 (sinh term: log_sinh_asymptotic_error_sharp).
I0_LOG_BUDGET = 886e-6


def fast_log_i0(z):
    """Log-domain asymptotic used for large arguments of the fast kernel."""
    return (z - 0.5 * math.log(2 * math.pi * z) +
            1 / (8 * z) + 1 / (16 * z * z) + 25 / (384 * z ** 3))


def fast_exp_neg(x):
    a = abs(x)
    if a >= XMAX:
        v = 0.0
    else:
        p = a / XMAX * CELLS
        k = min(int(p), CELLS - 1)
        t = p - k
        v = NODES[k] * (1 - t) + NODES[k + 1] * t
    return v if x >= 0 else (1.0 / v if v > 0 else math.exp(-x))


def fast_mp(v, si, ci, so, co):
    """Longitudinal kernel without the I0 series or sinh in the hot path.

    Small-argument cases use the exact helper; large-argument cases use the
    leading log-asymptotics log I0(z) ~ z - 0.5 log(2*pi*z) and
    log sinh(y) ~ y - log 2. This is fitted/approximate data, not a proved bound.
    """
    z = abs(ci * co) / v
    y = 1 / v
    if z <= 4.0 and y <= 4.0:
        return ref.mp(v, si, ci, so, co)
    log_i0 = (fast_log_i0(z)) if z > 4.0 else \
        math.log(max(ref.i0(z), 1e-300))
    log_sinh = (y - math.log(2.0)) if y > 4.0 else math.log(math.sinh(y))
    log_mp = -(si * so) / v + log_i0 - math.log(2 * v) - log_sinh
    if log_mp <= 0:
        return fast_exp_neg(-log_mp)
    back = fast_exp_neg(log_mp)
    return 1.0 / back if back > 0 else 1e300


def fast_response(case):
    (eta, sigma, vR, vTT, vTRT, s, alpha, ti, to, go, gt, x) = case
    co = math.cos(go)
    cot = math.cos(gt)
    so = math.sin(to)
    cto = math.cos(to)
    theta_t = so / eta  # sin(theta_t), PBRSpec L2457
    ctt = math.sqrt(1 - theta_t * theta_t)
    f = ref.fresnel(eta, cto * co)
    t = fast_exp_neg(sigma * (2 * cot / ctt))
    one_f = 1 - f
    a = [f, one_f ** 2 * t, one_f ** 2 * f * t ** 2,
         one_f ** 2 * f ** 2 * t ** 3 / (1 - f * t)]
    vs = [vR, vTT, vTRT, vTRT]
    shifted = [ti + 2 * alpha, ti - alpha, ti - 4 * alpha, ti]
    m = [fast_mp(v, math.sin(ang), math.cos(ang), so, cto)
         for v, ang in zip(vs, shifted)]
    sp = s * math.sqrt(math.pi / 8)
    e = fast_exp_neg(x / sp)
    n = e / (sp * (1 + e) ** 2) / ref.trim(sp)
    n_uniform = 1 / (2 * math.pi)
    return sum(ai * mi * ni for ai, mi, ni in zip(a, m, [n, n, n, n_uniform]))


def make_frame(case):
    """Precompute the fiber frame angles once, as the host renderer would."""
    (eta, sigma, vR, vTT, vTRT, s, alpha, ti, to, go, gt, x) = case
    co = math.cos(go)
    cot = math.cos(gt)
    so = math.sin(to)
    cto = math.cos(to)
    theta_t = so / eta  # sin(theta_t), PBRSpec L2457
    ctt = math.sqrt(1 - theta_t * theta_t)
    shifted = [ti + 2 * alpha, ti - alpha, ti - 4 * alpha, ti]
    return {
        'eta': eta, 'sigma': sigma, 'vs': [vR, vTT, vTRT, vTRT],
        's': s, 'x': x, 'co': co, 'cot': cot, 'so': so, 'cto': cto,
        'ctt': ctt,
        'si': [math.sin(a) for a in shifted],
        'ci': [math.cos(a) for a in shifted],
    }


def fast_fresnel(eta, mu):
    """Schlick approximation: no sqrt/pow of complex Fresnel terms."""
    f0 = ((eta - 1) / (eta + 1)) ** 2
    return f0 + (1 - f0) * (1 - mu) ** 5


def response_from_frame(fr, fast, schlick=False):
    """Evaluate a hair response from precomputed angles only (no trig)."""
    mu = fr['cto'] * fr['co']
    f = fast_fresnel(fr['eta'], mu) if schlick else ref.fresnel(fr['eta'], mu)
    exp_fn = fast_exp_neg if fast else lambda z: math.exp(-z)
    t = exp_fn(fr['sigma'] * (2 * fr['cot'] / fr['ctt']))
    one_f = 1 - f
    a = [f, one_f ** 2 * t, one_f ** 2 * f * t ** 2,
         one_f ** 2 * f ** 2 * t ** 3 / (1 - f * t)]
    mp_fn = fast_mp if fast else ref.mp
    m = [mp_fn(v, si, ci, fr['so'], fr['cto'])
         for v, si, ci in zip(fr['vs'], fr['si'], fr['ci'])]
    sp = fr['s'] * math.sqrt(math.pi / 8)
    if fast:
        e = fast_exp_neg(fr['x'] / sp)
    else:
        e = math.exp(-(fr['x'] / sp))
    n = e / (sp * (1 + e) ** 2) / ref.trim(sp)
    n_uniform = 1 / (2 * math.pi)
    return sum(ai * mi * ni for ai, mi, ni in zip(a, m, [n, n, n, n_uniform]))


def check_log_i0_asymptotic(samples=4000, zmin=4.0, zmax=400.0):
    """Measure the remaining empirical input of the fast longitudinal kernel.

    The Lean composition theorem turns an absolute log-I0 error `eps` into a
    relative kernel error `exp(eps + 1/2900) - 1` (sharp sinh bound; `1/128` before).  The budget is the proved
    bound (`886e-6`); this sampled check must stay below it (it is a sanity
    check of the transcription, not the source of the guarantee).
    """
    worst = 0.0
    worst_z = zmin
    for i in range(samples + 1):
        z = zmin + (zmax - zmin) * i / samples
        err = abs(fast_log_i0(z) - math.log(ref.i0(z)))
        if err > worst:
            worst, worst_z = err, z
    print(f'hair log-I0 asymptotic: worst |log error| = {worst:.6e} '
          f'at z = {worst_z:.3f}, budget = {I0_LOG_BUDGET:.1e}')
    return worst <= I0_LOG_BUDGET


def main():
    cases = list(ref.CASES)
    rng = random.Random(20261127)
    for _ in range(200):
        cases.append((
            rng.uniform(1.3, 2.1), rng.uniform(0.0, 0.6),
            rng.uniform(0.004, 0.03), rng.uniform(0.004, 0.01),
            rng.uniform(0.01, 0.09), rng.uniform(0.05, 0.35),
            rng.uniform(-0.2, 0.2), rng.uniform(-0.8, 0.8),
            rng.uniform(-0.6, 0.6), rng.uniform(-0.9, 0.9),
            rng.uniform(-0.5, 0.5), rng.uniform(-1.5, 1.5)))
    worst = 0.0
    worst_case = None
    errors = []
    for case in cases:
        err = abs(fast_response(case) - ref.response(*case))
        errors.append(err)
        if err > worst:
            worst = err
            worst_case = case
    errors.sort()
    median = errors[len(errors) // 2]
    p95 = errors[int(0.95 * (len(errors) - 1))]
    t0 = time.perf_counter()
    for case in cases:
        ref.response(*case)
    t_exact = time.perf_counter() - t0
    t0 = time.perf_counter()
    for case in cases:
        fast_response(case)
    t_fast = time.perf_counter() - t0
    print(f'hair fast kernel: {len(cases)} cases, worst |error| = {worst:.6e}, '
          f'median = {median:.6e}, p95 = {p95:.6e}, budget = {BUDGET:.6e}')
    print(f'hair fast kernel timing: exact {t_exact:.4f}s, fast {t_fast:.4f}s, '
          f'speedup {t_exact / max(t_fast, 1e-9):.2f}x')

    # Energy contract: the fast attenuation factors must stay within budget of 1.
    frames = [make_frame(c) for c in cases]
    worst_sum = 0.0
    for fr in frames:
        f = ref.fresnel(fr['eta'], fr['cto'] * fr['co'])
        t = fast_exp_neg(fr['sigma'] * (2 * fr['cot'] / fr['ctt']))
        one_f = 1 - f
        factors = [f, one_f ** 2 * t, one_f ** 2 * f * t ** 2,
                   one_f ** 2 * f ** 2 * t ** 3 / (1 - f * t)]
        worst_sum = max(worst_sum, sum(factors))
    print(f'hair fast energy: worst attenuation sum {worst_sum:.6f}, '
          f'contract bound {1 + BUDGET:.6f}')
    i0_ok = check_log_i0_asymptotic()

    frames = [make_frame(c) for c in cases]
    t0 = time.perf_counter()
    for fr in frames:
        response_from_frame(fr, False)
    t_exact_f = time.perf_counter() - t0
    t0 = time.perf_counter()
    for fr in frames:
        response_from_frame(fr, True)
    t_fast_f = time.perf_counter() - t0
    print(f'hair fast kernel (precomputed frame): exact {t_exact_f:.4f}s, '
          f'fast {t_fast_f:.4f}s, speedup '
          f'{t_exact_f / max(t_fast_f, 1e-9):.2f}x')
    print(f'worst case: {worst_case}')
    return 0 if worst <= BUDGET and worst_sum <= 1 + BUDGET and i0_ok else 1


if __name__ == '__main__':
    sys.exit(main())
