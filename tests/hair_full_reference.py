#!/usr/bin/env python3
"""Compare the Lean Float BCSDF transcription with an independent Python one.

The Lean executable `mtlxspec-hair-reference` evaluates the four-lobe hair
response with Float arithmetic and prints values scaled by 1e6.  This script
recomputes the same denotation from the MaterialX PBRSpec / Blender Cycles
formulas and checks the three cases agree within a small rounding tolerance.
"""
import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / 'verif/lean'
PI = math.pi
TOL = 3  # units of 1e-6


def i0(x, n=40):
    a = x * x / 4
    term = 1.0
    acc = 1.0
    for k in range(n):
        term *= a / ((k + 1) ** 2)
        acc += term
    return acc


def logistic_cdf(x, s):
    return 1 / (1 + math.exp(-x / s))


def trim(s):
    return logistic_cdf(PI, s) - logistic_cdf(-PI, s)


def fresnel(eta, c):
    if eta * eta + c * c < 1:
        return 1.0
    g = math.sqrt(eta * eta + c * c - 1)
    return (0.5 * ((g - c) / (g + c)) ** 2 *
            (1 + ((c * (g + c) - 1) / (c * (g - c) + 1)) ** 2))


def mp(v, si, ci, so, co):
    return math.exp(-(si * so) / v) * i0(ci * co / v) / (2 * v * math.sinh(1 / v))


def response(eta, sigma, vR, vTT, vTRT, s, alpha, ti, to, go, gt, x):
    co = math.cos(go)
    cot = math.cos(gt)
    so = math.sin(to)
    cto = math.cos(to)
    theta_t = math.sin(so / eta)
    ctt = math.sqrt(1 - theta_t * theta_t)
    f = fresnel(eta, cto * co)
    t = math.exp(-sigma * (2 * cot / ctt))
    one_f = 1 - f
    a = [f, one_f ** 2 * t, one_f ** 2 * f * t ** 2,
         one_f ** 2 * f ** 2 * t ** 3 / (1 - f * t)]
    vs = [vR, vTT, vTRT, vTRT]
    shifted = [ti + 2 * alpha, ti - alpha, ti - 4 * alpha, ti]
    m = [mp(v, math.sin(t), math.cos(t), so, cto)
         for v, t in zip(vs, shifted)]
    sp = s * math.sqrt(PI / 8)
    e = math.exp(-x / sp)
    n = e / (sp * (1 + e) ** 2) / trim(sp)
    n_uniform = 1 / (2 * PI)
    return sum(ai * mi * ni for ai, mi, ni in zip(a, m, [n, n, n, n_uniform]))


CASES = [
    (1.55, 0.1, 0.0065, 0.0016, 0.026, 0.1, 0.0, 0.3, 0.2, 0.4, 0.25, 0.3),
    (1.5, 0.0, 0.01, 0.0025, 0.04, 0.2, 0.1, 0.5, 0.1, 0.2, 0.15, 0.0),
    (2.0, 0.5, 0.02, 0.005, 0.08, 0.3, -0.1, 0.8, 0.4, 0.6, 0.35, 0.5),
    (1.4, 0.2, 0.01, 0.003, 0.05, 0.15, 0.2, 0.6, 0.3, -0.5, 0.2, -0.7),
    (1.9, 0.0, 0.005, 0.005, 0.02, 0.25, -0.15, -0.4, 0.5, 0.8, 0.4, 1.2),
]


def main():
    lake = shutil.which('lake') or os.path.expanduser('~/.elan/bin/lake')
    out = subprocess.run([lake, 'exe', 'mtlxspec-hair-reference'],
                         cwd=LEAN_DIR, text=True, capture_output=True)
    if out.returncode != 0:
        print(out.stderr[-2000:])
        return 1
    got = {}
    for line in out.stdout.splitlines():
        m = re.match(r'case(\d+)\s+(-?\d+)$', line.strip())
        if m:
            got[int(m.group(1))] = int(m.group(2))
    bad = []
    for idx, case in enumerate(CASES, 1):
        expected = round(response(*case) * 1_000_000)
        actual = got.get(idx)
        if actual is None or abs(actual - expected) > TOL:
            bad.append(f'case{idx}: Lean {actual}, reference {expected}')
    print(f'hair full BCSDF parity: {len(CASES) - len(bad)}/{len(CASES)} cases match')
    for line in bad:
        print('  ' + line)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
