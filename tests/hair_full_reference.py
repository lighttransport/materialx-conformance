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


def i0(x, n=400):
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
    (1.329513, 0.156967, 0.01186, 0.009027, 0.023355, 0.168073, 0.181081, -0.371131, -0.49615, -0.608909, -0.465857, 1.251938),
    (1.896337, 0.024493, 0.029842, 0.007896, 0.022057, 0.264067, 0.139268, -0.712622, 0.438956, 0.030117, 0.076902, 0.438117),
    (1.842488, 0.448753, 0.016332, 0.004207, 0.012506, 0.285731, 0.11444, -0.529637, 0.526281, 0.587066, -0.345215, 0.645155),
    (1.709252, 0.274688, 0.027185, 0.005698, 0.088872, 0.208045, 0.066942, 0.616459, -0.28025, 0.653717, -0.186338, -1.261061),
    (1.43463, 0.049757, 0.00464, 0.008024, 0.05797, 0.062213, -0.081303, -0.355981, -0.067391, -0.443795, -0.488011, 0.324108),
    (1.389333, 0.464347, 0.029133, 0.008681, 0.051169, 0.288189, -0.081422, -0.117779, 0.453183, -0.43765, -0.4009, -1.379039),
    (1.854157, 0.367737, 0.005084, 0.00446, 0.062503, 0.270852, 0.188935, 0.115233, -0.278562, -0.370719, -0.448121, -0.078009),
    (1.520258, 0.48368, 0.010966, 0.007554, 0.040975, 0.139831, 0.015605, -0.322273, 0.088484, -0.842858, -0.400532, -0.551628),
    (2.059366, 0.439585, 0.024323, 0.006181, 0.070435, 0.18198, -0.021318, 0.409833, 0.039753, 0.323639, -0.194012, -0.374239),
    (1.323823, 0.295503, 0.029365, 0.007117, 0.074577, 0.295877, 0.149715, 0.751223, -0.042569, -0.741057, 0.322617, -1.29955),
    (1.946158, 0.351408, 0.026578, 0.009824, 0.031711, 0.133463, 0.13209, 0.508891, 0.470108, 0.480098, 0.226647, -0.147333),
    (1.732876, 0.185346, 0.012377, 0.007101, 0.044459, 0.105204, 0.102355, 0.039948, -0.346765, 0.126613, -0.272459, -1.361968),
    (1.405206, 0.047164, 0.024618, 0.006757, 0.046998, 0.274773, -0.133444, -0.274844, 0.513941, 0.386521, 0.198855, 0.934251),
    (2.043336, 0.003129, 0.029076, 0.004334, 0.045037, 0.0569, -0.088424, -0.109078, 0.353867, 0.867618, 0.26434, -0.671059),
    (1.921849, 0.242041, 0.005105, 0.009265, 0.010133, 0.111364, 0.142011, 0.6533, 0.431371, -0.237556, 0.208873, 0.120343),
    (2.050861, 0.011675, 0.019072, 0.004749, 0.01692, 0.19404, -0.020606, 0.085364, 0.097382, -0.643211, -0.386246, 1.42308),
    (2.000582, 0.061564, 0.014102, 0.007233, 0.057348, 0.177058, -0.00963, 0.340573, -0.115275, 0.803405, 0.494, -1.220338),
    (1.488205, 0.157809, 0.00603, 0.005086, 0.074692, 0.062796, 0.047658, 0.236301, -0.277491, -0.2118, 0.102005, -0.927687),
    (1.676093, 0.360678, 0.014436, 0.008469, 0.08826, 0.241221, -0.141955, 0.170086, -0.463543, -0.049538, 0.332462, 0.354703),
    (1.673742, 0.282143, 0.021998, 0.00505, 0.01197, 0.078746, 0.038061, 0.104323, 0.374517, 0.230431, 0.235707, 0.265867),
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
        m = re.match(r'case(R?)(\d+)\s+(-?\d+)$', line.strip())
        if m:
            idx = int(m.group(2)) + (5 if m.group(1) else 0)
            got[idx] = int(m.group(3))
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
