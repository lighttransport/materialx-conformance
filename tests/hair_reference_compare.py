#!/usr/bin/env python3
"""Independently recompute the reference constants used by HairSpec/Test.lean.

The Lean runtime checks embed numeric literals transcribed from the shipped
MaterialX GLSL and Blender/Cycles sources.  This script recomputes those
constants from the same source formulas and asserts that the named Lean check
still carries the expected value.  It is a drift gate, not a renderer test.
"""
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEST = ROOT / 'verif/lean/HairSpec/Test.lean'


def fresnel(eta, c):
    if eta * eta + c * c < 1:
        return 1.0
    g = math.sqrt(eta * eta + c * c - 1)
    return (0.5 * ((g - c) / (g + c)) ** 2 *
            (1 + ((c * (g + c) - 1) / (c * (g - c) + 1)) ** 2))


def variance(l):
    return (0.726 * l + 0.812 * l * l + 3.7 * l ** 20) ** 2


def azimuth(a):
    return 0.265 * a + 1.194 * a * a + 5.372 * a ** 22


def bfac(beta):
    return (5.969 - 0.215 * beta + 2.532 * beta ** 2 -
            10.73 * beta ** 3 + 5.574 * beta ** 4 + 0.245 * beta ** 5)


def bessel_i0(x, n=30):
    a = x * x / 4
    term = 1.0
    acc = 1.0
    for k in range(n):
        term *= a / ((k + 1) ** 2)
        acc += term
    return acc


def melanin(concentration, redness, eumelanin, pheomelanin):
    m = -math.log(max(1 - concentration, 0.0001))
    return max(m * (1 - redness) * (-math.log(eumelanin)) +
               m * redness * (-math.log(pheomelanin)), 0)


EXPECTED = {
    'variance fit': variance(0.1),
    'azimuth scale fit': azimuth(0.2),
    'logistic scale sqrt(pi/8)': azimuth(0.2) * math.sqrt(math.pi / 8),
    'roughness polynomial': bfac(0.2),
    'absorption from color': (math.log(0.5) / bfac(0.2)) ** 2,
    'melanin amount': -math.log(1 - 0.25),
    'absorption from melanin': melanin(0.25, 0.5, 0.657704, 0.829444),
    'TT attenuation': (1 - 0.04) ** 2 * 0.9,
    'TRT attenuation': (1 - 0.04) ** 2 * 0.04 * 0.9 ** 2,
    'TRRT+ attenuation': ((1 - 0.04) ** 2 * 0.04 ** 2 * 0.9 ** 3 /
                           (1 - 0.04 * 0.9)),
    'Fresnel eta1.55 c0.7': fresnel(1.55, 0.7),
    'Fresnel eta1.5 c0.1': fresnel(1.5, 0.1),
    'Fresnel eta2 c0.9': fresnel(2.0, 0.9),
    'Fresnel grazing': fresnel(1.55, 0.0),
    'I0(1)': bessel_i0(1.0),
    'I0(2)': bessel_i0(2.0),
    'I0 asymptotic z5 rel': abs(
        math.exp(5 - 0.5 * math.log(2 * math.pi * 5) + 1 / 40 + 1 / 400) -
        bessel_i0(5)) / bessel_i0(5),
    'I0 asymptotic z10 rel': abs(
        math.exp(10 - 0.5 * math.log(2 * math.pi * 10) + 1 / 80 + 1 / 1600) -
        bessel_i0(10)) / bessel_i0(10),
    'I0 asymptotic z20 rel': abs(
        math.exp(20 - 0.5 * math.log(2 * math.pi * 20) + 1 / 160 + 1 / 6400) -
        bessel_i0(20)) / bessel_i0(20),
    'fast mp TRT case1': 0.023143572915177546,
    'fast mp TRT case2': 1.2242508786409738,
    'fast mp TRRT case3': 0.0006185842967386465,
    'fast mp small-lobe case1': 6.095029162265495e-33,
    'fast response case1': 9.232657682108819e-05,
    'exact response case1': 9.229287651275469e-05,
    'fast response case3': 6.334155060026315e-08,
    'fast response case4': 0.0001307557446182976,
    'fast response case5': 0.0051157723988820404,
}


def main():
    text = TEST.read_text()
    lines = text.splitlines()
    bad = []
    for name, expected in EXPECTED.items():
        matches = [line for line in lines if f'close "{name}"' in line]
        if len(matches) != 1:
            bad.append(f'{name}: expected exactly one Lean check, found {len(matches)}')
            continue
        numbers = [float(x) for x in re.findall(r'-?\d+\.\d+', matches[0])]
        if not any(abs(n - expected) <= 1e-6 for n in numbers):
            bad.append(f'{name}: reference {expected:.9f} not found in Lean check')
    print(f'hair reference constants: {len(EXPECTED) - len(bad)}/{len(EXPECTED)} matched')
    for line in bad:
        print('  ' + line)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
