#!/usr/bin/env python3
"""Independent CPU regression for the proved uniform geometry/response producer.

Sampling checks implementation drift; the Lean soundness theorems establish
whole-box coverage. This smoke does not certify an installed table cell.
"""
import argparse
from fractions import Fraction
import itertools
import math
import subprocess


def normalize(v):
    q = math.sqrt(sum(x*x for x in v))
    return tuple(x/q for x in v)


def geometry(mu, alpha, u, v):
    view = (math.sqrt(1-mu*mu), 0., mu)
    s = normalize((alpha*view[0], 0., view[2]))
    z = (1-v)*(1+s[2])-s[2]
    radius = math.sqrt(max(0., 1-z*z))
    cap = (radius*math.cos(2*math.pi*u), radius*math.sin(2*math.pi*u), z)
    half = normalize((alpha*(cap[0]+s[0]), alpha*cap[1], max(0., cap[2]+s[2])))
    return view, half


def response(mu, alpha, eta, u, v):
    view, half = geometry(mu, alpha, u, v)
    incidence = sum(x*y for x, y in zip(view, half))
    discriminant = 1-eta*eta*(1-incidence*incidence)
    root = math.sqrt(max(0., discriminant))
    if discriminant <= 0:
        fresnel = 1.
    else:
        s = ((eta*incidence-root)/(eta*incidence+root))**2
        p = ((incidence-eta*root)/(incidence+eta*root))**2
        fresnel = (s+p)/2
    reflected = tuple(2*incidence*h-x for h, x in zip(half, view))
    transmitted = tuple((eta*incidence-root)*h-eta*x for h, x in zip(half, view))

    def mask(direction):
        x, y, z = direction
        if z <= 0:
            return 0.
        rv = math.sqrt((alpha*view[0])**2+mu*mu)
        rl = math.sqrt((alpha*x)**2+(alpha*y)**2+z*z)
        return z*(mu+rv)/(mu*rl+z*rv)

    return fresnel*mask(reflected)+(1-fresnel)*mask((transmitted[0], transmitted[1], -transmitted[2]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-checker", required=True)
    args = parser.parse_args()
    result = subprocess.run([args.lean_checker], check=True, text=True, capture_output=True, timeout=120)
    halves, interval, integral = {}, None, None
    for line in result.stdout.splitlines():
        fields = line.split()
        if fields and fields[0] == "H":
            k, a, b, c, d = map(int, fields[1:])
            halves[k] = Fraction(a, b), Fraction(c, d)
        elif fields and fields[0] in ("R", "L"):
            a, b, c, d = map(int, fields[1:])
            if fields[0] == "R":
                interval = Fraction(a, b), Fraction(c, d)
            else:
                integral = Fraction(a, b), Fraction(c, d)
    assert len(halves) == 3 and interval is not None and integral is not None, result.stdout
    assert "singular_geometry_rejected=true" in result.stdout, result.stdout
    assert 0 <= interval[0] <= interval[1] < 1, interval
    assert integral == tuple(x/Fraction(65536**2) for x in interval), (interval, integral)
    count = 0
    for mu, alpha, u, v in itertools.product((.5, .5078125, .515625), (.5, .5078125, .515625),
                                           (.15, .16, 1/6), (.25, .2578125, .265625)):
        _, half = geometry(mu, alpha, u, v)
        for k in range(3):
            assert float(halves[k][0]) <= half[k] <= float(halves[k][1]), (mu, alpha, u, v, k, half[k])
        count += 1
    for mu, alpha, eta, u, v in itertools.product((.5, .5+16*2**-24), (.5, .5+16*2**-24),
                                                 (1.5, 1.5+8*2**-23),
                                                 (1/6, 1/6+1/131072, 1/6+1/65536),
                                                 (.25, .25+1/131072, .25+1/65536)):
        value = response(mu, alpha, eta, u, v)
        assert float(interval[0]) <= value <= float(interval[1]), (mu, alpha, eta, u, v, value, interval)
        count += 1
    print(f"uniform geometry/response: {count} independent samples contained; exact leaf area passed")
    print("installed-cell integral certificates remain open")


if __name__ == "__main__":
    main()
