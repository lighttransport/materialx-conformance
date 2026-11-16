#!/usr/bin/env python3
"""Recover a whole-square UVP1 partition from exact global-integral L records.

Widths and cached values are ignored. The native --recheck command must check
all geometry and leaf bounds again; this file grants no certification.
"""
import argparse
from fractions import Fraction
from pathlib import Path


def partition(rectangles, domain):
    if len(rectangles) == 1:
        if rectangles[0] != domain:
            raise ValueError('leaf does not cover its assigned rectangle')
        return ['L']
    for axis in (0, 1):
        start = 2 * axis
        cuts = sorted({q for r in rectangles for q in r[start:start + 2]
                       if domain[start] < q < domain[start + 1]})
        for q in cuts:
            left = [r for r in rectangles if r[start + 1] <= q]
            right = [r for r in rectangles if q <= r[start]]
            if not left or not right or len(left) + len(right) != len(rectangles):
                continue
            ld, rd = list(domain), list(domain)
            ld[start + 1], rd[start] = q, q
            return (['U' if axis == 0 else 'V', str(q.numerator), str(q.denominator)]
                    + partition(left, tuple(ld)) + partition(right, tuple(rd)))
    raise ValueError('rectangles do not form a complete recursive partition')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    rectangles = []
    for line in args.profile.read_text().splitlines():
        if not line.startswith('L '):
            continue
        values = list(map(int, line.split()[1:]))
        if len(values) != 12:
            raise ValueError('malformed exact leaf record')
        rectangle = tuple(Fraction(values[i], values[i + 1]) for i in range(0, 8, 2))
        a, b, c, d = rectangle
        if not (0 <= a < b <= 1 and 0 <= c < d <= 1):
            raise ValueError('invalid whole-square rectangle')
        rectangles.append(rectangle)
    if not rectangles or len(set(rectangles)) != len(rectangles):
        raise ValueError('missing or duplicate leaf rectangles')
    if sum((b-a)*(d-c) for a, b, c, d in rectangles) != 1:
        raise ValueError('leaf areas do not total one')
    tokens = partition(rectangles, (Fraction(0), Fraction(1), Fraction(0), Fraction(1)))
    args.output.write_text(' '.join(['UVP1'] + tokens) + '\n')
    print(f'Wrote {len(rectangles)} untrusted leaves; native --recheck is required')


if __name__ == '__main__':
    main()
