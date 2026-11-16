#!/usr/bin/env python3
"""Validate and rank exact --inspect records; this report grants no certification."""
import argparse
from fractions import Fraction as Q
from pathlib import Path


def fractions(tokens, count):
    if len(tokens) != count * 2:
        raise ValueError('malformed rational record')
    return tuple(Q(int(tokens[i]), int(tokens[i + 1])) for i in range(0, len(tokens), 2))


def report(text, top=12):
    leaves, details, summary = {}, {}, None
    for line in text.splitlines():
        fields = line.split()
        if not fields:
            continue
        tag, tokens = fields[0], fields[1:]
        if tag == 'L':
            values = fractions(tokens, 6)
            key = values[:4]
            if key in leaves:
                raise ValueError('duplicate leaf')
            leaves[key] = values[4:]
        elif tag == 'E':
            if len(tokens) != 17 or tokens[-1] not in ('true', 'false'):
                raise ValueError('malformed enclosure record')
            values = fractions(tokens[:-1], 8)
            key = values[:4]
            if key in details:
                raise ValueError('duplicate enclosure')
            details[key] = (values[4:], tokens[-1] == 'true')
        elif tag == 'I':
            if summary is not None or len(tokens) != 6 or tokens[1] not in ('true', 'false'):
                raise ValueError('malformed/duplicate summary')
            summary = (int(tokens[0]), tokens[1] == 'true', *fractions(tokens[2:], 2))
    if not leaves or set(leaves) != set(details) or summary is None:
        raise ValueError('missing leaves, enclosures or summary')
    rows = []
    for key, (width, area) in leaves.items():
        a, b, c, d = key
        (lo, hi, ilo, ihi), effective = details[key]
        if not (0 <= a < b <= 1 and 0 <= c < d <= 1):
            raise ValueError('invalid rectangle')
        if area != (b-a)*(d-c) or width != ihi-ilo or lo > hi or ilo > ihi:
            raise ValueError('inconsistent leaf bounds')
        if not (area*lo <= ilo <= ihi <= area*hi):
            raise ValueError('integral escapes area-scaled range')
        if effective != (width < area*(hi-lo)):
            raise ValueError('incorrect midpoint effectiveness flag')
        rows.append((width, key, effective, lo == 0 and hi == 1))
    count, target, lower, upper = summary
    width = sum(row[0] for row in rows)
    if count != len(rows) or sum(v[1] for v in leaves.values()) != 1 or width != upper-lower:
        raise ValueError('leaf totals disagree with summary')
    if target != (width <= Q(1, 5000)):
        raise ValueError('incorrect target flag')
    # Also validate geometric coverage, rather than relying only on total area.
    import runpy
    partition = runpy.run_path(str(Path(__file__).with_name('vndf-profile-partition.py')))['partition']
    partition(list(leaves), (Q(0), Q(1), Q(0), Q(1)))
    print(f'leaves={count} width={width} decimal={float(width):.12g} targetMet={target}')
    for name, predicate in [('midpoint-effective', lambda r: r[2]),
                            ('range-limited', lambda r: not r[2]),
                            ('full-unit-range', lambda r: r[3])]:
        group = [r for r in rows if predicate(r)]
        subtotal = sum((r[0] for r in group), Q(0))
        print(f'{name}: cells={len(group)} width={subtotal} decimal={float(subtotal):.12g}')
    for rank, (w, key, effective, full) in enumerate(sorted(rows, reverse=True)[:top], 1):
        print(f'{rank}: uv={key} width={w} decimal={float(w):.12g} midpoint={effective} full_range={full}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--top', type=int, default=12)
    args = parser.parse_args()
    report(args.input.read_text(), args.top)


if __name__ == '__main__':
    main()
