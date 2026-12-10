#!/usr/bin/env python3
"""Raise entries of an installed cert_albedo_table.h to bounds the certificates reach.

Input: a JSON object {"e,j,i": bound, ...} (bounds as decimal strings or numbers) produced by
`certify-albedo-table.py --raise`. Each named entry becomes the smallest binary32 at or above
the bound; an entry is never lowered, and a bound at or above 1 makes the entry 1.0f (the
header's "uncertified, no compensation" marker). The header is rewritten in place; the other
literals are kept byte for byte.

Usage: raise-albedo-table.py raises.json header.h [header.h ...]
Afterwards regenerate verif/lean/MtlxSpec/AlbedoTableData.lean (gen-albedo-table-lean.py) and
the manifest (albedo-certificate-inventory.py --output).
"""
import json
import re
import struct
import sys
from fractions import Fraction


def f32_bits(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]


def f32_of_bits(b):
    return struct.unpack('<f', struct.pack('<I', b))[0]


def f32_up(q):
    """The smallest binary32 >= q (q a positive Fraction below 1)."""
    f = f32_of_bits(f32_bits(float(q)))  # round to nearest
    while Fraction(f) < q:
        f = f32_of_bits(f32_bits(f) + 1)
    while True:
        g = f32_of_bits(f32_bits(f) - 1)
        if Fraction(g) >= q:
            f = g
        else:
            return f


def literal(f):
    return '1.0f' if f >= 1 else f'{f:.9e}f'


def main():
    raises = {tuple(map(int, k.split(','))): Fraction(str(v)) for k, v in json.load(open(sys.argv[1])).items()}
    for path in sys.argv[2:]:
        text = open(path).read()
        start = text.index('cert_albedo_upper_tab')
        body = text[start:]
        lit = re.compile(r'([0-9][0-9.eE+-]*)f')
        out, pos, k = [], 0, 0
        changed = lowered = 0
        for m in lit.finditer(body):
            e, rest = divmod(k, 64 * 64)
            j, i = divmod(rest, 64)
            k += 1
            if (e, j, i) not in raises:
                continue
            old = Fraction(m.group(1))
            new = 1.0 if raises[(e, j, i)] >= 1 else f32_up(raises[(e, j, i)])
            if Fraction(new) < old:
                lowered += 1
                continue
            out.append(body[pos:m.start()])
            out.append(literal(new))
            pos = m.end()
            changed += 1
        assert k == 4 * 64 * 64, k
        out.append(body[pos:])
        open(path, 'w').write(text[:start] + ''.join(out))
        print(f'{path}: {changed} entries raised; {lowered} bounds below the entry left alone')


if __name__ == '__main__':
    main()
