#!/usr/bin/env python3
"""Convert a generated cached albedo cell to indexed witnesses (MtlxSpec.AlbedoIndexedWitness).

Untrusted source rewriting only. Every witness of one kind has one of a few node sequences
(shapes). Each shape becomes one program (`List IOp`, children by offset) defined once in
the cell's base module, with its well-formedness and output positions decided by the kernel
there. A leaf keeps only its bounds (integer numerators over 2^61, as in
dyadic-albedo-certificate.py, packed into one literal) and is checked by `fastIsoLeaf`/`fastAnisoLeaf`, whose
soundness lemmas make it a `ValidatedAlbedoLeaf` of the unchanged cached certificate. A leaf
whose bounds do not convert exactly keeps its rational form.

Usage: indexed-albedo-certificate.py IN.lean OUT.lean
"""
import importlib.util
from pathlib import Path
import re
import sys


def _dyadic_module():
    path = Path(__file__).resolve().parent / 'dyadic-albedo-certificate.py'
    spec = importlib.util.spec_from_file_location('dyadic_albedo_certificate', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


DY = _dyadic_module()
RAT = DY.RAT
NODE = re.compile(r'^(?:private )?noncomputable def (node\d+) : Expr := (.*)$', re.M)
LEAF = re.compile(r'^private noncomputable def leaf(\d+)Half : RationalExpressionWitness := \[.*?'
                  r'^private noncomputable def checkedLeaf\1 : .*?$\n', re.M | re.S)
WITNESS = re.compile(r'^private noncomputable def leaf\d+(Half|F|R|T) : RationalExpressionWitness := \[(.*?)\n\]',
                     re.M | re.S)
TARGET = {'F': 'fresnelT', ('R', True): 'isoR', ('T', True): 'isoT',
          ('R', False): 'anisoR', ('T', False): 'anisoT'}


def program(names, nodes):
    pos, ops = {}, []
    for p, n in enumerate(names):
        t = nodes[n].split()
        k, a = t[0][1:], t[1:]
        off = lambda x: str(p - 1 - pos[x])
        if k == 'var':
            ops.append(f'.var {a[0]}')
        elif k == 'lit':
            ops.append(f'.lit {a[0]}')
        elif k in ('neg', 'inv', 'sqrt'):
            ops.append(f'.{k} {off(a[0])}')
        elif k == 'mul' and a[0] == a[1]:
            ops.append(f'.sq {off(a[0])}')
        elif k in ('add', 'sub', 'mul'):
            ops.append(f'.{k} {off(a[0])} {off(a[1])}')
        elif k == 'divide':
            ops.append(f'.div {off(a[0])} {off(a[1])}')
        elif k == 'ifLE0':
            c, x, y = a
            if y == c and nodes.get(x, '').strip() == '.lit 0':
                ops.append(f'.nonneg {off(c)}')
            elif x in pos and y in pos:
                ops.append(f'.sel {off(c)} {off(x)} {off(y)}')
            elif x in pos:
                ops.append(f'.selA {off(c)} {off(x)} {y}')
            elif y in pos:
                ops.append(f'.selB {off(c)} {x} {off(y)}')
            else:
                raise ValueError(f'ifLE0 without a checked branch: {n}')
        else:
            raise ValueError(f'unsupported node {n}: {nodes[n]}')
        pos[n] = p
    return tuple(ops)


BASE = 1 << 96


def pack(pairs_text):
    """One natural literal holding every bound of a witness (see `unpackBounds`)."""
    values = []
    for lo, hi in re.findall(r'⟨(\(Int\.\w+ \(nat_lit \d+\)\)),(\(Int\.\w+ \(nat_lit \d+\)\))⟩', pairs_text):
        values += [lo, hi]
    n = 0
    for text in reversed(values):
        m = re.match(r'\(Int\.(ofNat|negSucc) \(nat_lit (\d+)\)\)', text)
        x = int(m.group(2)) if m.group(1) == 'ofNat' else -int(m.group(2)) - 1
        z = 2 * x if x >= 0 else -2 * x - 1
        if z >= BASE:
            raise ValueError(f'bound does not fit a packed slot: {x}')
        n = n * BASE + z
    return f'unpackBounds {len(values) // 2} (nat_lit {n})'


def raw(text):
    return RAT.sub(DY.raw_rat, text)


def convert(src):
    nodes = dict(NODE.findall(src))
    shapes = {}          # (kind, target, program) -> name
    counters = {}

    def shape(kind, target, prog):
        key = (kind, target, prog)
        if key not in shapes:
            counters[kind] = counters.get(kind, 0)
            shapes[key] = f'shape{kind}{counters[kind]}'
            counters[kind] += 1
        return shapes[key]

    def leaf(m):
        block = m.group(0)
        n = m.group(1)
        rect = re.search(r'_accepted : numericalAlbedoLeaf params (\w+) \(some leaf\d+\) '
                         r'(\(\(-?\d+ : Rat\) / \d+\)) (\(\(-?\d+ : Rat\) / \d+\)) '
                         r'(\(\(-?\d+ : Rat\) / \d+\)) \(\((-?\d+) : Rat\) / (\d+)\) = some', block)
        isotropic = rect.group(1) == 'true'
        d_num, d_den = int(rect.group(5)), int(rect.group(6))
        iso_branch = isotropic and d_num < d_den
        try:
            parts = []
            for kind, body in WITNESS.findall(block):
                entries = re.findall(r'\((node\d+),(⟨.*?⟩)\)', body)
                prog = program([e[0] for e in entries], nodes)
                bounds = pack(', '.join(DY.PAIR.sub(DY.dyadic_pair, b) for _, b in entries))
                if kind == 'Half':
                    parts.append(f'private noncomputable def leaf{n}Half : IHalf := '
                                 f'⟨{shape("Half", None, prog)}, {bounds}⟩\n')
                else:
                    target = TARGET['F'] if kind == 'F' else TARGET[(kind, iso_branch)]
                    parts.append(f'private noncomputable def leaf{n}{kind} : IWit {target} := '
                                 f'⟨{shape(kind, target, prog)}, {bounds}⟩\n')
        except ValueError:
            return block  # keep the rational leaf
        r, t = ('isoR', 'isoT') if iso_branch else ('anisoR', 'anisoT')
        rest = block[block.index(f'private noncomputable def leaf{n} : RationalAlbedoRangeWitness'):]
        rest = rest.replace(f'leaf{n} : RationalAlbedoRangeWitness', f'leaf{n} : IndexedAlbedoWitness {r} {t}')
        rest = rest.replace(f'half := fun _ => leaf{n}Half', f'half := leaf{n}Half')
        if iso_branch:
            rest = rest.replace(f'numericalAlbedoLeaf params true (some leaf{n})', f'fastIsoLeaf params leaf{n}')
        else:
            rest = re.sub(rf'numericalAlbedoLeaf params (\w+) \(some leaf{n}\)',
                          rf'fastAnisoLeaf params \1 leaf{n}', rest)
        ctor = 'ofIndexedIso' if iso_branch else 'ofIndexedAniso'
        rest = re.sub(rf':= ⟨leaf{n},(.*),(leaf{n}Bounds),(leaf{n}_accepted)⟩',
                      lambda mm: f':= .{ctor} leaf{n} ' + raw(mm.group(1)).replace('),(', ') (')
                      + f' {mm.group(2)} {mm.group(3)}', rest)
        return ''.join(parts) + raw(rest)

    first = LEAF.search(src)
    body = LEAF.sub(leaf, src)
    defs = []
    for (kind, target, prog), name in shapes.items():
        ops = '[' + ', '.join(prog) + ']'
        if kind == 'Half':
            defs.append(f'noncomputable def {name} : IHalfShape := ⟨{ops}, ![2, 1, 0], by decide +kernel⟩\n')
        else:
            defs.append(f'noncomputable def {name} : IShape {target} := ⟨{ops}, 0, by decide +kernel⟩\n')
    at = first.start() if first else len(body)  # text before the first leaf is unchanged
    body = body[:at] + ''.join(defs) + body[at:]
    # Linters re-walk the generated syntax in the interpreter (about 0.15 s per leaf).
    body = body.replace('set_option maxHeartbeats 0\n',
                        'set_option maxHeartbeats 0\nset_option linter.all false\n'
                        'set_option linter.unreachableTactic false\nset_option linter.unusedTactic false\n', 1)
    return 'import MtlxSpec.AlbedoIndexedWitness\n' + body


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    Path(sys.argv[2]).write_text(convert(Path(sys.argv[1]).read_text()))


if __name__ == '__main__':
    main()
