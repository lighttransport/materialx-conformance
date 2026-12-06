#!/usr/bin/env python3
"""Independent structural audit of the generated cap-sliver certificate.

The Lean kernel is the trust anchor: every emitted chunk equation is replayed with
`decide +kernel`. This audit catches *generator* drift that the kernel would not
notice — e.g. a stale tree file, a missing or duplicated chunk, a chunk written for
a different rectangle, or an aggregate that assembles a different number of nodes.

No Lean process is needed, so this runs in well under a second.
"""
import argparse
import importlib.util
import re
from fractions import Fraction
from pathlib import Path

BOUND = Fraction(27881965625, 70368744177664)
RESERVE = (Fraction(2071575, 4194304), Fraction(2126821, 4194304),
           Fraction(32545057, 33554432))
LEAF = 'capSecondJetLeaf'
RAT = re.compile(r'\((-?\d+) : Rat\)(?:\s*/\s*(\d+))?')


def load_generator(root):
    path = root / 'scripts/lobe-error/gen_cap_sliver_cert.py'
    spec = importlib.util.spec_from_file_location('gen_cap_sliver_cert', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def rat_strings(text):
    out = []
    for match in RAT.finditer(text):
        num = int(match.group(1))
        den = int(match.group(2)) if match.group(2) else 1
        out.append(Fraction(num, den))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True, help='repository root')
    args = parser.parse_args()
    root = args.root.resolve()
    lean = root / 'verif/lean'
    tree_file = lean / 'certificates/cap-sliver/tree-depth24.txt'
    data = lean / 'MtlxSpec/Extension/CapSliverCertData'
    aggregate = lean / 'MtlxSpec/Extension/CapSliverCertData.lean'

    gen = load_generator(root)
    tree = gen.parse([line for line in tree_file.read_text().splitlines() if line.strip()])
    counts, areas = gen.leaf_stats(tree)
    assert counts.get('U', 0) == 0, f'unresolved leaves remain: {counts}'
    assert counts.get('R', 0) == 1, f'expected exactly one reserve leaf: {counts}'
    assert tree.out[1][1] == BOUND, f'tree mass {tree.out[1][1]} != {BOUND}'
    assert areas.get('R') == BOUND, f'reserve area {areas.get("R")} != {BOUND}'

    def walk(n):
        if n.kind in ('u', 'v'):
            yield from walk(n.l)
            yield from walk(n.r)
        else:
            yield n

    def all_nodes(n):
        yield n
        if n.kind in ('u', 'v'):
            yield from all_nodes(n.l)
            yield from all_nodes(n.r)

    leaves = list(walk(tree))
    reserve = [n for n in leaves if n.kind == 'R']
    assert len(reserve) == 1
    rect = reserve[0].rect
    assert rect == (RESERVE[0], RESERVE[1], RESERVE[2], Fraction(1)), rect

    chunks = sorted(data.glob('Chunk*.lean'))
    assert len(chunks) == tree.leaves, f'{len(chunks)} chunk files for {tree.leaves} leaves'
    for i, leaf in enumerate(leaves):
        path = data / f'Chunk{i:03d}.lean'
        assert path.exists(), f'missing {path.name}'
        text = path.read_text()
        assert LEAF in text, f'{path.name} does not replay {LEAF}'
        assert 'decide +kernel' in text, f'{path.name} is not kernel checked'
        theorem = text.split('theorem ', 1)[1]
        first_four = rat_strings(theorem)[:4]
        assert first_four == list(leaf.rect), (path.name, first_four, leaf.rect)
        if leaf.kind == 'G':
            expected = 'some ⟨⟨(0 : Rat), (0 : Rat)⟩, ⟨(0 : Rat), (0 : Rat)⟩⟩'
        else:
            expected = (f'some ⟨⟨(0 : Rat), (1 : Rat)⟩, ⟨(0 : Rat), '
                        f'(({BOUND.numerator} : Rat) / {BOUND.denominator})⟩⟩')
        assert expected in theorem, (path.name, expected)

    body = aggregate.read_text()
    splits = sum(1 for n in all_nodes(tree) if n.kind in ('u', 'v'))
    nodes = len(re.findall(r'theorem node\d+_check\b', body))
    assert nodes == splits, f'{nodes} node lemmas for {splits} splits'
    assert f'({BOUND.numerator} : Rat) / {BOUND.denominator}' in body, 'aggregate bound drifted'
    assert 'theorem capSliver_mass_le' in body, 'aggregate lacks the mass theorem'
    module = '.'.join(data.relative_to(lean).with_suffix('').parts)
    assert f'import {module}.Chunk' in body[:2000], 'missing chunk imports'

    eps = Fraction(1, 2 ** 24)
    lhs = eps * (1 - Fraction(3, 2000)) + (1 + eps) * (
        Fraction(1101, 1000000) + (1 + eps) * BOUND)
    slack = Fraction(3, 2000) - lhs
    assert slack > 0, f'cap-sliver mass no longer fits the energy budget: {slack}'

    print(f'cap-sliver certificate audit: {tree.leaves} leaves ({counts}), '
          f'{splits} split lemmas, mass {BOUND} ≈ {float(BOUND):.6g}, '
          f'budget slack ≈ {float(slack):.3g}')


if __name__ == '__main__':
    main()
