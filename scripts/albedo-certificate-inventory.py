#!/usr/bin/env python3
"""Exact installed-cell inventory; proof modules are validated by the Lean build.

This script checks inventory/data/import drift. It does not replace kernel proof
checking or infer physical bounds from source text.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re


def inventory(root):
    lean = root / 'verif/lean'
    source = (lean / 'MtlxSpec/AlbedoTableData.lean').read_bytes()
    text = source.decode()
    rows = {}
    for e, j, values in re.findall(r'def row_(\d+)_(\d+) : List Nat := \[([^\]]*)\]', text):
        values = [int(value.strip()) for value in values.split(',')]
        assert len(values) == 64
        rows[int(e), int(j)] = values
    assert set(rows) == {(e, j) for e in range(4) for j in range(64)}
    centers_line = re.search(r'def etaCentres : List \(Nat × Nat\) := \[([^\]]*)\]', text)[1]
    centers = [Fraction(int(n), 2**int(k)) for n, k in re.findall(r'\((\d+), (\d+)\)', centers_line)]
    halfwidth = Fraction(int(re.search(r'def halfwidthNum : Nat := (\d+)', text)[1]),
                         2**int(re.search(r'def halfwidthExp : Nat := (\d+)', text)[1]))
    imported = set(re.findall(r'^import (\S+)$', (lean / 'MtlxSpec.lean').read_text(), re.MULTILINE))
    proofs = {}
    proof_modules = []
    regions = []
    for path in sorted((lean / 'MtlxSpec/AlbedoCertificates').glob('*.lean')):
        module = '.'.join(path.relative_to(lean).with_suffix('').parts)
        assert module in imported, ('certificate missing root import', module)
        proof_modules.append(module)
        content = path.read_text()
        cells = re.findall(r'theorem installed_cell_bound : InstalledVisibleAlbedoCellBound (\d+) (\d+) (\d+) :=', content)
        rectangle = re.findall(r'theorem installed_region_bound : InstalledVisibleAlbedoRegionBound (\d+) (\d+) (\d+) (\d+) (\d+) :=', content)
        assert len(cells)+len(rectangle) == 1, ('unrecognized certificate declaration', module)
        if cells:
            covered = [tuple(map(int, cells[0]))]
        else:
            e,j0,j1,i0,i1 = map(int,rectangle[0])
            assert 0 <= e < 4 and 0 < j0 < j1 <= 64 and 0 < i0 < i1 <= 64
            covered = [(e,j,i) for j in range(j0,j1) for i in range(i0,i1)]
            regions.append({'proof_module':module,'eta':e,'alpha':[j0,j1],'mu':[i0,i1],
                            'upper_indices':'exclusive'})
        for cell in covered:
            assert 0 <= cell[0] < 4 and 0 <= cell[1] < 64 and 0 <= cell[2] < 64
            proofs.setdefault(cell,[]).append(module)
    useful = []
    for e in range(4):
        for j in range(64):
            for i, numerator in enumerate(rows[e, j]):
                upper = Fraction(numerator, 2**149)
                assert Fraction(1, 2) <= upper <= 1
                modules = proofs.pop((e,j,i), [])
                if upper < 1:
                    assert i > 0 and j > 0
                    useful.append({'cell': [e, j, i], 'upper': [upper.numerator, upper.denominator],
                                   'proof_module': modules[0] if modules else None, 'proof_modules': modules})
    assert not proofs, ('proof does not bind a useful installed entry', proofs)
    rational = lambda q: [q.numerator, q.denominator]
    return {
        'schema': 'installed-albedo-certificate-inventory-v2',
        'table_data_sha256': hashlib.sha256(source).hexdigest(),
        'grid': {'mu_cells': 64, 'alpha_cells': 64,
                 'closed_cell_domain': 'mu in [i/64,(i+1)/64], alpha in [j/64,(j+1)/64]'},
        'eta_closed_slabs': [[rational(center-halfwidth), rational(center+halfwidth)] for center in centers],
        'proof_validation': 'Proof-module presence is metadata; lake build MtlxSpec and Audit/Axioms.lean must pass.',
        'useful_entries': useful,
        'useful_count': len(useful),
        'proof_module_count': len(proof_modules),
        'certified_cell_count': sum(cell['proof_module'] is not None for cell in useful),
        'regions': regions,
        'unit_entry_count': 4*64*64-len(useful),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    output = args.output or root / 'verif/lean/certificates/albedo/installed-manifest.json'
    data = inventory(root)
    # Canonical compact serialization makes finite inventory drift deterministic.
    content = json.dumps(data, separators=(',', ':'), sort_keys=True) + '\n'
    if args.check:
        assert output.read_text() == content, 'installed certificate inventory drift; regenerate'
    else:
        output.write_text(content)
    print(f"{data['certified_cell_count']}/{data['useful_count']} useful cells name {data['proof_module_count']} root-imported proof modules; "
          f"{data['unit_entry_count']} unit entries; kernel build/audit required")


if __name__ == '__main__':
    main()
