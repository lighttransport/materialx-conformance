#!/usr/bin/env python3
"""Exact installed-cell inventory of the albedo table (data drift check).

Every useful cell is certified by the Rocq table run (`scripts/certify-albedo-table.py`), and Lean
turns the certificates into `UsefulInstalledAlbedoCertificates` through
`usefulCertificates_of_rocq` (`MtlxSpec/AlbedoRocqTable.lean`). The legacy Lean kernel
certificate cells (`MtlxSpec/AlbedoCertificates/`, generated, opt-in) are not part of the
inventory. This script does not replace the Rocq run, the Lean build or the axiom audit.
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
    useful = []
    for e in range(4):
        for j in range(64):
            for i, numerator in enumerate(rows[e, j]):
                upper = Fraction(numerator, 2**149)
                assert Fraction(1, 2) <= upper <= 1
                if upper < 1:
                    assert i > 0 and j > 0
                    useful.append({'cell': [e, j, i], 'upper': [upper.numerator, upper.denominator]})
    rational = lambda q: [q.numerator, q.denominator]
    return {
        'schema': 'installed-albedo-certificate-inventory-v3',
        'table_data_sha256': hashlib.sha256(source).hexdigest(),
        'grid': {'mu_cells': 64, 'alpha_cells': 64,
                 'closed_cell_domain': 'mu in [i/64,(i+1)/64], alpha in [j/64,(j+1)/64]'},
        'eta_closed_slabs': [[rational(center-halfwidth), rational(center+halfwidth)] for center in centers],
        'proof_route': 'Rocq: scripts/certify-albedo-table.py certifies every useful entry (codeCert or paramCert); '
                       'Lean: usefulCertificates_of_rocq (MtlxSpec/AlbedoRocqTable.lean); scripts/verify-all.sh runs both.',
        'useful_entries': useful,
        'useful_count': len(useful),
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
    print(f"{data['useful_count']} useful cells, {data['unit_entry_count']} unit entries; "
          f"certified by the Rocq table run (scripts/verify-all.sh)")


if __name__ == '__main__':
    main()
