#!/usr/bin/env python3
"""Audit transitive axioms of the opt-in cap-sliver mass certificate.

`Audit/Axioms.lean` deliberately allows the heavyweight cap-sliver data modules to
stay out of the `MtlxSpec` umbrella, so it cannot see their constants.  This gate
loads them and rejects anything outside Lean's ordinary classical/quotient
foundations (`propext`, `Classical.choice`, `Quot.sound`).
"""
import argparse
import re
import subprocess
from pathlib import Path

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
MARKERS = ('depends on axioms:', 'does not depend on any axioms')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-dir', type=Path, required=True)
    args = parser.parse_args()
    lean = args.lean_dir.resolve()

    result = subprocess.run(
        ['lake', 'env', 'lean', str(lean / 'Audit/CapSliverAxioms.lean')],
        cwd=lean, text=True, capture_output=True, timeout=5400)
    assert result.returncode == 0, result.stdout + result.stderr

    transcript = result.stdout + result.stderr
    axioms = set()
    reported = 0
    for line in transcript.splitlines():
        if not any(marker in line for marker in MARKERS):
            continue
        reported += 1
        match = re.search(r'depends on axioms: \[(.*)\]', line)
        if match:
            axioms |= {part.strip() for part in match.group(1).split(',') if part.strip()}

    assert reported == 3, 'expected three axiom reports:\n' + transcript
    bad = axioms - ALLOWED
    assert not bad, f'disallowed axioms: {sorted(bad)}\n' + transcript
    print(f'cap-sliver certificate axioms: {sorted(axioms) or "none"}')


if __name__ == '__main__':
    main()
