#!/usr/bin/env python3
"""Export deterministic golden vectors for the standalone hair renderer.

The expected values come from the same denotation as
`tests/hair_full_reference.py`, which is checked against the Lean Float
oracle `mtlxspec-hair-reference` (75/75 cases).  This phase freezes the Lean
proofs: no new theorem is introduced here, only exported sample data.
"""
import json
import math
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests'))
from hair_full_reference import response  # noqa: E402

OUT = Path(__file__).resolve().parent
FIELDS = ('eta', 'sigma', 'vR', 'vTT', 'vTRT', 's', 'alpha',
          'ti', 'to', 'go', 'gt', 'x')


def samples():
    rng = random.Random(20261129)
    # Edge cases: small roughness, zero absorption, normal incidence,
    # grazing exitance, unit IOR, extreme azimuth.
    cases = [
        (1.55, 0.0, 0.004, 0.004, 0.01, 0.05, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0),
        (1.0, 0.6, 0.03, 0.01, 0.09, 0.35, -0.2, 0.8, -0.8, 0.9, -0.5, 1.5),
        (2.1, 0.3, 0.004, 0.004, 0.01, 0.05, 0.2, -0.8, 0.8, -0.9, 0.5, -1.5),
        (1.3, 0.0, 0.02, 0.008, 0.05, 0.2, 0.1, 0.3, -0.2, 0.4, 0.25, 0.3),
    ]
    # Deterministic boundary grid: near-grazing exitance/azimuth, extreme
    # roughness, unit IOR and saturated absorption.  All keep |sin(to)/eta|<1.
    for to in (-1.45, 0.0, 1.45):
        for go in (-1.5, 0.0, 1.5):
            for gt in (-1.45, 0.0, 1.45):
                cases.append((1.0 if to < 0 else 2.1,
                              0.6 if go > 0 else 0.0,
                              0.004, 0.004, 0.01, 0.05,
                              -0.2 if gt < 0 else 0.2,
                              -0.8, to, go, gt, 3.0 if go > 0 else -3.0))
    for _ in range(256):
        cases.append((
            rng.uniform(1.3, 2.1), rng.uniform(0.0, 0.6),
            rng.uniform(0.004, 0.03), rng.uniform(0.004, 0.01),
            rng.uniform(0.01, 0.09), rng.uniform(0.05, 0.35),
            rng.uniform(-0.2, 0.2), rng.uniform(-0.8, 0.8),
            rng.uniform(-0.8, 0.8), rng.uniform(-0.9, 0.9),
            rng.uniform(-0.5, 0.5), rng.uniform(-1.5, 1.5)))
    # Spec-consistent geometry: gamma_t refracted from gamma_o with the
    # effective index eta' = sqrt(eta^2 - sin^2 to)/cos to (PBRSpec L2420-2423),
    # the input relation `HairSample.SpecAzimuthal` assumes in Lean.
    rng = random.Random(20261207)
    for _ in range(64):
        eta = rng.uniform(1.3, 2.1)
        to = rng.uniform(-1.2, 1.2)
        go = math.asin(rng.uniform(-0.99, 0.99))
        etap = math.sqrt(eta * eta - math.sin(to) ** 2) / math.cos(to)
        gt = math.asin(math.sin(go) / etap)
        cases.append((
            eta, rng.uniform(0.0, 0.6),
            rng.uniform(0.004, 0.03), rng.uniform(0.004, 0.01),
            rng.uniform(0.01, 0.09), rng.uniform(0.05, 0.35),
            rng.uniform(-0.2, 0.2), rng.uniform(-1.2, 1.2),
            to, go, gt, rng.uniform(-math.pi, math.pi)))
    return cases


def main():
    rows = []
    for c in samples():
        y = response(*c)
        if not (y == y and abs(y) < 1e30):
            raise SystemExit(f'non-finite reference value for {c}')
        rows.append({'params': dict(zip(FIELDS, c)), 'response': y})
    with (OUT / 'golden.json').open('w') as f:
        json.dump({'source': 'tests/hair_full_reference.py (Lean-parity checked)',
                   'count': len(rows), 'rows': rows}, f, indent=1)
        f.write('\n')
    with (OUT / 'golden.csv').open('w') as f:
        f.write(','.join(FIELDS) + ',response\n')
        for r in rows:
            f.write(','.join(f'{v:.17g}' for v in r['params'].values())
                    + f",{r['response']:.17g}\n")
    print(f'hair renderer golden vectors: {len(rows)} cases written')


if __name__ == '__main__':
    main()
