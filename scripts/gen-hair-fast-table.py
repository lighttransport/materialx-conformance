#!/usr/bin/env python3
"""Generate a piecewise-linear LUT for exp(-x), the hot-path core of the
fast hair BSDF profile. See doc/validation/hair-fast-bsdf-design.md.

The error bound is PROVED in Lean: `lut_node_cert` (every node within 1e-10 of
exp(-k/64), kernel-checked against verif/lean/HairSpec/LutCertData.lean) and
`expLutStored_error_sharp` (|table(x) - exp(-x)| <= 31e-6 on [0, 8]). The
dense-grid empirical error is kept as a cross-check. The manifest hash is a
drift check: any change to the nodes must be regenerated together with
scripts/gen-hair-lut-cert.py.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / 'materialx/hair/1.0/hair_fast_table.json'
XMAX = 8.0
CELLS = 512
PROVED_BOUND = 31e-6  # Lean: expLutStored_error_sharp


def build():
    nodes = [math.exp(-XMAX * k / CELLS) for k in range(CELLS + 1)]
    samples = 20001
    worst = 0.0
    for i in range(samples):
        x = XMAX * i / (samples - 1)
        p = x / XMAX * CELLS
        k = min(int(p), CELLS - 1)
        t = p - k
        approx = nodes[k] * (1 - t) + nodes[k + 1] * t
        worst = max(worst, abs(approx - math.exp(-x)))
    payload = {
        'kind': 'certified',
        'function': 'exp(-x)',
        'domain': [0.0, XMAX],
        'cells': CELLS,
        'nodes': nodes,
        'proved_max_abs_error': PROVED_BOUND,
        'proof': ['verif/lean/HairSpec/LutCert.lean: lut_node_cert',
                  'verif/lean/HairSpec/LutCertSharp.lean: expLutStored_error_sharp'],
        'empirical_max_abs_error': worst,
        'note': 'Piecewise-linear values; the proved bound covers the stored nodes '
                'and interpolation on [0, 8]; the empirical value is a dense-grid check.',
    }
    body = json.dumps(payload, sort_keys=True, separators=(',', ':')).encode()
    payload['sha256'] = hashlib.sha256(body).hexdigest()
    return payload


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true', help='verify committed table hash')
    args = ap.parse_args()
    fresh = build()
    if args.check:
        if not OUT.exists():
            print(f'hair fast table missing: {OUT}')
            return 1
        committed = json.loads(OUT.read_text())
        same = committed.get('sha256') == fresh['sha256'] and \
            committed.get('nodes') == fresh['nodes']
        print(f'hair fast table drift check: {"OK" if same else "FAILED"} '
              f'(empirical max error {fresh["empirical_max_abs_error"]:.3e})')
        ok = same and fresh['empirical_max_abs_error'] <= PROVED_BOUND
        return 0 if ok else 1
    OUT.write_text(json.dumps(fresh, indent=2) + '\n')
    print(f'wrote {OUT.relative_to(ROOT)} '
          f'(sha256 {fresh["sha256"]}, '
          f'empirical max error {fresh["empirical_max_abs_error"]:.3e})')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
