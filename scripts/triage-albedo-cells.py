#!/usr/bin/env python3
"""Triage the installed albedo cells that are useful but not yet certified.

Pure-stdlib, data-only tool.  It reads the installed table and certificate
manifest, derives the certified-cell set from the *module filenames* plus the
manifest region specifications, and emits a deterministic inventory of every
remaining useful cell (raw hi < 1 - 2^-24) bucketed by how close its upper bound
is to 1.

Modes
-----
  (default)   write review/albedo-triage.json and review/albedo-triage.md
  --check     assert review/albedo-triage.json is reproducible from the inputs
  --probe N   run the rational-certificate generator on N sampled cells per
              bucket (alpha > 15 only) and write review/albedo-triage-probe.md
"""
import argparse
import fractions
import json
from pathlib import Path
import random
import re
import statistics
import subprocess
import time


REPO_MAIN = Path(__file__).resolve().parents[1]
REPO_ROOT = REPO_MAIN.parent
TABLE_PATH = REPO_MAIN / 'doc/validation/certified-albedo-table.json'
MANIFEST_PATH = REPO_MAIN / 'verif/lean/certificates/albedo/installed-manifest.json'
CERT_DIR = REPO_MAIN / 'verif/lean/MtlxSpec/AlbedoCertificates'
LEAN_DIR = REPO_MAIN / 'verif/lean'
REVIEW_DIR = REPO_ROOT / 'review'
TRIAGE_JSON = REVIEW_DIR / 'albedo-triage.json'
TRIAGE_MD = REVIEW_DIR / 'albedo-triage.md'
PROBE_MD = REVIEW_DIR / 'albedo-triage-probe.md'
PROBE_OUT_DIR = Path('/tmp/opencode/triage')
GENERATOR = '.lake/build/bin/mtlxspec-albedo-rational-certificate'

# Raw hi values at or above this threshold are the "unit" (useless) entries.
THRESHOLD = fractions.Fraction(1) - fractions.Fraction(1, 2 ** 24)
LOOSE_CUT = fractions.Fraction(95, 100)
MID_CUT = fractions.Fraction(99, 100)
BUCKETS = ('loose', 'mid', 'tight')

# Invariants pinned from the approved plan; drift here means the inputs moved.
EXPECTED_BUCKET_COUNTS = {'loose': 3103, 'mid': 4100, 'tight': 6892}
EXPECTED_LOOSE_A16_I16 = 2083
EXPECTED_MID_A32 = 3989
EXPECTED_CERTIFIED = 44

CELL_FILENAME_RE = re.compile(r'Cell(\d+)_(\d+)_(\d+)\.lean$')


# --------------------------------------------------------------------------
# input loading / certified-cell derivation
# --------------------------------------------------------------------------
def load_inputs():
    with TABLE_PATH.open() as handle:
        table = json.load(handle)
    with MANIFEST_PATH.open() as handle:
        manifest = json.load(handle)
    return table, manifest


def certified_cells(manifest):
    """Certified set = individual Cell* modules union expanded manifest regions."""
    cells = set()
    for path in sorted(CERT_DIR.glob('*.lean')):
        match = CELL_FILENAME_RE.match(path.name)
        if match:
            cells.add(tuple(int(part) for part in match.groups()))
    individual = len(cells)

    region_cells = set()
    for region in manifest['regions']:
        eta = int(region['eta'])
        alpha_lo, alpha_hi = (int(v) for v in region['alpha'])
        mu_lo, mu_hi = (int(v) for v in region['mu'])
        assert region.get('upper_indices') == 'exclusive', region
        for alpha in range(alpha_lo, alpha_hi):
            for mu in range(mu_lo, mu_hi):
                region_cells.add((eta, alpha, mu))
    overlap = cells & region_cells
    cells |= region_cells

    assert len(cells) == manifest['certified_cell_count'], (
        'certified cell count drift', len(cells), manifest['certified_cell_count'])
    assert len(cells) == EXPECTED_CERTIFIED, ('unexpected certified count', len(cells))
    assert individual == 38 and len(region_cells) == 8 and len(overlap) == 2, (
        'certificate structure drift', individual, len(region_cells), len(overlap))

    # Cross-check against the manifest's own per-entry proof flag.
    flagged = set()
    for entry in manifest['useful_entries']:
        if entry.get('proof_module') or entry.get('proof_modules'):
            flagged.add(tuple(entry['cell']))
    assert cells == flagged, ('certified set disagrees with manifest flags',
                              sorted(cells - flagged), sorted(flagged - cells))
    return cells, {'individual_modules': individual,
                   'region_cells': len(region_cells), 'overlap': len(overlap)}


def bucket_of(hi):
    if hi < LOOSE_CUT:
        return 'loose'
    if hi < MID_CUT:
        return 'mid'
    return 'tight'


def build_rows(table, manifest, certified, cert_meta):
    """Rows for every useful (raw hi < threshold), non-certified cell."""
    stored = {tuple(entry['cell']): entry['upper'] for entry in manifest['useful_entries']}
    rows = []
    for cell in table['cells']:
        if 'hi' not in cell or cell.get('fallback'):
            continue
        hi = fractions.Fraction(float.fromhex(cell['hi']))
        if hi >= THRESHOLD:
            continue
        eta, alpha, mu = int(cell['eta']), int(cell['alpha']), int(cell['mu'])
        key = (eta, alpha, mu)
        if key in certified:
            continue
        num, den = stored[key]
        rows.append({
            'cell': [eta, alpha, mu],
            'raw_hi': [hi.numerator, hi.denominator],
            'stored_entry': [int(num), int(den)],
            'alpha': alpha,
            'mu': mu,
            'eta': eta,
            'bucket': bucket_of(hi),
        })
    rows.sort(key=lambda row: (row['eta'], row['alpha'], row['mu']))
    return rows, stored, cert_meta


# --------------------------------------------------------------------------
# summaries
# --------------------------------------------------------------------------
def alpha_bucket_label(index):
    return f'{index * 16}-{index * 16 + 15}'


def summarise(rows, cert_meta, manifest, table):
    bucket_counts = {name: 0 for name in BUCKETS}
    alpha_cross = {name: {alpha_bucket_label(k): 0 for k in range(4)} for name in BUCKETS}
    mu_cross = {name: {alpha_bucket_label(k): 0 for k in range(4)} for name in BUCKETS}
    loose_a16_i16 = 0
    mid_a32 = 0
    for row in rows:
        bucket = row['bucket']
        bucket_counts[bucket] += 1
        alpha_cross[bucket][alpha_bucket_label(row['alpha'] // 16)] += 1
        mu_cross[bucket][alpha_bucket_label(row['mu'] // 16)] += 1
        if bucket == 'loose' and row['alpha'] > 15 and row['mu'] > 15:
            loose_a16_i16 += 1
        if bucket == 'mid' and row['alpha'] > 31:
            mid_a32 += 1

    assert bucket_counts == EXPECTED_BUCKET_COUNTS, ('bucket count drift', bucket_counts)
    assert loose_a16_i16 == EXPECTED_LOOSE_A16_I16, loose_a16_i16
    assert mid_a32 == EXPECTED_MID_A32, mid_a32
    assert len(rows) == sum(EXPECTED_BUCKET_COUNTS.values())

    return {
        'schema': 'albedo-triage-v1',
        'source': {
            'table': str(TABLE_PATH.relative_to(REPO_ROOT)),
            'manifest': str(MANIFEST_PATH.relative_to(REPO_ROOT)),
            'useful_count': manifest['useful_count'],
            'certified_count': manifest['certified_cell_count'],
            'certified_breakdown': cert_meta,
            'triaged_count': len(rows),
            'threshold': [THRESHOLD.numerator, THRESHOLD.denominator],
            'bucket_cuts': [[LOOSE_CUT.numerator, LOOSE_CUT.denominator],
                            [MID_CUT.numerator, MID_CUT.denominator]],
            'alpha_cells': table['alpha_cells'],
            'mu_cells': table['mu_cells'],
        },
        'bucket_counts': bucket_counts,
        'alpha_cross_tab': alpha_cross,
        'mu_cross_tab': mu_cross,
        'invariants': {
            'loose_alpha_gt15_mu_gt15': loose_a16_i16,
            'mid_alpha_gt31': mid_a32,
        },
        'rows': rows,
    }


def canonical(data):
    return json.dumps(data, separators=(',', ':'), sort_keys=True) + '\n'


# --------------------------------------------------------------------------
# markdown rendering
# --------------------------------------------------------------------------
def md_table(headers, rows):
    lines = ['| ' + ' | '.join(headers) + ' |',
             '| ' + ' | '.join('---' for _ in headers) + ' |']
    for row in rows:
        lines.append('| ' + ' | '.join(str(cell) for cell in row) + ' |')
    return '\n'.join(lines)


def render_triage_md(data):
    src = data['source']
    counts = data['bucket_counts']
    inv = data['invariants']
    total = src['triaged_count']
    lines = [
        '# Albedo cell triage',
        '',
        'Deterministic, data-only triage of useful-but-uncertified installed '
        'albedo cells. Raw `hi` is the exact binary64 value from the table '
        '`hi` hex string; `stored_entry` is the outward-rounded manifest '
        'upper bound as `[num, den]`. A useful entry has raw `hi < 1 - 2^-24`.',
        '',
        f"- Table: `{src['table']}` ({src['alpha_cells']}x{src['mu_cells']} grid)",
        f"- Manifest: `{src['manifest']}`",
        f"- Useful entries: {src['useful_count']}; certified: {src['certified_count']} "
        f"({src['certified_breakdown']['individual_modules']} individual modules + "
        f"{src['certified_breakdown']['region_cells']} region cells - "
        f"{src['certified_breakdown']['overlap']} overlaps)",
        f"- Triaged rows: {total} (useful minus certified)",
        '',
        '## Bucket counts',
        '',
        'Buckets use the raw `hi`: loose < 0.95, 0.95 <= mid < 0.99, tight >= 0.99.',
        '',
        md_table(['bucket', 'count', 'share'],
                 [(name, counts[name], f'{100.0 * counts[name] / total:.2f}%')
                  for name in BUCKETS] + [('total', total, '100.00%')]),
        '',
        '## Cross-tab by alpha bucket (j//16)',
        '',
        md_table(['bucket'] + [alpha_bucket_label(k) for k in range(4)],
                 [(name,) + tuple(data['alpha_cross_tab'][name][alpha_bucket_label(k)]
                                  for k in range(4)) for name in BUCKETS]),
        '',
        '## Cross-tab by mu bucket (i//16)',
        '',
        md_table(['bucket'] + [alpha_bucket_label(k) for k in range(4)],
                 [(name,) + tuple(data['mu_cross_tab'][name][alpha_bucket_label(k)]
                                  for k in range(4)) for name in BUCKETS]),
        '',
        '## Pinned invariants (asserted by the generator)',
        '',
        md_table(['invariant', 'value', 'expected'],
                 [('loose with alpha>15 and mu>15',
                   inv['loose_alpha_gt15_mu_gt15'], EXPECTED_LOOSE_A16_I16),
                  ('mid with alpha>31', inv['mid_alpha_gt31'], EXPECTED_MID_A32)]),
        '',
        'Regenerate with `python3 scripts/triage-albedo-cells.py`; verify with '
        '`python3 scripts/triage-albedo-cells.py --check`.',
        '',
    ]
    return '\n'.join(lines)


# --------------------------------------------------------------------------
# probe mode
# --------------------------------------------------------------------------
def probe_one(eta, alpha, mu):
    """Run the generator for one cell; return (success, elapsed_s, leaves)."""
    out_path = PROBE_OUT_DIR / f'Cell{eta}_{alpha}_{mu}.lean'
    if out_path.exists():
        out_path.unlink()
    command = (
        'ulimit -v 12000000; '
        f'exec nice -n 10 {GENERATOR} --cached --isotropic adaptive:10 '
        f'{out_path} {eta} {alpha} {mu}'
    )
    started = time.monotonic()
    success = False
    try:
        result = subprocess.run(['bash', '-c', command], cwd=str(LEAN_DIR),
                                stdout=subprocess.DEVNULL,
                                stderr=subprocess.DEVNULL, timeout=90)
        success = result.returncode == 0
    except subprocess.TimeoutExpired:
        success = False
    elapsed = time.monotonic() - started
    leaves = 0
    if out_path.exists():
        with out_path.open() as handle:
            leaves = handle.read().count('noncomputable def checkedLeaf')
    return success, elapsed, leaves


def run_probe(rows, n):
    rng = random.Random(0)
    eligible = {name: [tuple(row['cell']) for row in rows
                       if row['bucket'] == name and row['alpha'] > 15]
                for name in BUCKETS}
    results = {}
    for name in BUCKETS:
        pool = eligible[name]
        sample = rng.sample(pool, min(n, len(pool)))
        records = []
        for eta, alpha, mu in sample:
            ok, elapsed, leaves = probe_one(eta, alpha, mu)
            records.append({'cell': [eta, alpha, mu], 'success': ok,
                            'seconds': elapsed, 'leaves': leaves})
        results[name] = records
    return results, {name: len(eligible[name]) for name in BUCKETS}


def render_probe_md(results, eligible_counts, requested_n):
    table_rows = []
    all_records = []
    for name in BUCKETS:
        records = results[name]
        all_records.extend(records)
        count = len(records)
        successes = sum(1 for rec in records if rec['success'])
        rate = successes / count if count else 0.0
        mean_seconds = statistics.mean(rec['seconds'] for rec in records) if count else 0.0
        mean_leaves = statistics.mean(rec['leaves'] for rec in records) if count else 0.0
        table_rows.append((name, count, successes, f'{100.0 * rate:.1f}%',
                           f'{mean_seconds:.1f}', f'{mean_leaves:.1f}'))

    overall_successes = sum(1 for rec in all_records if rec['success'])
    overall_rate = overall_successes / len(all_records) if all_records else 0.0
    if overall_rate >= 0.8:
        recommendation = 'GO'
    elif overall_rate >= 0.5:
        recommendation = 'GO WITH CAUTION'
    else:
        recommendation = 'NO-GO'

    lines = [
        '# Albedo certificate generation probe',
        '',
        f'Sampled {requested_n} cells per bucket (fixed seed 0) from the '
        'non-certified useful cells with `alpha > 15`. Cells with `alpha <= 15` '
        'are skipped because of memory risk. Each run uses '
        '`--cached --isotropic adaptive:10` with a 90 s wall-clock timeout and '
        '`ulimit -v 12000000` (12 GiB virtual memory cap), under `nice -n 10`. '
        'Leaf count is the number of `noncomputable def checkedLeaf` definitions '
        'in the generated Lean file.',
        '',
        f'Eligible pools (alpha>15): ' + ', '.join(
            f'{name}={eligible_counts[name]}' for name in BUCKETS) + '.',
        '',
        '## Per-bucket results',
        '',
        md_table(['bucket', 'sampled', 'success', 'success rate',
                  'mean seconds', 'mean leaves'], table_rows),
        '',
        'Mean seconds and mean leaves are over all sampled runs; timeouts and '
        'failures contribute their elapsed time and zero leaves.',
        '',
        '## Go/no-go for region certificates',
        '',
        f'Overall success rate: {overall_rate:.1%} '
        f'({overall_successes}/{len(all_records)}). '
        f'**Recommendation: {recommendation}.**',
        '',
        'A high per-cell success rate with bounded time and leaf counts supports '
        'packing cells into region certificates; a low rate or frequent timeouts '
        'argues for keeping single-cell certificates and shrinking regions. '
        'Keep the alpha>15 restriction and the memory cap for any follow-up run.',
        '',
        '## Per-cell detail',
        '',
        md_table(['bucket', 'cell [e,j,i]', 'success', 'seconds', 'leaves'],
                 [(name, '[' + ','.join(str(v) for v in rec['cell']) + ']',
                   'yes' if rec['success'] else 'no',
                   f'{rec["seconds"]:.1f}', rec['leaves'])
                  for name in BUCKETS for rec in results[name]]),
        '',
    ]
    return '\n'.join(lines)


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true',
                        help='assert the triage JSON is reproducible from current inputs')
    parser.add_argument('--probe', type=int, default=None, metavar='N',
                        help='run the generator on N sampled cells per bucket')
    args = parser.parse_args()

    table, manifest = load_inputs()
    certified, cert_meta = certified_cells(manifest)
    rows, _stored, cert_meta = build_rows(table, manifest, certified, cert_meta)
    data = summarise(rows, cert_meta, manifest, table)

    if args.check:
        expected = canonical(data)
        assert TRIAGE_JSON.read_text() == expected, 'triage JSON drift; regenerate'
        print(f'triage JSON reproducible: {len(rows)} rows, '
              f'counts {data["bucket_counts"]}')
        return

    REVIEW_DIR.mkdir(parents=True, exist_ok=True)
    TRIAGE_JSON.write_text(canonical(data))
    TRIAGE_MD.write_text(render_triage_md(data))
    print(f'wrote {TRIAGE_JSON} and {TRIAGE_MD}: {len(rows)} rows, '
          f'counts {data["bucket_counts"]}')

    if args.probe is not None:
        assert args.probe >= 0, '--probe must be non-negative'
        PROBE_OUT_DIR.mkdir(parents=True, exist_ok=True)
        results, eligible_counts = run_probe(rows, args.probe)
        PROBE_MD.write_text(render_probe_md(results, eligible_counts, args.probe))
        successes = sum(1 for records in results.values() for rec in records if rec['success'])
        total = sum(len(records) for records in results.values())
        print(f'wrote {PROBE_MD}: {successes}/{total} generator runs succeeded')


if __name__ == '__main__':
    main()
