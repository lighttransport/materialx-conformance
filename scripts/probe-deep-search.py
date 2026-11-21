#!/usr/bin/env python3
"""T2.1: measure whether deeper adaptive search closes loose/mid albedo cells.

Pure-stdlib, data-only driver.  It reads review/albedo-triage.json, deterministically
samples 10 loose cells (alpha>31 and mu>16) and 10 mid cells (alpha>31), excluding
already-certified cells, and runs the rational-certificate generator at adaptive
depths 14, 15 and 16 for each cell.  A cell is skipped at deeper depths once it is
closed at a shallower depth.

For every run it records success, elapsed wall-clock seconds, gain, needed,
gain/needed, leaves_visited, kept and peak RSS (via `/usr/bin/time -v` when
available).  Results are written to review/deep-search-probe.json (raw data) and
review/deep-search-probe.md (per-cell table, per-depth summary and the decision
gate).  Both artifacts are rewritten incrementally so a long background run can
be monitored.

Usage:
    python3 main/scripts/probe-deep-search.py            # run the full probe
    python3 main/scripts/probe-deep-search.py --list-only # just print selection

Run the full probe in the background, e.g.:
    mkdir -p /tmp/opencode/t21
    nohup python3 main/scripts/probe-deep-search.py \
        > /tmp/opencode/t21/probe-deep-search.log 2>&1 &
"""
import argparse
import fractions
import json
import os
from pathlib import Path
import random
import re
import resource
import signal
import statistics
import subprocess
import sys
import time


REPO_MAIN = Path(__file__).resolve().parents[1]
REPO_ROOT = REPO_MAIN.parent
REVIEW_DIR = REPO_ROOT / 'review'
TRIAGE_JSON = REVIEW_DIR / 'albedo-triage.json'
MANIFEST_PATH = REPO_MAIN / 'verif/lean/certificates/albedo/installed-manifest.json'
PROBE_MD = REVIEW_DIR / 'deep-search-probe.md'
PROBE_JSON = REVIEW_DIR / 'deep-search-probe.json'
GENERATOR = REPO_MAIN / 'verif/lean/.lake/build/bin/mtlxspec-albedo-rational-certificate'
WORK_DIR = REPO_MAIN / 'verif/lean'
OUT_DIR = Path('/tmp/opencode/t21')

DEPTHS = (14, 15, 16)
N_PER_BUCKET = 10
SEED = 0
TIMEOUT_S = 3600
MEM_LIMIT_KB = 12000000  # matches `ulimit -v 12000000` (12 GiB) in the earlier probes
NICE = 10
TIME_BIN = Path('/usr/bin/time')

RAT_TOKEN = r'(-?\d+)(?:/(\d+))?'
ACCEPT_RE = re.compile(
    r'accepted e=(\d+) j=(\d+) i=(\d+) leaves_visited=(\d+) kept=(\d+) gain=' + RAT_TOKEN)
RSS_RE = re.compile(r'Maximum resident set size \(kbytes\):\s*(\d+)')


# --------------------------------------------------------------------------
# selection
# --------------------------------------------------------------------------
def certified_cells(manifest):
    """Certified set = individually flagged useful entries + manifest regions."""
    cells = set()
    for entry in manifest['useful_entries']:
        if entry.get('proof_module') or entry.get('proof_modules'):
            cells.add(tuple(entry['cell']))
    for region in manifest['regions']:
        eta = int(region['eta'])
        a0, a1 = (int(v) for v in region['alpha'])
        m0, m1 = (int(v) for v in region['mu'])
        for alpha in range(a0, a1):
            for mu in range(m0, m1):
                cells.add((eta, alpha, mu))
    return cells


def select_cells():
    """Return (loose, mid, pool_sizes) with deterministic seed 0 sampling."""
    with TRIAGE_JSON.open() as handle:
        rows = json.load(handle)['rows']
    with MANIFEST_PATH.open() as handle:
        certified = certified_cells(json.load(handle))

    def pool(bucket, need_mu):
        return sorted(
            tuple(row['cell']) for row in rows
            if row['bucket'] == bucket
            and row['alpha'] > 31
            and (row['mu'] > 16 if need_mu else True)
            and tuple(row['cell']) not in certified
        )

    loose_pool = pool('loose', True)
    mid_pool = pool('mid', False)
    rng = random.Random(SEED)
    loose = rng.sample(loose_pool, min(N_PER_BUCKET, len(loose_pool)))
    mid = rng.sample(mid_pool, min(N_PER_BUCKET, len(mid_pool)))
    return (
        [('loose', c) for c in loose],
        [('mid', c) for c in mid],
        {'loose': len(loose_pool), 'mid': len(mid_pool)},
    )


def row_by_cell(rows, cell):
    for row in rows:
        if tuple(row['cell']) == tuple(cell):
            return row
    raise KeyError(cell)


# --------------------------------------------------------------------------
# parsing helpers
# --------------------------------------------------------------------------
def rat_from_match(match):
    if match is None:
        return None
    num = int(match.group(1))
    den = int(match.group(2)) if match.group(2) else 1
    return fractions.Fraction(num, den)


def parse_rat(text, key):
    if not text:
        return None
    return rat_from_match(re.search(r'\b' + key + r'=' + RAT_TOKEN, text))


def parse_rat_last(text, key):
    if not text:
        return None
    matches = list(re.finditer(r'\b' + key + r'=' + RAT_TOKEN, text))
    return rat_from_match(matches[-1]) if matches else None


def fraction_json(value):
    return None if value is None else str(value)


# --------------------------------------------------------------------------
# generator execution
# --------------------------------------------------------------------------
def set_limits():
    resource.setrlimit(resource.RLIMIT_AS, (MEM_LIMIT_KB * 1024, MEM_LIMIT_KB * 1024))


def run_one(cell, depth, needed_computed):
    """Run the generator for one cell/depth and return a raw measurement dict."""
    eta, alpha, mu = (int(v) for v in cell)
    stem = f'cell_{eta}_{alpha}_{mu}_d{depth}'
    out_path = OUT_DIR / (stem + '.lean')
    for suffix in ('.lean', '.lean.uvs'):
        stale = OUT_DIR / (stem + suffix)
        if stale.exists():
            stale.unlink()

    cmd = [str(GENERATOR), '--cached', '--isotropic', f'adaptive:{depth}',
           str(out_path), str(eta), str(alpha), str(mu)]
    if TIME_BIN.exists():
        cmd = [str(TIME_BIN), '-v', 'nice', '-n', str(NICE)] + cmd
    else:
        cmd = ['nice', '-n', str(NICE)] + cmd

    measurement = {
        'cell': [eta, alpha, mu],
        'depth': depth,
        'success': False,
        'timed_out': False,
        'returncode': None,
        'elapsed_seconds': None,
        'gain': None,
        'needed': None,
        'needed_computed': fraction_json(needed_computed),
        'needed_from_stderr': None,
        'gain_over_needed': None,
        'leaves_visited': None,
        'kept': None,
        'peak_rss_kb': None,
        'error': None,
    }

    started = time.monotonic()
    stdout = b''
    stderr = b''
    try:
        proc = subprocess.Popen(
            cmd, cwd=str(WORK_DIR), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            preexec_fn=set_limits, start_new_session=True,
        )
    except OSError as exc:
        measurement['elapsed_seconds'] = time.monotonic() - started
        measurement['error'] = f'spawn failed: {exc}'
        return measurement

    timed_out = False
    try:
        stdout, stderr = proc.communicate(timeout=TIMEOUT_S)
    except subprocess.TimeoutExpired:
        timed_out = True
        try:
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        try:
            stdout, stderr = proc.communicate(timeout=30)
        except subprocess.TimeoutExpired:
            stdout, stderr = b'', b''
    measurement['elapsed_seconds'] = time.monotonic() - started
    measurement['timed_out'] = timed_out
    measurement['returncode'] = proc.returncode

    out_text = stdout.decode('utf-8', 'replace')
    err_text = stderr.decode('utf-8', 'replace')

    rss = RSS_RE.search(err_text)
    if rss:
        measurement['peak_rss_kb'] = int(rss.group(1))

    accept = ACCEPT_RE.search(out_text)
    if proc.returncode == 0 and accept:
        measurement['success'] = True
        measurement['gain'] = fraction_json(rat_from_match(accept))
        measurement['leaves_visited'] = int(accept.group(4))
        measurement['kept'] = int(accept.group(5))
    else:
        fail_line = None
        for line in err_text.splitlines():
            if 'candidate insufficient' in line:
                fail_line = line
                break
        if fail_line:
            measurement['gain'] = fraction_json(parse_rat(fail_line, 'gain'))
            needed_from_stderr = parse_rat(fail_line, 'needed')
        else:
            measurement['gain'] = fraction_json(parse_rat_last(err_text, 'gain'))
            needed_from_stderr = None
        measurement['needed_from_stderr'] = fraction_json(needed_from_stderr)
        if timed_out:
            measurement['error'] = f'timeout after {TIMEOUT_S}s'
        elif proc.returncode != 0:
            lines = [ln for ln in err_text.splitlines()
                     if 'candidate insufficient' in ln or 'uncaught exception' in ln]
            measurement['error'] = (lines[-1] if lines else
                                    f'generator exited {proc.returncode}')
        elif not accept:
            measurement['error'] = 'generator exited 0 without accepted line'

    needed = (fractions.Fraction(measurement['needed_from_stderr'])
              if measurement['needed_from_stderr'] is not None else needed_computed)
    measurement['needed'] = fraction_json(needed)
    if measurement['gain'] is not None:
        gain = fractions.Fraction(measurement['gain'])
        measurement['gain_over_needed'] = float(gain / needed) if needed else None

    return measurement


# --------------------------------------------------------------------------
# artifact rendering
# --------------------------------------------------------------------------
def summarise(measurements, selected, pool_sizes):
    by_cell = {}
    for m in measurements:
        by_cell.setdefault(tuple(m['cell']), []).append(m)

    per_depth = []
    for depth in DEPTHS:
        at = [m for m in measurements if m['depth'] == depth]
        ratios = [m['gain_over_needed'] for m in at if m['gain_over_needed'] is not None]
        per_depth.append({
            'depth': depth,
            'attempts': len(at),
            'successes': sum(1 for m in at if m['success']),
            'success_rate': (sum(1 for m in at if m['success']) / len(at)) if at else None,
            'mean_gain_over_needed': statistics.fmean(ratios) if ratios else None,
            'mean_seconds': statistics.fmean([m['elapsed_seconds'] for m in at]) if at else None,
        })

    closed = sum(1 for _bucket, cell in selected
                 if any(m['success'] for m in by_cell.get(tuple(cell), [])))
    return {
        'by_cell': by_cell,
        'per_depth': per_depth,
        'closed': closed,
        'total': len(selected),
        'gate': closed / len(selected) if selected else None,
    }


def render_md(measurements, selected, pool_sizes, summary):
    lines = [
        '# Deep adaptive search probe (T2.1)',
        '',
        f'Generator: `{GENERATOR.relative_to(REPO_ROOT)}` invoked as '
        '`--cached --isotropic adaptive:N <out.lean> <eta> <alpha> <mu>`.',
        f'Depths tried: {", ".join(str(d) for d in DEPTHS)}; '
        f'timeout {TIMEOUT_S} s per run; `ulimit -v {MEM_LIMIT_KB}` (12 GiB); '
        f'`nice -n {NICE}`; peak RSS via `/usr/bin/time -v`.',
        f'Selection: fixed seed {SEED}; 10 loose cells (alpha>31 and mu>16) from '
        f'{pool_sizes["loose"]} eligible, and 10 mid cells (alpha>31) from '
        f'{pool_sizes["mid"]} eligible; all drawn from non-certified triage rows. '
        'A cell stops at the first depth that closes it.',
        '',
        '## Per-cell results',
        '',
        '| bucket | cell [e,j,i] | depths tried | closed at | gain | needed | gain/needed | elapsed (s) | leaves | kept | peak RSS (kB) |',
        '| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |',
    ]
    for bucket, cell in selected:
        runs = summary['by_cell'].get(tuple(cell), [])
        tried = ', '.join(str(m['depth']) for m in runs) or '-'
        successes = [m for m in runs if m['success']]
        closed_at = str(successes[0]['depth']) if successes else '-'
        last = successes[0] if successes else (runs[-1] if runs else None)
        def fmt(key):
            value = last[key] if last else None
            return '-' if value is None else value

        ratio = f"{last['gain_over_needed']:.4f}" if last and last['gain_over_needed'] is not None else '-'
        secs = f"{last['elapsed_seconds']:.1f}" if last and last['elapsed_seconds'] is not None else '-'
        lines.append(
            f"| {bucket} | [{cell[0]},{cell[1]},{cell[2]}] | {tried} | {closed_at} | "
            f"{fmt('gain')} | {fmt('needed')} | {ratio} | {secs} | "
            f"{fmt('leaves_visited')} | {fmt('kept')} | {fmt('peak_rss_kb')} |"
        )

    lines += [
        '',
        '## Per-depth summary',
        '',
        '| depth | attempts | successes | success rate | mean gain/needed | mean seconds |',
        '| --- | --- | --- | --- | --- | --- |',
    ]
    for row in summary['per_depth']:
        rate = f"{100 * row['success_rate']:.1f}%" if row['success_rate'] is not None else '-'
        mratio = (f"{row['mean_gain_over_needed']:.4f}"
                  if row['mean_gain_over_needed'] is not None else '-')
        msec = f"{row['mean_seconds']:.1f}" if row['mean_seconds'] is not None else '-'
        lines.append(
            f"| {row['depth']} | {row['attempts']} | {row['successes']} | {rate} | "
            f"{mratio} | {msec} |"
        )

    lines += [
        '',
        '## Decision gate',
        '',
        f"Cells closed at depth <= {max(DEPTHS)}: **{summary['closed']}/{summary['total']} "
        f"({100 * summary['gate']:.1f}%)**.",
        '',
        'A high closure fraction at bounded depth/time supports deeper adaptive search '
        'as a remediation path for the remaining loose/mid cells; a low fraction suggests '
        'deeper search does not close the gap within the CPU limit.',
        '',
        f'Raw measurements: `{PROBE_JSON.relative_to(REPO_ROOT)}`.',
        '',
    ]
    return '\n'.join(lines)


def write_artifacts(measurements, selected, pool_sizes):
    summary = summarise(measurements, selected, pool_sizes)
    payload = {
        'schema': 'deep-search-probe-v1',
        'seed': SEED,
        'depths': list(DEPTHS),
        'timeout_seconds': TIMEOUT_S,
        'memory_limit_kb': MEM_LIMIT_KB,
        'nice': NICE,
        'generator': str(GENERATOR),
        'pools': pool_sizes,
        'selected_cells': [{'bucket': b, 'cell': list(c)} for b, c in selected],
        'decision_gate': {
            'closed': summary['closed'],
            'total': summary['total'],
            'fraction': summary['gate'],
            'max_depth': max(DEPTHS),
        },
        'per_depth_summary': summary['per_depth'],
        'measurements': measurements,
    }
    tmp = PROBE_JSON.with_suffix('.json.tmp')
    with tmp.open('w') as handle:
        json.dump(payload, handle, indent=2)
    os.replace(tmp, PROBE_JSON)
    PROBE_MD.write_text(render_md(measurements, selected, pool_sizes, summary))


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--list-only', action='store_true',
                        help='print the selected cells and exit without running anything')
    args = parser.parse_args()

    loose, mid, pool_sizes = select_cells()
    selected = loose + mid
    print(f'pools: {pool_sizes}', flush=True)
    for bucket, cell in selected:
        print(f'selected {bucket}: [{cell[0]},{cell[1]},{cell[2]}]', flush=True)
    if args.list_only:
        return 0

    with TRIAGE_JSON.open() as handle:
        rows = json.load(handle)['rows']
    needed_cache = {
        tuple(cell): (fractions.Fraction(1)
                      - fractions.Fraction(*row_by_cell(rows, cell)['stored_entry'])
                      + fractions.Fraction(1, 1000000))
        for _bucket, cell in selected
    }

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    REVIEW_DIR.mkdir(parents=True, exist_ok=True)

    measurements = []
    write_artifacts(measurements, selected, pool_sizes)
    for index, (bucket, cell) in enumerate(selected, 1):
        closed_at = None
        for depth in DEPTHS:
            print(f'[{index}/{len(selected)}] {bucket} [{cell[0]},{cell[1]},{cell[2]}] '
                  f'adaptive:{depth} ...', flush=True)
            measurement = run_one(cell, depth, needed_cache[tuple(cell)])
            measurements.append(measurement)
            write_artifacts(measurements, selected, pool_sizes)
            print(f"  -> {'SUCCESS' if measurement['success'] else 'FAIL'}"
                  f"{' (timeout)' if measurement['timed_out'] else ''} "
                  f"secs={measurement['elapsed_seconds']:.1f} "
                  f"ratio={measurement['gain_over_needed']} "
                  f"rss={measurement['peak_rss_kb']}", flush=True)
            if measurement['success']:
                closed_at = depth
                break
        print(f'[{index}/{len(selected)}] done; closed_at={closed_at}', flush=True)

    summary = summarise(measurements, selected, pool_sizes)
    print(f"DECISION GATE: closed {summary['closed']}/{summary['total']} "
          f"({100 * summary['gate']:.1f}%) at depth <= {max(DEPTHS)}", flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
