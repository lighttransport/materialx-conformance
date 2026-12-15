#!/usr/bin/env python3
"""Opt-in tighter albedo bounds for IOR 1.5 (slabs 0 and 1), certified by Rocq.

For each cell whose installed entry exceeds a sampled estimate by more than --margin, search a
parameter tree for the bound estimate + margin, check it with Rocq `paramCheck`, and delete the
generated source. A cell that fails or times out keeps its installed entry. This gate is separate
from certify-albedo-table.py and leaves the installed table unchanged; Lean does not read it.

The estimates only choose targets; they are not trusted. Results are appended to
OUT/results.jsonl, so an interrupted run resumes where it stopped.
"""
import argparse, importlib.util, json, multiprocessing, os, random, resource, subprocess, time
from fractions import Fraction as Fr

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location('t', f'{ROOT}/scripts/certify-albedo-table.py')
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)

SLABS = (0, 1)


def read_estimates(path):
    """The four 64×64 tables of floats in a cert_albedo_table.h-shaped file."""
    s = open(path).read()
    s = s[s.index('{', s.index('cert_albedo_upper_tab[')):]
    v = [float(x) for x in __import__('re').findall(r'(\d\.\d+(?:e[-+]?\d+)?)f', s[:s.index('};')])]
    assert len(v) == 4 * 64 * 64
    return {(e, j, i): v[(e * 64 + j) * 64 + i] for e in range(4) for j in range(64) for i in range(64)}


def one(c):
    args, est, nums, exe, env, cpu = WORK
    e, j, i = c
    rec = {'cell': c, 'status': 'error'}
    t0 = time.time()
    try:
        n = list(nums[c])
        u = Fr(est[c] + args.margin).limit_denominator(1 << 24)
        n[7] = (u.numerator, u.denominator)
        lo, hi = n[4:6]
        line = f'{e} {lo[0] / lo[1]!r} {hi[0] / hi[1]!r} 200000 12 0\n{j} {i} {float(u) - 1e-12!r}\n'
        try:
            r = subprocess.run(['taskset', '-c', cpu, exe, '1'], input=line, capture_output=True,
                               text=True, check=True, timeout=args.search_timeout)
        except subprocess.TimeoutExpired:
            rec['status'] = 'search-timeout'
            return rec
        found = [x for x in r.stdout.splitlines() if x.startswith('P ')]
        if not found:
            rec['status'] = 'no-certificate'
            return rec
        if found[0].count(' L ') + found[0].count(' K ') > args.max_leaves:
            rec['status'] = 'too-large'
            return rec
        toks = found[0].split(' : ')[1].split()
        term, leaves = t.encode_param(toks, [Fr(*x) for x in n[:7]], u)
        if term is None:
            rec['status'] = 'sum-above-target'
            return rec
        name = f'Cell{e}_{j}_{i}'
        items = [(name, t.rocq_param_cell(name, n, term), 'param')]
        path = f'{args.out}/Tight_{e}_{j}_{i}.v'
        ok = t.compile_batch(path, items, env, cpu, 'native')
        if ok:
            rec.update(status='certified', upper=[u.numerator, u.denominator], leaves=leaves,
                       plan=t.plan_of(toks))
        else:
            rec['status'] = 'rocq-rejected'
    finally:
        stem = f'Tight_{e}_{j}_{i}'
        for d, _, files in os.walk(args.out):
            for f in files:
                if f.startswith((stem + '.', '.' + stem + '.', 'N' + stem + '.')):
                    os.remove(os.path.join(d, f))
        rec['seconds'] = round(time.time() - t0, 1)
    return rec


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--estimates', required=True, help='sampled estimates, as a table header')
    ap.add_argument('--out', default=f'{ROOT}/build/albedo-tight')
    ap.add_argument('--margin', type=float, default=0.05)
    ap.add_argument('--jobs', type=int, default=3)
    ap.add_argument('--search-timeout', type=int, default=300)
    ap.add_argument('--max-leaves', type=int, default=800000, help='skip larger trees (memory)')
    ap.add_argument('--limit', type=int, help='only the first N pending cells')
    args = ap.parse_args()
    resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    os.makedirs(args.out, exist_ok=True)
    t.OUT = args.out
    est = read_estimates(args.estimates)
    cells = [(e, j, i) for e in SLABS for j in range(5, 64) for i in range(1, 64)]
    nums = t.lean_numbers(cells, f'0-{args.jobs - 1}')
    log = f'{args.out}/results.jsonl'
    done = set()
    if os.path.exists(log):
        done = {tuple(json.loads(x)['cell']) for x in open(log)}
    todo = [c for c in cells if c not in done and float(Fr(*nums[c][7])) - est[c] > args.margin]
    print(f'{len(cells)} cells, {len(done)} done, {len(todo)} to certify', flush=True)
    random.Random(0).shuffle(todo)  # any prefix is a sample of the whole table
    todo = todo[:args.limit]
    exe = t.build_search('param_search')
    env = t.rocq_env()
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:args.jobs])
    cpu = ','.join(map(str, sorted(os.sched_getaffinity(0))))
    global WORK
    WORK = (args, est, nums, exe, env, cpu)
    # one process per cell: Python does not return a large tree's memory to the system
    pool = multiprocessing.get_context('fork').Pool(args.jobs, maxtasksperchild=1)
    with pool, open(log, 'a') as out:
        for rec in pool.imap_unordered(one, todo, chunksize=1):
            out.write(json.dumps(rec) + '\n')
            out.flush()
    print('finished', flush=True)


if __name__ == '__main__':
    main()
