#!/usr/bin/env python3
"""Certify the albedo table cell by cell with Rocq whole-cell certificates.

Untrusted generation; Rocq checks every cell, and Lean turns each Rocq `codeCert` into the cell
bound through one generic theorem (`installedVisibleAlbedoCell_of_rocq_code`).

1. Numbers: `Gen/AlbedoRocqNumbers.lean` evaluates, in Lean, the cell numbers and installed
   entry that the Lean hypothesis names.
2. Search: tools/albedo/region_search.c (native, untrusted) builds an adaptive (u,v) tree per
   cell with leaf bounds from an interval evaluator of the same programs.
3. Rocq: each tree is encoded as one natural number (the bit stream Lean's `decodeRocqTree`
   reads), written as a hexadecimal string, and `codeCheck` is run by `vm_compute` in batches
   (`verif/rocq/MtlxAlbedo/Code.v`). A cell whose check fails is dropped and its batch rerun.

Generated files go to verif/rocq/certificates/table/ (gitignored). Seeds are not needed: the
search is cheap, so the trees are regenerated each run.

Resources: at most --jobs processes (default LEAN_CPUS, else half the physical cores), pinned
with taskset.
"""
import argparse
import resource
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = f'{ROOT}/verif/lean'
ROCQ = f'{ROOT}/verif/rocq'
OUT = f'{ROCQ}/certificates/table'
TOOLS = f'{ROOT}/tools/albedo'
MANIFEST = f'{LEAN}/certificates/albedo/installed-manifest.json'
GRID = 2 ** 40


def default_cpus():
    try:
        out = subprocess.run(['lscpu', '-p=Core,Socket'], capture_output=True, text=True).stdout
        cores = {l for l in out.splitlines() if not l.startswith('#')}
        return max(1, len(cores) // 2)
    except OSError:
        return max(1, (os.cpu_count() or 2) // 2)


def build_search():
    exe = f'{OUT}/region_search'
    src = [f'{TOOLS}/region_search.c', f'{TOOLS}/ival.h', f'{TOOLS}/albedo_progs.h']
    if not os.path.exists(exe) or any(os.path.getmtime(s) > os.path.getmtime(exe) for s in src):
        subprocess.run(['gcc', '-O2', '-march=native', '-pthread', '-o', exe, src[0], '-lm'], check=True)
    return exe


def lean_numbers(cells, cpu):
    inp = ''.join(f'{e} {j} {i}\n' for e, j, i in cells)
    r = subprocess.run(['taskset', '-c', cpu, 'lake', 'env', 'lean', '--run', 'Gen/AlbedoRocqNumbers.lean'],
                       input=inp, capture_output=True, text=True, cwd=LEAN, check=True)
    nums = {}
    for line in r.stdout.splitlines():
        v = list(map(int, line.split()))
        nums[tuple(v[:3])] = [(v[k], v[k + 1]) for k in range(3, 19, 2)]
    return nums


def search(exe, slab, eta, cells, budget, jobs):
    """cells: {(j, i): upper Fraction}; returns {(j, i): token list}."""
    lines = [f'{slab} {eta[0]!r} {eta[1]!r} {budget} {budget} 1']
    lines += [f'{j} {i} {float(u) - 1e-12!r}' for (j, i), u in cells.items()]
    r = subprocess.run(['taskset', '-c', f'0-{jobs - 1}', exe, str(jobs)], input='\n'.join(lines) + '\n',
                       capture_output=True, text=True, check=True)
    trees = {}
    for line in r.stdout.splitlines():
        if line.startswith('R '):
            head, toks = line.split(' : ')
            f = head.split()
            trees[(int(f[2]), int(f[4]))] = toks.split()
    return trees


def encode(toks, muhi):
    """Tokens -> (code, depth, exact integral bound) in decodeRocqTree's bit stream."""
    fields, pos = [], 0

    def dyadic(m, e):
        fields.extend([(e, 7), (m.bit_length(), 7), (m, m.bit_length())])

    def walk(a, b, c, d):
        nonlocal pos
        t = toks[pos]
        if t == 'A':
            pos += 1
            fields.append((0, 3))
            return 1, (b - a) * (d - c)
        if t == 'L':
            n = int(toks[pos + 1]); pos += 2
            iso = muhi <= 1 and d < 1
            fields.append((1 if iso else 2, 3))
            dyadic(n, 40)
            return 1, (b - a) * (d - c) * Fr(n, GRID)
        q = Fr(int(toks[pos + 1]), 2 ** int(toks[pos + 2]))
        fields.append((3 if t == 'U' else 4, 3))
        dyadic(int(toks[pos + 1]), int(toks[pos + 2]))
        pos += 3
        if t == 'U':
            d1, s1 = walk(a, q, c, d); d2, s2 = walk(q, b, c, d)
        else:
            d1, s1 = walk(a, b, c, q); d2, s2 = walk(a, b, q, d)
        return 1 + max(d1, d2), s1 + s2

    depth, total = walk(Fr(0), Fr(1), Fr(0), Fr(1))
    assert pos == len(toks)
    code, bit = 0, 0
    for v, w in fields:
        code |= v << bit
        bit += w
    return code, depth, total


def rq(p):
    return f'({p[0]}, {p[1]})%Z'


def rocq_cell(name, n, code, fuel):
    names = ['muLo', 'muHi', 'alLo', 'alHi', 'etaLo', 'etaHi', 'fresnelFloor']
    fields = '; '.join(f'{k} := {rq(v)}' for k, v in zip(names, n[:7]))
    return (f'Module {name}.\n'
            f'Definition P : cellNumbers := {{| {fields} |}}.\n'
            f'Definition U : Z * Z := {rq(n[7])}.\n'
            f'Definition fuel : nat := {fuel}.\n'
            f'Definition code : Z := hexZ "{code:x}"%pstring.\n'
            f'Definition ok : bool := codeCheck P U fuel code.\n'
            # unfold [ok] before reducing [codeCheck] when converting, or conversion evaluates the check
            f'Strategy expand [ok].\n'
            f'End {name}.\n')


HEAD = ('(** Generated by scripts/certify-albedo-table.py. Each [*_cert] is the Rocq [codeCert] that\n'
        '    Lean\'s [installedVisibleAlbedoCell_of_rocq_code] takes as its hypothesis. *)\n'
        'From Stdlib Require Import ZArith List.\nFrom Corelib Require Import PrimString.\n'
        'From MtlxAlbedo Require Import Cell Code.\nImport ListNotations.\n\n')


def batch_text(items, engine):
    names = [n for n, _ in items]
    cast = 'native_cast_no_check' if engine == 'native' else 'vm_cast_no_check'
    out = [HEAD] + [t for _, t in items]
    out.append(f'Lemma batch_ok : forallb (fun x => x) [{"; ".join(n + ".ok" for n in names)}] = true.\n'
               f'Proof. {cast} (eq_refl true). Qed.\n\n')
    for k, n in enumerate(names):
        mem = 'or_intror (' * k + 'or_introl eq_refl' + ')' * k
        out.append(f'Theorem {n}_cert : codeCert {n}.P {n}.U {n}.fuel {n}.code.\n'
                   f'Proof. exact (codeCheck_sound {n}.P {n}.U {n}.fuel {n}.code '
                   f'(batch_member _ {n}.ok batch_ok ({mem}))). Qed.\n')
    return ''.join(out)


def rocq_env():
    out = subprocess.run(['opam', 'env', '--switch', 'mtlx-rocq', '--set-switch'],
                         capture_output=True, text=True, check=True).stdout
    env = dict(os.environ)
    for k, v in re.findall(r"(\w+)='([^']*)'", out):
        env[k] = v
    return env


def compile_batch(path, items, env, cpu, engine):
    open(path, 'w').write(batch_text(items, engine))
    r = subprocess.run(['taskset', '-c', str(cpu), 'rocq', 'compile', '-Q', f'{ROCQ}/MtlxAlbedo', 'MtlxAlbedo',
                        path], capture_output=True, text=True, env=env, cwd=OUT)
    return r.returncode == 0


def run_batch(k, items, env, cpu, engine):
    """Check a batch; on failure bisect to find the rejected cells. Returns (ok, failed, s)."""
    t0 = time.time()
    ok, failed, todo = [], [], [items]
    sub = 0
    while todo:
        part = todo.pop()
        path = f'{OUT}/Batch{k}' + (f'_{sub}' if sub else '') + '.v'
        sub += 1
        if compile_batch(path, part, env, cpu, engine):
            ok += [n for n, _ in part]
        elif len(part) == 1:
            failed.append(part[0][0])
        else:
            todo += [part[:len(part) // 2], part[len(part) // 2:]]
    return ok, failed, time.time() - t0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--slabs', type=int, nargs='*', default=[0, 1, 2, 3])
    ap.add_argument('--rows', type=int, nargs='*', help='only these α rows j')
    ap.add_argument('--jobs', type=int, default=int(os.environ.get('LEAN_CPUS', 0)) or default_cpus())
    ap.add_argument('--budget', type=int, default=3000, help='leaf budget per cell')
    ap.add_argument('--batch', type=int, default=100, help='cells per Rocq file')
    ap.add_argument('--engine', choices=['native', 'vm'], default='native',
                    help='Rocq evaluation for the batch checks')
    args = ap.parse_args()
    # Rocq's native compiler recurses deeply on the batch terms
    resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    os.makedirs(OUT, exist_ok=True)
    t0 = time.time()
    man = json.load(open(MANIFEST))
    cells = sorted(tuple(x['cell']) for x in man['useful_entries']
                   if x['cell'][0] in args.slabs and x['cell'][1] > 0 and x['cell'][2] > 0
                   and (not args.rows or x['cell'][1] in args.rows))
    nums = lean_numbers(cells, f'0-{args.jobs - 1}')
    t_nums = time.time() - t0
    exe = build_search()
    env = rocq_env()
    cpus = sorted(os.sched_getaffinity(0))[:args.jobs]
    nosearch, leaves, ntrees, futs, nb = [], 0, 0, [], 0
    t_search = 0.0
    ex = ThreadPoolExecutor(args.jobs)
    for e in args.slabs:
        mine = {(j, i): Fr(*nums[(e2, j, i)][7]) for e2, j, i in cells if e2 == e}
        if not mine:
            continue
        ts = time.time()
        lo, hi = nums[next(c for c in cells if c[0] == e)][4:6]
        trees = search(exe, e, (lo[0] / lo[1], hi[0] / hi[1]), mine, args.budget, args.jobs)
        t_search += time.time() - ts
        items = []
        for (j, i), u in mine.items():
            toks = trees.get((j, i))
            if toks is None:
                nosearch.append((e, j, i)); continue
            n = nums[(e, j, i)]
            code, depth, total = encode(toks, Fr(*n[1]))
            if total > u:
                nosearch.append((e, j, i)); continue
            leaves += toks.count('L') + toks.count('A')
            items.append((f'Cell{e}_{j}_{i}', rocq_cell(f'Cell{e}_{j}_{i}', n, code, depth + 1)))
        ntrees += len(items)
        # Rocq batches of this slab start while the next slab is searched
        for k in range(0, len(items), args.batch):
            futs.append(ex.submit(run_batch, nb, items[k:k + args.batch], env, cpus[nb % len(cpus)], args.engine))
            nb += 1
    print(f'numbers {t_nums:.0f} s; search {t_search:.0f} s: {ntrees} trees, {leaves} leaves; '
          f'no tree for {len(nosearch)} cells', flush=True)
    ok, bad, tr = [], [], 0.0
    for f in futs:
        o, b, t = f.result()
        ok += o; bad += b; tr += t
    ex.shutdown()
    print(f'rocq: {len(ok)} cells certified, {len(bad)} rejected {sorted(bad)[:20]}; {tr:.0f} s summed')
    json.dump({'certified': sorted(ok), 'rejected': sorted(bad),
               'no_tree': [f'Cell{e}_{j}_{i}' for e, j, i in nosearch]},
              open(f'{OUT}/summary.json', 'w'), indent=0)
    print(f'{len(ok)}/{len(cells)} useful cells certified in {time.time() - t0:.0f} s wall, {args.jobs} jobs')
    sys.exit(0 if not bad else 1)


if __name__ == '__main__':
    main()
