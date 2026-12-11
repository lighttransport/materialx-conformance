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
PLANS = f'{LEAN}/certificates/albedo/param-plans.json'
# full trees of the last run (gitignored, ~0.5 GB): a cell whose entry is unchanged skips the search;
# Rocq checks the cached tree like a fresh one
TREES = f'{OUT}/trees'


def default_cpus():
    try:
        out = subprocess.run(['lscpu', '-p=Core,Socket'], capture_output=True, text=True).stdout
        cores = {l for l in out.splitlines() if not l.startswith('#')}
        return max(1, len(cores) // 2)
    except OSError:
        return max(1, (os.cpu_count() or 2) // 2)


def build_search(name='region_search'):
    exe = f'{OUT}/{name}'
    src = [f'{TOOLS}/{name}.c', f'{TOOLS}/ival.h', f'{TOOLS}/albedo_progs.h']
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


def plan_of(toks):
    """The plan of parameter-tree tokens: preorder splits and piece maps, e.g. "S0,W,H"."""
    out = []
    for k, t in enumerate(toks):
        if t == 'S':
            out.append('S' + toks[k + 1])
        elif t in ('W', 'H'):
            out.append(t)
    return ','.join(out)


def param_search(exe, slab, eta, cells, budget, pdepth, jobs, raise_mode=False, plans=None):
    """cells: {(j, i): upper Fraction}; returns ({(j, i): tokens}, {(j, i): best bound reached})."""
    plans = plans or {}
    lines = [f'{slab} {eta[0]!r} {eta[1]!r} {budget} {pdepth} {int(raise_mode)}']
    lines += [f'{j} {i} {float(u) - 1e-12!r} {plans.get((j, i), "")}' for (j, i), u in cells.items()]
    r = subprocess.run(['taskset', '-c', f'0-{jobs - 1}', exe, str(jobs)], input='\n'.join(lines) + '\n',
                       capture_output=True, text=True, check=True)
    trees, best = {}, {}
    for line in r.stdout.splitlines():
        f = line.split()
        if f[0] == 'P':
            trees[(int(f[2]), int(f[3]))] = line.split(' : ')[1].split()
        elif f[0] == 'F':
            best[(int(f[2]), int(f[3]))] = float(f[4])
    return trees, best


def encode_at(toks, pos, muhi, half=False):
    """Tokens from pos -> (code, depth, exact integral bound, next pos) in decodeRocqTree's bit
    stream. Half-map trees have only bounded leaves, all with tag 1 (Rocq fastSumH)."""
    fields = []

    def dyadic(m, e):
        fields.extend([(e, 7), (m.bit_length(), 7), (m, m.bit_length())])

    def walk(a, b, c, d):
        nonlocal pos
        t = toks[pos]
        if t == 'A':
            assert not half, 'unit leaf in a half-map tree'
            pos += 1
            fields.append((0, 3))
            return 1, (b - a) * (d - c)
        if t in ('L', 'K'):
            n = int(toks[pos + 1]); pos += 2
            # region trees: isotropic whenever allowed; parameter trees name the programs (K: aniso)
            iso = half or (t == 'L' and muhi <= 1 and d < 1)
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
    code, bit = 0, 0
    for v, w in fields:
        code |= v << bit
        bit += w
    return code, depth, total, pos


def encode(toks, muhi):
    """Tokens -> (code, depth, exact integral bound) in decodeRocqTree's bit stream."""
    code, depth, total, pos = encode_at(toks, 0, muhi)
    assert pos == len(toks)
    return code, depth, total


def split_box(dim, P):
    """Rocq splitBox on exact numbers [muLo, muHi, alLo, alHi, etaLo, etaHi, floor]."""
    k = 2 * min(dim, 2)
    m = (P[k] + P[k + 1]) / 2
    L, R = list(P), list(P)
    L[k + 1] = m; R[k] = m
    return L, R


def encode_param(toks, P, U):
    """Parameter-tree tokens -> (Rocq ptree term, leaves) if every piece's sum is at most U."""
    pos = 0

    def walk(P):
        nonlocal pos
        t = toks[pos]
        if t == 'S':
            dim = int(toks[pos + 1]); pos += 2
            L, R = split_box(dim, P)
            tl, nl = walk(L)
            tr, nr = walk(R)
            if tl is None or tr is None:
                return None, 0
            return f'(Psplit {dim} {tl} {tr})', nl + nr
        half = t == 'H'
        start = pos + 1
        code, depth, total, pos = encode_at(toks, start, P[1], half)
        leaves = sum(1 for x in toks[start:pos] if x in ('L', 'K', 'A'))
        if total > U:
            return None, 0
        return f'(Pleaf {"true" if half else "false"} {depth + 1} (hexZ "{code:x}"%pstring))', leaves

    term, leaves = walk(list(P))
    assert pos == len(toks)
    return term, leaves


def rq(p):
    return f'({p[0]}, {p[1]})%Z'


def cell_numbers(n):
    names = ['muLo', 'muHi', 'alLo', 'alHi', 'etaLo', 'etaHi', 'fresnelFloor']
    return '; '.join(f'{k} := {rq(v)}' for k, v in zip(names, n[:7]))


def rocq_cell(name, n, code, fuel):
    return (f'Module {name}.\n'
            f'Definition P : cellNumbers := {{| {cell_numbers(n)} |}}.\n'
            f'Definition U : Z * Z := {rq(n[7])}.\n'
            f'Definition fuel : nat := {fuel}.\n'
            f'Definition code : Z := hexZ "{code:x}"%pstring.\n'
            f'Definition ok : bool := codeCheck P U fuel code.\n'
            # unfold [ok] before reducing [codeCheck] when converting, or conversion evaluates the check
            f'Strategy expand [ok].\n'
            f'End {name}.\n')


def rocq_param_cell(name, n, term):
    return (f'Module {name}.\n'
            f'Definition P : cellNumbers := {{| {cell_numbers(n)} |}}.\n'
            f'Definition U : Z * Z := {rq(n[7])}.\n'
            f'Definition t : ptree := {term}.\n'
            f'Definition ok : bool := paramCheck P U t.\n'
            f'Strategy expand [ok].\n'
            f'End {name}.\n')


HEAD = ('(** Generated by scripts/certify-albedo-table.py. Each [*_cert] is the Rocq [codeCert] or\n'
        '    [paramCert] that Lean\'s [installedVisibleAlbedoCell_of_rocq_code] or\n'
        '    [installedVisibleAlbedoCell_of_rocq_param] takes as its hypothesis. *)\n'
        'From Stdlib Require Import ZArith List.\nFrom Corelib Require Import PrimString.\n'
        'From MtlxAlbedo Require Import Cell Code.\nImport ListNotations.\n\n')


def batch_text(items, engine):
    names = [it[0] for it in items]
    cast = 'native_cast_no_check' if engine == 'native' else 'vm_cast_no_check'
    out = [HEAD] + [it[1] for it in items]
    out.append(f'Lemma batch_ok : forallb (fun x => x) [{"; ".join(n + ".ok" for n in names)}] = true.\n'
               f'Proof. {cast} (eq_refl true). Qed.\n\n')
    for k, it in enumerate(items):
        n = it[0]
        mem = 'or_intror (' * k + 'or_introl eq_refl' + ')' * k
        if len(it) > 2 and it[2] == 'param':
            out.append(f'Theorem {n}_cert : paramCert {n}.P {n}.U {n}.t.\n'
                       f'Proof. exact (paramCheck_sound {n}.P {n}.U {n}.t '
                       f'(batch_member _ {n}.ok batch_ok ({mem}))). Qed.\n')
        else:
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
            ok += [it[0] for it in part]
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
    ap.add_argument('--batch-leaves', type=int, default=200000,
                    help='leaves per Rocq file (native compilation memory grows with it: about 1 GB '
                         'per 200k leaves per worker)')
    ap.add_argument('--pdepth', type=int, default=3,
                    help='parameter-tree depth for the cells regions miss (0: no parameter trees)')
    ap.add_argument('--cells', nargs='*', help='only these cells, as e,j,i')
    ap.add_argument('--raise', dest='raise_out', metavar='JSON',
                    help='for the cells left without a certificate, write the bound the parameter '
                         'search reaches (input of scripts/raise-albedo-table.py)')
    ap.add_argument('--raise-budget', type=int, default=3000)
    ap.add_argument('--write-plans', action='store_true',
                    help=f'record the parameter-tree plans found in {os.path.relpath(PLANS, ROOT)}')
    ap.add_argument('--search-only', action='store_true', help='search (plans, raises) without Rocq')
    ap.add_argument('--no-cache', action='store_true', help='search every cell, ignoring the tree cache')
    ap.add_argument('--no-plans', action='store_true', help='search without the recorded plans')
    ap.add_argument('--raise-pdepth', type=int, default=3)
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
                   and (not args.rows or x['cell'][1] in args.rows)
                   and (not args.cells or ','.join(map(str, x['cell'])) in args.cells))
    nums = lean_numbers(cells, f'0-{args.jobs - 1}')
    t_nums = time.time() - t0
    exe = build_search()
    pexe = build_search('param_search')
    env = rocq_env()
    cpus = sorted(os.sched_getaffinity(0))[:args.jobs]
    nosearch, leaves, ntrees, futs, nb, nparam = [], 0, 0, [], 0, 0
    raises = {}
    plans = {} if args.no_plans or not os.path.exists(PLANS) else json.load(open(PLANS))
    found = {}
    t_search = 0.0
    hits = 0
    lv = {}  # leaves per cell module name, for batching
    ex = ThreadPoolExecutor(args.jobs)
    for e in args.slabs:
        mine = {(j, i): Fr(*nums[(e2, j, i)][7]) for e2, j, i in cells if e2 == e}
        if not mine:
            continue
        ts = time.time()
        lo, hi = nums[next(c for c in cells if c[0] == e)][4:6]
        cpath = f'{TREES}/slab{e}.json'
        # --no-cache ignores the cached trees but still merges the new ones into the cache file
        cache = json.load(open(cpath)) if os.path.exists(cpath) else {}
        items, missed = [], {}
        for (j, i), u in list(mine.items()):
            c = None if args.no_cache else cache.get(f'{j},{i}')
            if c is not None and c[0] == str(u):
                items.append(tuple(c[1]))
                lv[c[1][0]] = c[2]
                leaves += c[2]
                nparam += len(c[1]) == 3
                del mine[(j, i)]
        ncached = len(items)
        newleaves = {}
        trees = search(exe, e, (lo[0] / lo[1], hi[0] / hi[1]), mine, args.budget, args.jobs) if mine else {}
        for (j, i), u in mine.items():
            toks = trees.get((j, i))
            n = nums[(e, j, i)]
            if toks is not None:
                code, depth, total = encode(toks, Fr(*n[1]))
                if total <= u:
                    leaves += toks.count('L') + toks.count('A')
                    newleaves[(j, i)] = toks.count('L') + toks.count('A')
                    items.append((f'Cell{e}_{j}_{i}', rocq_cell(f'Cell{e}_{j}_{i}', n, code, depth + 1)))
                    continue
            missed[(j, i)] = u
        # the cells no region certifies: parameter trees with VNDF or half-map pieces
        if missed and args.pdepth > 0:
            mplans = {(j, i): plans[f'{e},{j},{i}'] for j, i in missed if f'{e},{j},{i}' in plans}
            ptrees, _ = param_search(pexe, e, (lo[0] / lo[1], hi[0] / hi[1]), missed, args.budget,
                                     args.pdepth, args.jobs, plans=mplans)
            # a plan that no longer certifies (the table or the search changed): search again
            again = {c: missed[c] for c in mplans if c not in ptrees}
            if again:
                more, _ = param_search(pexe, e, (lo[0] / lo[1], hi[0] / hi[1]), again, args.budget,
                                       args.pdepth, args.jobs)
                ptrees.update(more)
            for (j, i), toks in ptrees.items():
                n = nums[(e, j, i)]
                P = [Fr(*x) for x in n[:7]]
                term, nl = encode_param(toks, P, missed[(j, i)])
                if term is None:
                    continue
                del missed[(j, i)]
                found[f'{e},{j},{i}'] = plan_of(toks)
                leaves += nl
                newleaves[(j, i)] = nl
                nparam += 1
                items.append((f'Cell{e}_{j}_{i}', rocq_param_cell(f'Cell{e}_{j}_{i}', n, term), 'param'))
        if missed and args.raise_out:
            _, best = param_search(pexe, e, (lo[0] / lo[1], hi[0] / hi[1]), missed, args.raise_budget,
                                   args.raise_pdepth, args.jobs, raise_mode=True)
            # the search aims 1e-9 below the entry
            raises.update({f'{e},{j},{i}': repr(b + 2e-9) for (j, i), b in best.items()})
        t_search += time.time() - ts
        hits += ncached
        if newleaves:
            os.makedirs(TREES, exist_ok=True)
            byname = {it[0]: it for it in items[ncached:]}
            for (j, i), nl in newleaves.items():
                cache[f'{j},{i}'] = [str(mine[(j, i)]), list(byname[f'Cell{e}_{j}_{i}']), nl]
            json.dump(cache, open(cpath + '.tmp', 'w'))
            os.replace(cpath + '.tmp', cpath)
        nosearch += [(e, j, i) for j, i in missed]
        ntrees += len(items)
        # Rocq batches of this slab start while the next slab is searched
        lv.update({f'Cell{e}_{j}_{i}': n for (j, i), n in newleaves.items()})
        batch, bl = [], 0
        for it in ([] if args.search_only else items) + [None]:
            n = lv.get(it[0], 0) if it is not None else 0
            if batch and (it is None or len(batch) >= args.batch or bl + n > args.batch_leaves):
                futs.append(ex.submit(run_batch, nb, batch, env, cpus[nb % len(cpus)], args.engine))
                nb += 1
                batch, bl = [], 0
            if it is not None:
                batch.append(it)
                bl += n
    print(f'numbers {t_nums:.0f} s; search {t_search:.0f} s: {ntrees} trees ({nparam} parameter trees), '
          f'{leaves} leaves; '
          f'no tree for {len(nosearch)} cells; {hits} cells from the tree cache', flush=True)
    ok, bad, tr = [], [], 0.0
    for f in futs:
        o, b, t = f.result()
        ok += o; bad += b; tr += t
    ex.shutdown()
    print(f'rocq: {len(ok)} cells certified, {len(bad)} rejected {sorted(bad)[:20]}; {tr:.0f} s summed')
    if args.write_plans:
        plans.update(found)
        json.dump(dict(sorted(plans.items())), open(PLANS, 'w'), indent=0)
        print(f'{len(found)} plans recorded in {PLANS}')
    if args.raise_out:
        json.dump(raises, open(args.raise_out, 'w'), indent=0)
        print(f'raise bounds for {len(raises)} cells written to {args.raise_out}')
    json.dump({'certified': sorted(ok), 'rejected': sorted(bad),
               'no_tree': [f'Cell{e}_{j}_{i}' for e, j, i in nosearch]},
              open(f'{OUT}/summary.json', 'w'), indent=0)
    print(f'{len(ok)}/{len(cells)} useful cells certified in {time.time() - t0:.0f} s wall, {args.jobs} jobs')
    sys.exit(0 if not bad and (args.search_only or len(ok) == len(cells)) else 1)


if __name__ == '__main__':
    main()
