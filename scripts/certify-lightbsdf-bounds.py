#!/usr/bin/env python3
"""Certify the LightBSDF split-sum albedo bounds with Rocq.

LightBSDF bounds the directional albedo of a GGX/Schlick reflection lobe by
`f0 A_up(mu, alpha) + (1 - f0) B_up(mu, alpha)` (doc/design/lightbsdf.md). This script proves,
on each cell of the 64 x 128 grid of (alpha, mu) with alpha in [1/64, 1] and mu in [1/64, 1],
that the albedo at f0 = 1 is at most the smallest value of A_up on the cell and the albedo at
f0 = 0 at most the smallest value of B_up. An untrusted native search (tools/albedo/
param_search.c built with -DREFL) proposes a partition of the visible-normal sampler's unit
square with a bound per piece; Rocq (verif/rocq/MtlxAlbedo/ReflCell.v, paramCheckS) re-checks
every piece with interval arithmetic. The resulting `paramCertS` facts are the hypothesis
`ReflBoundCertificates` of Lean's `lightBsdf_energy_certified`
(verif/lean/MtlxSpec/Extension/LightBsdfBounds.lean).

The cell targets are computed here in exact rationals; `--check-numbers` compares them with
the numbers Lean evaluates from its own definitions (Gen/LightBsdfRocqNumbers.lean).

For EXT-004 use --kinds G --check-numbers. This checks the black endpoint on
the original box [1/16384,1/32] and the low-roughness extension boxes
mu in [i/128,(i+1)/128] (j=1..4, i=4..10) against stripTarget in
LightBsdfSkinResponse.lean.

Usage: scripts/certify-lightbsdf-bounds.py [--jobs 4] [--budget 6000]
Needs the opam switch `mtlx-rocq` and a built verif/rocq (see verif/rocq/README.md).
"""
import argparse
import importlib.util
import json
import os
import resource
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location('table', f'{ROOT}/scripts/certify-albedo-table.py')
table = importlib.util.module_from_spec(spec)
spec.loader.exec_module(table)

ROCQ = f'{ROOT}/verif/rocq'
OUT = f'{ROCQ}/certificates/lightbsdf'
LEAN = f'{ROOT}/verif/lean'
TOOLS = f'{ROOT}/tools/albedo'
NMU = 128  # mu columns (param_search.c NMU, Lean reflCell)


def a_upper(mu, al):
    """A_up at rational (mu, alpha): Lean `aUpperQ`."""
    t = max(Fr(0), al - Fr(7, 25))
    return 1 - Fr(113, 100) * (mu / (mu + Fr(31, 50))) * (t * t / (t + Fr(3, 40)))


def b_corner(mun, al, mud):
    """B_up with separate numerator and denominator mu: Lean `bCornerQ`."""
    o = 1 - mun
    return (Fr(17, 1000) + Fr(11, 250) * o + Fr(61, 500) * o ** 2
            + Fr(29, 25) * o ** 5 / (1 + (Fr(37, 50) * al + Fr(77, 10) * al * al) / (mud + Fr(87, 1000))))


def target(kind, j, i):
    """The smallest value of the bound on cell (j, i): Lean `aTarget` / `bTarget`."""
    if kind == 'G':
        return Fr(16, 17 + j)
    mulo, muhi, alhi = Fr(i, NMU), Fr(i + 1, NMU), Fr(j + 1, 64)
    return a_upper(muhi, alhi) if kind == 'A' else b_corner(muhi, alhi, mulo)


def numbers(kind, j, i):
    if kind == 'G':
        if i == 1:
            return [Fr(1, 16384), Fr(1, 32), Fr(j, 64), Fr(j + 1, 64), Fr(0), Fr(0), Fr(0)]
        return [Fr(i, NMU), Fr(i + 1, NMU), Fr(j, 64), Fr(j + 1, 64), Fr(0), Fr(0), Fr(0)]
    f0 = Fr(1 if kind == 'A' else 0)
    return [Fr(i, NMU), Fr(i + 1, NMU), Fr(j, 64), Fr(j + 1, 64), f0, f0, Fr(0)]


def pair(q):
    return (q.numerator, q.denominator)


def build_search(grazing=False):
    os.makedirs(OUT, exist_ok=True)
    exe = f'{OUT}/refl_search'
    src = [f'{TOOLS}/param_search.c', f'{TOOLS}/ival.h', f'{TOOLS}/albedo_progs.h']
    if not os.path.exists(exe) or any(os.path.getmtime(s) > os.path.getmtime(exe) for s in src):
        subprocess.run(['gcc', '-O2', '-march=native', '-pthread', '-DREFL', *(['-DSKIN_GRAZING'] if grazing else []), '-o', exe, src[0], '-lm'],
                       check=True)
    return exe


def search(exe, kind, cells, budget, pdepth, jobs, pad=None):
    """cells: {(j, i): target}; returns {(j, i): tokens}. pad: slack per leaf bound."""
    f0 = 1 if kind == 'A' else 0
    lines = [f'{f0} {f0} {f0} {budget} {pdepth} 0']
    lines += [f'{j} {i} {float(u) - 1e-12!r}' for (j, i), u in cells.items()]
    env = dict(os.environ, ALBEDO_PAD=repr(pad)) if pad else None
    r = subprocess.run(['taskset', '-c', f'0-{jobs - 1}', exe, str(jobs)], input='\n'.join(lines) + '\n',
                       capture_output=True, text=True, check=True, env=env)
    trees = {}
    for line in r.stdout.splitlines():
        f = line.split()
        if f[0] == 'P':
            trees[(int(f[2]), int(f[3]))] = line.split(' : ')[1].split()
    return trees


def rocq_cell(name, n, u, term):
    return (f'Module {name}.\n'
            f'Definition P : cellNumbers := {{| {table.cell_numbers([pair(x) for x in n])} |}}.\n'
            f'Definition U : Z * Z := {table.rq(pair(u))}.\n'
            f'Definition t : ptree := {term}.\n'
            f'Definition ok : bool := paramCheckS P U t.\n'
            f'Strategy expand [ok].\n'
            f'End {name}.\n')


HEAD = ('(** Generated by scripts/certify-lightbsdf-bounds.py. Each [*_cert] is the Rocq [paramCertS]\n'
        '    that Lean\'s [ReflBoundCertificates] names for one cell. *)\n'
        'From Stdlib Require Import ZArith List.\nFrom Corelib Require Import PrimString.\n'
        'From MtlxAlbedo Require Import Cell Code ReflCell.\nImport ListNotations.\n\n')


def batch_text(items, engine):
    names = [it[0] for it in items]
    cast = 'native_cast_no_check' if engine == 'native' else 'vm_cast_no_check'
    out = [HEAD] + [it[1] for it in items]
    out.append(f'Lemma batch_ok : forallb (fun x => x) [{"; ".join(n + ".ok" for n in names)}] = true.\n'
               f'Proof. {cast} (eq_refl true). Qed.\n\n')
    for k, n in enumerate(names):
        mem = 'or_intror (' * k + 'or_introl eq_refl' + ')' * k
        out.append(f'Theorem {n}_cert : paramCertS {n}.P {n}.U {n}.t.\n'
                   f'Proof. exact (paramCheckS_sound {n}.P {n}.U {n}.t '
                   f'(batch_member _ {n}.ok batch_ok ({mem}))). Qed.\n')
    return ''.join(out)


def check_strip_numbers(cells):
    # Check the actual Rocq box and endpoint against the Lean declarations.
    source = ['import MtlxSpec.Extension.LightBsdfSkinResponse',
              'open MtlxSpec.LightBsdfSkinResponse']
    seen_targets = set()
    for (j, i), target_value in cells.items():
        fields = ['muLo', 'muHi', 'alLo', 'alHi', 'etaLo', 'etaHi', 'floor']
        decl = f'stripCell {j}' if i == 1 else f'stripCellExt {j} {i}'
        names = 'stripCell, stripTarget' if i == 1 else 'stripCellExt, stripTarget'
        tests = [f'({decl}).{field} = {q}' for field, q in
                 zip(fields, numbers('G', j, i), strict=True)]
        if j not in seen_targets:
            tests.append(f'stripTarget {j} = {target_value}')
            seen_targets.add(j)
        source.append('example : ' + ' ∧ '.join(tests) + f' := by norm_num [{names}]')
    subprocess.run(['lake', 'env', 'lean', '--stdin'], input='\n'.join(source),
                   text=True, cwd=LEAN, check=True)
    print(f'{len(cells)} grazing boxes and targets checked against Lean', flush=True)


def lean_numbers(jobs):
    r = subprocess.run(['taskset', '-c', f'0-{jobs - 1}', 'lake', 'env', 'lean', '--run',
                        'Gen/LightBsdfRocqNumbers.lean'], capture_output=True, text=True, cwd=LEAN, check=True)
    nums = {}
    for line in r.stdout.splitlines():
        f = line.split()
        nums[(f[0], int(f[1]), int(f[2]))] = Fr(int(f[3]), int(f[4]))
    return nums


def main():
    global OUT
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--jobs', type=int, default=int(os.environ.get('LEAN_CPUS', 0)) or 4)
    ap.add_argument('--budget', type=int, help='leaf budget per piece')
    ap.add_argument('--pdepth', type=int, help='parameter splits for the cells that miss')
    ap.add_argument('--batch-leaves', type=int, default=200000)
    ap.add_argument('--batch', type=int, default=100, help='cells per Rocq file')
    ap.add_argument('--kinds', choices=['A', 'B', 'AB', 'BA', 'G'], default='AB',
                    help='G checks the independent skin grazing strip at f0=0')
    ap.add_argument('--rows', type=int, nargs='*', help='only these alpha rows j')
    ap.add_argument('--no-cache', action='store_true', help='search again, ignoring cached trees')
    ap.add_argument('--search-only', action='store_true')
    ap.add_argument('--check-numbers', action='store_true',
                    help='compare the targets with the numbers Lean evaluates')
    ap.add_argument('--engine', choices=['native', 'vm'], default='native')
    ap.add_argument('--reduction', type=Fr, choices=[Fr(0), Fr(1, 1024), Fr(1, 256)],
                    default=Fr(0), help='experimental proportional reduction of both targets')
    ap.add_argument('--out', type=os.path.abspath, default=OUT,
                    help='directory for search trees, generated proofs and summary')
    args = ap.parse_args()
    grazing = args.kinds == 'G'
    if grazing and args.reduction:
        ap.error('reduction applies only to the original A/B grid')
    if args.pdepth is None:
        args.pdepth = 6 if grazing else 2
    if args.budget is None:
        args.budget = 12000 if grazing else 6000
    OUT = os.path.join(args.out, 'skin-grazing') if grazing else args.out
    if args.reduction:
        OUT = os.path.join(OUT, f'pilot-{args.reduction.denominator}')
        print(f'Experimental targets reduced by {args.reduction}; cache {OUT}', flush=True)
    resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    os.makedirs(OUT, exist_ok=True)
    table.OUT = OUT
    table.batch_text = batch_text
    t0 = time.time()
    if grazing:
        gcells = {(j, 1): target('G', j, 1) for j in range(1, 64)
                  if not args.rows or j in args.rows}
        gcells.update({(j, i): target('G', j, i)
                       for j in range(1, 5) if not args.rows or j in args.rows
                       for i in range(4, 11)})
        cells = {'G': gcells}
    else:
        cells = {k: {(j, i): target(k, j, i) for j in range(1, 64) for i in range(2, NMU)
                     if not args.rows or j in args.rows} for k in args.kinds}
    if args.check_numbers and grazing:
        check_strip_numbers(cells['G'])
    elif args.check_numbers:
        nums = lean_numbers(args.jobs)
        bad = [(k, j, i) for k in cells for (j, i), u in cells[k].items() if nums.get((k, j, i)) != u]
        print(f'targets: {sum(map(len, cells.values()))} compared with Lean, {len(bad)} differ {bad[:5]}')
        if bad:
            sys.exit(1)
    if args.reduction:
        # Check the original Lean formula above before applying the experimental factor.
        cells = {kind: {cell: u * (1 - args.reduction) for cell, u in targets.items()}
                 for kind, targets in cells.items()}
    exe = build_search(grazing)
    env = table.rocq_env()
    cpus = sorted(os.sched_getaffinity(0))[:args.jobs]
    ex = ThreadPoolExecutor(args.jobs)
    futs, nb, leaves, missed, trivial, ncell = [], 0, 0, [], 0, 0
    for kind in args.kinds:
        need = {c: u for c, u in cells[kind].items() if u < 1}
        trivial += len(cells[kind]) - len(need)
        ncell += len(need)
        cpath = f'{OUT}/trees{kind}.json'
        cache = {} if args.no_cache or not os.path.exists(cpath) else json.load(open(cpath))
        todo = {c: u for c, u in need.items() if cache.get(f'{c[0]},{c[1]}', [None])[0] != str(u)}
        ts = time.time()
        trees = search(exe, kind, todo, args.budget, 0, args.jobs) if todo else {}
        again = {c: u for c, u in todo.items() if c not in trees}
        if again and args.pdepth > 0:
            trees.update(search(exe, kind, again, args.budget, args.pdepth, args.jobs))
        if args.reduction and args.pdepth == 2:
            missed_depth_two = {c: u for c, u in todo.items() if c not in trees}
            if missed_depth_two:
                print(f'{kind}: retrying {len(missed_depth_two)} misses at depth 3', flush=True)
                trees.update(search(exe, kind, missed_depth_two, args.budget, 3, args.jobs))
        for (j, i), toks in trees.items():
            u = todo[(j, i)]
            term, nl = table.encode_param(toks, numbers(kind, j, i), u)
            if term is not None:
                cache[f'{j},{i}'] = [str(u), term, nl]
        json.dump(cache, open(cpath + '.tmp', 'w'))
        os.replace(cpath + '.tmp', cpath)
        items, lv = [], {}
        for (j, i), u in need.items():
            c = cache.get(f'{j},{i}')
            if c is None or c[0] != str(u):
                missed.append(f'{kind}_{j}_{i}')
                continue
            name = f'{kind}_{j}_{i}'
            items.append((name, rocq_cell(name, numbers(kind, j, i), u, c[1]), 'param'))
            lv[name] = c[2]
            leaves += c[2]
        print(f'{kind}: {len(need)} cells below 1, {len(todo)} searched in {time.time() - ts:.0f} s, '
              f'{len(items)} trees, {sum(lv.values())} leaves', flush=True)
        batch, bl = [], 0
        for it in ([] if args.search_only else items) + [None]:
            n = lv.get(it[0], 0) if it is not None else 0
            if batch and (it is None or len(batch) >= args.batch or bl + n > args.batch_leaves):
                futs.append(ex.submit(table.run_batch, f'{kind}{nb}', batch, env, cpus[nb % len(cpus)],
                                      args.engine))
                nb += 1
                batch, bl = [], 0
            if it is not None:
                batch.append(it)
                bl += n
    ok, bad, tr = [], [], 0.0
    for f in futs:
        o, b, t = f.result()
        ok += o; bad += b; tr += t
    # Rocq's intervals are now and then wider than the search's: search a rejected cell again
    # with slack on every leaf bound, and check it alone
    retry, bad = bad, []
    for name in retry:
        kind, j, i = name.split('_')[0], int(name.split('_')[1]), int(name.split('_')[2])
        u = cells[kind][(j, i)]
        toks = search(exe, kind, {(j, i): u}, 4 * args.budget, args.pdepth, args.jobs, pad=1e-6).get((j, i))
        term, nl = table.encode_param(toks, numbers(kind, j, i), u) if toks else (None, 0)
        if term is None:
            bad.append(name)
            continue
        o, b, t = table.run_batch(f'{kind}r{j}_{i}', [(name, rocq_cell(name, numbers(kind, j, i), u, term),
                                                      'param')], env, cpus[0], args.engine)
        ok += o; bad += b; tr += t
        if o:
            cpath = f'{OUT}/trees{kind}.json'
            cache = json.load(open(cpath))
            cache[f'{j},{i}'] = [str(u), term, nl]
            json.dump(cache, open(cpath + '.tmp', 'w'))
            os.replace(cpath + '.tmp', cpath)
    if retry:
        print(f'{len(retry)} rejected cells searched again with slack: {len(retry) - len(bad)} certified')
    ex.shutdown()
    print(f'{trivial} cells need no certificate (target at least 1); no tree for {len(missed)} cells '
          f'{missed[:10]}; {leaves} leaves')
    print(f'rocq: {len(ok)} cells certified, {len(bad)} rejected {sorted(bad)[:20]}; {tr:.0f} s summed')
    json.dump({'certified': sorted(ok), 'rejected': sorted(bad), 'no_tree': missed},
              open(f'{OUT}/summary.json', 'w'), indent=0)
    print(f'{len(ok)}/{ncell} cells certified in {time.time() - t0:.0f} s wall, {args.jobs} jobs')
    sys.exit(0 if not bad and not missed and (args.search_only or len(ok) == ncell) else 1)


if __name__ == '__main__':
    main()
