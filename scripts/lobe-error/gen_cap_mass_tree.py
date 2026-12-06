#!/usr/bin/env python3
"""Generate the bisection-tree certificate (exact Fractions, mirrors Lean `GParams.SafeP`)
for one cap-mass cell, and emit the Lean module that the kernel checks.

    python3 scripts/lobe-error/gen_cap_mass_tree.py --alpha 3/20 --mu 1/16 --depth 24 \
        --out verif/lean/MtlxSpec/Extension/CapMassCellA015M16.lean
"""
from __future__ import annotations
import argparse, math, sys
from fractions import Fraction as Q

RHO = Q(1, 1000)
K = 1 << 24
MAX_SPLITS = 4000


def fl(x: Q) -> Q:
    return Q(math.floor(x * K), K)


def ce(x: Q) -> Q:
    return Q(math.ceil(x * K), K)


def sqrt_lo(x: Q) -> Q:
    r = Q(math.isqrt(int(x * K * K)), K)
    while r * r > x:
        r -= Q(1, K)
    return r


def sqrt_hi(x: Q) -> Q:
    r = sqrt_lo(x) + Q(1, K)
    return r


def params(al: Q, mu: Q):
    sv2 = 1 - mu * mu
    svl, svh = sqrt_lo(sv2), sqrt_hi(sv2)
    n2 = al * al * sv2 + mu * mu
    nl, nh = sqrt_lo(n2), sqrt_hi(n2)
    sxl, sxh = fl(al * svl / nh), ce(al * svh / nl)
    szl, szh = fl(mu / nh), ce(mu / nl)
    return dict(al=al, mu=mu, rho=RHO, svl=svl, svh=svh, sxl=sxl, sxh=sxh,
                szl=szl, szh=szh, nl=nl, nh=nh)


def safe(P, u0, u1, a, b):
    """Return rh if SafeP holds (with the canonical witness), else None."""
    if not (0 <= u0 <= u1 <= 1 and 0 <= a <= b):
        return None
    hl = (1 - u1) * (1 + P["szl"])
    hh = (1 - u0) * (1 + P["szh"])
    zl, zh = hl - P["szh"], hh - P["szl"]
    dd = max(Q(0), max(zl, -zh))
    r2 = 1 - dd * dd
    rh = ce(Q(0)) if r2 <= 0 else sqrt_hi(r2)
    if r2 <= 0:
        rh = Q(0)
    m = min(a, Q(1))
    tlo = -(1 - m ** 2 / 2 + 5 * m ** 4 / 96)
    thi = min(Q(1), b * b / 2 - 1)
    tneg = min(tlo, Q(0))
    ml = max(abs(zl), abs(zh))
    rl2 = 1 - ml * ml
    rl = sqrt_lo(rl2) if rl2 > 0 else Q(0)
    al = P["al"]
    Nlo = al * P["svh"] * tneg * rh + al * P["sxl"] * P["svl"] + hl * P["mu"]
    Shi = al ** 2 * (rh ** 2 + P["sxh"] ** 2) + hh ** 2 + 2 * al ** 2 * max(rh * P["sxh"] * thi, rl * P["sxl"] * thi)
    ok = 0 <= rh and 1 - dd * dd <= rh * rh and 0 <= rl and (rl * rl <= rl2 or rl == 0) and 0 <= Nlo and RHO ** 2 * Shi <= Nlo ** 2
    return (rh, rl) if ok else None


def build(P, depth):
    sys.setrecursionlimit(10000)
    stats = {"safe": 0, "bad": 0}
    area = [Q(0)]

    def rec(u0, u1, a, b, d):
        rh = safe(P, u0, u1, a, b)
        if rh is not None:
            stats["safe"] += 1
            return ("safe", rh[0], rh[1])
        if d >= depth:
            stats["bad"] += 1
            area[0] += max(Q(0), u1 - u0) * max(Q(0), b - a)
            return ("bad",)
        if d % 2 == 0:
            m = (u0 + u1) / 2
            return ("U", rec(u0, m, a, b, d + 1), rec(m, u1, a, b, d + 1))
        m = (a + b) / 2
        return ("P", rec(u0, u1, a, m, d + 1), rec(u0, u1, m, b, d + 1))

    return rec(Q(0), Q(1), Q(0), Q(4), 0), stats, area[0]


def build_greedy(P, target):
    """Best-first refinement: split the largest unsafe leaf (choosing the axis that leaves
    less unsafe area) until area/3 <= target.  Fewer leaves than a fixed depth."""
    import heapq
    sys.setrecursionlimit(10000)

    class N:
        __slots__ = ("box", "kind", "wit", "kids", "axis")

    def mk(box):
        n = N(); n.box = box; n.kids = None; n.axis = None
        w = safe(P, *box)
        if w is not None:
            n.kind, n.wit = "safe", w
        else:
            n.kind, n.wit = "bad", None
        return n

    def area(box):
        u0, u1, a, b = box
        return max(Q(0), u1 - u0) * max(Q(0), b - a)

    def halves(box, ax):
        u0, u1, a, b = box
        if ax == "U":
            m = (u0 + u1) / 2
            return (u0, m, a, b), (m, u1, a, b)
        m = (a + b) / 2
        return (u0, u1, a, m), (u0, u1, m, b)

    root = mk((Q(0), Q(1), Q(0), Q(4)))
    total = [area(root.box) if root.kind == "bad" else Q(0)]
    heap, cnt = [], 0
    if root.kind == "bad":
        heap.append((-area(root.box), cnt, root))
    while heap and total[0] / 3 > target and cnt < MAX_SPLITS:
        _, _, n = heapq.heappop(heap)
        best = None
        for ax in ("U", "P"):
            h1, h2 = halves(n.box, ax)
            k1, k2 = mk(h1), mk(h2)
            rem = sum(area(k.box) for k in (k1, k2) if k.kind == "bad")
            if best is None or rem < best[0]:
                best = (rem, ax, k1, k2)
        rem, ax, k1, k2 = best
        n.axis, n.kids = ax, (k1, k2)
        total[0] += rem - area(n.box)
        for k in (k1, k2):
            if k.kind == "bad":
                cnt += 1
                heapq.heappush(heap, (-area(k.box), cnt, k))

    stats = {"safe": 0, "bad": 0}

    def conv(n):
        if n.kids is None:
            stats[n.kind] += 1
            return ("safe", n.wit[0], n.wit[1]) if n.kind == "safe" else ("bad",)
        return (n.axis, conv(n.kids[0]), conv(n.kids[1]))

    t = conv(root)
    return t, stats, total[0]


def q(x: Q) -> str:
    return f"({x.numerator} / {x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"


def emit(t, out):
    def go(t):
        if t[0] == "safe":
            out.append(f"(.safe {q(t[1])} {q(t[2])})")
        elif t[0] == "bad":
            out.append(".bad")
        else:
            out.append("(.split" + t[0] + " ")
            go(t[1]); out.append(" "); go(t[2]); out.append(")")
    go(t)


def cname(x: Q) -> str:
    return f"{x.numerator}o{x.denominator}" if x.denominator != 1 else f"{x.numerator}"


def grid(target, outdir):
    import pathlib
    alphas = [Q(3, 20), Q(3, 10), Q(3, 5), Q(1)]
    mus = [Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(1)]
    names = []
    for al in alphas:
        for mu in mus:
            n = f"A{cname(al)}M{cname(mu)}"
            sub = ["--alpha", str(al), "--mu", str(mu), "--target", str(target),
                   "--name", n, "--out", str(outdir / f"CapMassCell{n}.lean")]
            sys.argv = ["x"] + sub
            main()
            names.append((n, al, mu))
    imports = "\n".join(f"import MtlxSpec.Extension.CapMassCell{n}" for n, _, _ in names)
    cases = "\n".join(f"  | {i + 1} => exact cellBound{n}" for i, (n, _, _) in enumerate(names))
    lst = ", ".join(f"({q(a)}, {q(m)})" for _, a, m in names)
    (outdir / "CapMassGridAll.lean").write_text(f"""import Mathlib
{imports}

/-!
EXT-SUPPORT: EXT-001 — GENERATED by gen_cap_mass_tree.py --grid (do not edit).
Every (alpha, mu) cell of the boundary grid has a kernel-checked bad-set bound
`<= cellMassBudget`; eta does not enter the slice, so each cell serves all four etas.
-/
universe u

namespace MtlxSpec.LobeError

def gridCells : List (ℚ × ℚ) := [{lst}]

theorem gridCells_length : gridCells.length = {len(names)} := by decide

theorem capMassGrid : ∀ c ∈ gridCells, CellBound.{{u}} c.1 c.2 := by
  intro c hc
  simp only [gridCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with {" | ".join("rfl" for _ in names)}
  all_goals first
{chr(10).join(f"    | exact cellBound{n}" for n, _, _ in names)}

end MtlxSpec.LobeError
""")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--alpha", default="3/20"); ap.add_argument("--mu", default="1/16")
    ap.add_argument("--depth", type=int, default=24); ap.add_argument("--target", type=float, default=None); ap.add_argument("--out")
    ap.add_argument("--name", default="A3o20M1o16")
    ap.add_argument("--grid", help="output directory: generate all 20 (alpha, mu) cells")
    args = ap.parse_args()
    if args.grid:
        import pathlib
        grid(args.target or 1.2e-4, pathlib.Path(args.grid))
        return
    al, mu = Q(args.alpha), Q(args.mu)
    P = params(al, mu)
    t, stats, area = (build_greedy(P, Q(args.target)) if args.target else build(P, args.depth))
    print(stats, "area", float(area), "bound", float(area / 3))
    if args.out:
        buf = []
        emit(t, buf)
        body = "".join(buf)
        P_s = ", ".join(f"{k} := {q(P[k])}" for k in
                        ["al", "mu", "rho", "svl", "svh", "sxl", "sxh", "szl", "szh"])
        n = args.name
        open(args.out, "w").write(
f"""import Mathlib
import MtlxSpec.Extension.CapMassTree
import MtlxSpec.Extension.CapMassFacts
import MtlxSpec.Extension.CapMassCells
import MtlxSpec.Extension.CapMassGrid

/-!
EXT-SUPPORT: EXT-001 — GENERATED by scripts/lobe-error/gen_cap_mass_tree.py (do not edit).
Cell alpha = {args.alpha}, mu = {args.mu}, depth {args.depth}:
{stats['safe']} safe leaves, {stats['bad']} unsafe leaves, area/3 = {float(area / 3):.3e}.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000

universe u

namespace MtlxSpec.LobeError

def params{n} : GParams := {{ {P_s} }}

def tree{n} : CTree :=
  {body}

def areaBound{n} : ℚ := {q(area)}

def nl{n} : ℚ := {q(P["nl"])}
def nh{n} : ℚ := {q(P["nh"])}

theorem tree{n}_check : tree{n}.check params{n} ⟨0, 1, 0, 4⟩ = true := by decide +kernel

theorem tree{n}_area : tree{n}.areaQ ⟨0, 1, 0, 4⟩ = areaBound{n} := by decide +kernel

theorem facts{n} : params{n}.Facts (svOf params{n}.mu) (sxOf params{n}.al params{n}.mu)
    (szOf params{n}.al params{n}.mu) :=
  facts_of_enclosures params{n} nl{n} nh{n}
    (by norm_num [params{n}]) (by norm_num [params{n}]) (by norm_num [params{n}])
    (by norm_num [params{n}]) (by norm_num [params{n}]) (by norm_num [params{n}])
    (by norm_num [params{n}]) (by norm_num [params{n}]) (by norm_num [nl{n}])
    (by norm_num [nh{n}]) (by norm_num [params{n}, nl{n}]) (by norm_num [params{n}, nh{n}])
    (by norm_num [params{n}]) (by norm_num [params{n}, nh{n}])
    (by norm_num [params{n}, nl{n}]) (by norm_num [params{n}])
    (by norm_num [params{n}, nh{n}]) (by norm_num [params{n}, nl{n}])

open MeasureTheory Set in
/-- The cell's sliver mass, proved in the kernel. -/
theorem capMass{n}_bound {{Ω : Type*}} [MeasurableSpace Ω] (μ : Measure Ω) {{Y : Ω → ℝ × ℝ}}
    (hY : Measurable Y)
    (hlaw : μ.map Y = ENNReal.ofReal (1 / Real.pi) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi)) :
    (μ {{ω | BadAt params{n}.al params{n}.mu params{n}.rho (svOf params{n}.mu)
      (sxOf params{n}.al params{n}.mu) (szOf params{n}.al params{n}.mu)
      (Y ω).1 (Y ω).2}}).toReal ≤ ((areaBound{n} / 3 : ℚ) : ℝ) :=
  cap_mass_tree_bound params{n} facts{n} tree{n} tree{n}_check μ hY hlaw
    (by rw [tree{n}_area]; push_cast; exact le_rfl)

theorem capMass{n}_budget : areaBound{n} / 3 ≤ cellMassBudget := by
  norm_num [areaBound{n}, cellMassBudget]

theorem cellBound{n} : CellBound.{{u}} ({q(al)}) ({q(mu)}) := by
  intro Ω _ m Y hY hlaw
  have h := capMass{n}_bound m hY hlaw
  have hb : ((areaBound{n} / 3 : ℚ) : ℝ) ≤ (cellMassBudget : ℝ) := by
    exact_mod_cast capMass{n}_budget
  exact le_trans h hb

end MtlxSpec.LobeError
""")
        print("wrote", args.out)


if __name__ == "__main__":
    main()
