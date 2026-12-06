#!/usr/bin/env python3
"""Generate a float-level cap-mass certificate (CTreeF) for one binary32 cell.

Mirrors the Lean predicates `GParams.SafeP`, `SafeF`, `erOf`, `esqOf`, `epsOf` exactly (Fractions).
Cell parameters come from `doc/validation/float_cell_params.json` (float bits of alpha, view.x, view.z).

    python3 scripts/lobe-error/gen_float_cell_tree.py --all verif/lean/MtlxSpec/Extension
"""
from __future__ import annotations
import argparse, heapq, json, math, re, struct, sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_cap_mass_tree as G  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
RHO = Q(1, 1000)
K30 = 1 << 30


def fr(bits: int) -> Q:
    return Q(struct.unpack('<f', struct.pack('<I', bits))[0])


def sqrt_lo30(x: Q) -> Q:
    r = Q(math.isqrt(int(x * K30 * K30)), K30)
    while r * r > x:
        r -= Q(1, K30)
    return r


def sqrt_hi30(x: Q) -> Q:
    r = sqrt_lo30(x) + Q(1, K30)
    return r


def cell_params(ab, sb, mb):
    al, wx, wz = fr(ab), fr(sb), fr(mb)
    n2 = (al * wx) ** 2 + wz ** 2
    nl, nh = G.sqrt_lo(n2), G.sqrt_hi(n2)
    P = dict(al=al, mu=wz, rho=RHO, svl=wx, svh=wx,
             sxl=G.fl(al * wx / nh), sxh=G.ce(al * wx / nl),
             szl=G.fl(wz / nh), szh=G.ce(wz / nl), nl=nl, nh=nh)
    return P


TOL19 = False
MU1 = False
MUZ = False


def er_of(rl: Q) -> Q:
    c = Q(41, 4194304) if TOL19 else Q(29, 4194304)
    return Q(1, 256) if rl <= 0 else min(Q(1, 256), c / rl)


def esq_of(al: Q, er: Q) -> Q:
    r, z = (81, 81) if TOL19 else (52, 49)
    return 2 * (al * (er + Q(r, 16777216)) + Q(9, 16777216)) ** 2 + Q(z, 16777216) ** 2


def safe_f(P, u0, u1, a, b):
    """Return (rh, rl, eE, sL) if SafeF holds, else None."""
    if not (0 <= u0 <= u1 <= 1 and 0 <= a <= b):
        return None
    al = P["al"]
    hl = (1 - u1) * (1 + P["szl"]); hh = (1 - u0) * (1 + P["szh"])
    zl, zh = hl - P["szh"], hh - P["szl"]
    dd = max(Q(0), zl, -zh); r2 = 1 - dd * dd
    rh = Q(0) if r2 <= 0 else G.sqrt_hi(r2)
    m = min(a, Q(1)); tlo = -(1 - m ** 2 / 2 + 5 * m ** 4 / 96)
    thi = min(Q(1), b * b / 2 - 1); tneg = min(tlo, Q(0))
    ml = max(abs(zl), abs(zh)); rl2 = 1 - ml * ml
    rl = G.sqrt_lo(rl2) if rl2 > 0 else Q(0)
    Slo = al ** 2 * (rl ** 2 + P["sxl"] ** 2) + hl ** 2 + 2 * al ** 2 * min(rh * P["sxh"] * tlo, rl * P["sxl"] * tlo)
    if Slo <= 0:
        return None
    esq = esq_of(al, er_of(rl))
    eE = sqrt_hi30(esq)
    sL = sqrt_lo30(Slo)
    if not (eE >= 0 and esq <= eE ** 2 and eE < sL and sL ** 2 <= Slo):
        return None
    W = P["svh"] + P["mu"]
    eps = W * (Q(1, 65536) + 2 * eE / (sL - eE))
    rho2 = P["rho"] + eps
    Nlo = al * P["svh"] * tneg * rh + al * P["sxl"] * P["svl"] + hl * P["mu"]
    Shi = al ** 2 * (rh ** 2 + P["sxh"] ** 2) + hh ** 2 + 2 * al ** 2 * max(rh * P["sxh"] * thi, rl * P["sxl"] * thi)
    ok = (0 <= rh and 1 - dd * dd <= rh * rh and 0 <= rl and (rl * rl <= rl2 or rl == 0)
          and 0 <= Nlo and rho2 ** 2 * Shi <= Nlo ** 2)
    return (rh, rl, eE, sL) if ok else None


def safe_z(P, u0, u1, a, b):
    """SafeZ (view along the normal): returns (rh, rl, eE, sL) or None."""
    if not (0 <= u0 <= u1 <= 1 and 0 <= a <= b):
        return None
    al = P["al"]
    hl = (1 - u1) * (1 + P["szl"]); hh = (1 - u0) * (1 + P["szh"])
    zl, zh = hl - P["szh"], hh - P["szl"]
    dd = max(Q(0), zl, -zh); r2 = 1 - dd * dd
    rh = Q(0) if r2 <= 0 else G.sqrt_hi(r2)
    m = min(a, Q(1)); tlo = -(1 - m ** 2 / 2 + 5 * m ** 4 / 96)
    thi = min(Q(1), b * b / 2 - 1); tneg = min(tlo, Q(0))
    ml = max(abs(zl), abs(zh)); rl2 = 1 - ml * ml
    rl = G.sqrt_lo(rl2) if rl2 > 0 else Q(0)
    Slo = al ** 2 * (rl ** 2 + P["sxl"] ** 2) + hl ** 2 + 2 * al ** 2 * min(rh * P["sxh"] * tlo, rl * P["sxl"] * tlo)
    if Slo <= 0:
        return None
    esq = esq_of(al, er_of(rl))
    eE = sqrt_hi30(esq); sL = sqrt_lo30(Slo)
    if not (eE >= 0 and esq <= eE ** 2 and 2 * eE < sL and sL ** 2 <= Slo):
        return None
    rhoZ = ((P["rho"] + Q(1, 65536)) * (sL - eE) + Q(49, 16777216)) / (sL - 2 * eE)
    Nlo = al * P["svh"] * tneg * rh + al * P["sxl"] * P["svl"] + hl * P["mu"]
    Shi = al ** 2 * (rh ** 2 + P["sxh"] ** 2) + hh ** 2 + 2 * al ** 2 * max(rh * P["sxh"] * thi, rl * P["sxl"] * thi)
    ok = (0 <= rh and 1 - dd * dd <= rh * rh and 0 <= rl and (rl * rl <= rl2 or rl == 0)
          and 0 <= Nlo and rhoZ ** 2 * Shi <= Nlo ** 2)
    return (rh, rl, eE, sL) if ok else None


def build(P, target, cap=6000):
    class N:
        __slots__ = ("box", "wit", "kids", "axis")

    def mk(box):
        n = N(); n.box = box; n.kids = None; n.axis = None
        n.wit = (safe_z if MUZ else safe_f)(P, *box)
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
    total = area(root.box) if root.wit is None else Q(0)
    heap, cnt = [], 0
    if root.wit is None:
        heap.append((-area(root.box), cnt, root))
    while heap and total / 3 > target and cnt < cap:
        _, _, n = heapq.heappop(heap)
        best = None
        for ax in ("U", "P"):
            h1, h2 = halves(n.box, ax)
            k1, k2 = mk(h1), mk(h2)
            rem = sum(area(k.box) for k in (k1, k2) if k.wit is None)
            if best is None or rem < best[0]:
                best = (rem, ax, k1, k2)
        rem, ax, k1, k2 = best
        n.axis, n.kids = ax, (k1, k2)
        total += rem - area(n.box)
        for k in (k1, k2):
            if k.wit is None:
                cnt += 1
                heapq.heappush(heap, (-area(k.box), cnt, k))
    stats = {"safe": 0, "bad": 0}

    def conv(n):
        if n.kids is None:
            if n.wit is None:
                stats["bad"] += 1; return ("bad",)
            stats["safe"] += 1; return ("safe",) + n.wit
        return (n.axis, conv(n.kids[0]), conv(n.kids[1]))

    t = conv(root)
    # grid mass bound (mirrors CTree.gridMassQ)
    Nn = Q(16777216)
    gm = [Q(0)]

    def walk(t, u0, u1, a, b):
        if t[0] == "safe":
            return
        if t[0] == "bad":
            gm[0] += (max(Q(0), u1 - u0) + 1 / Nn) * (max(Q(0), b - a) / 3 + 2 / Nn); return
        if t[0] == "U":
            m = (u0 + u1) / 2; walk(t[1], u0, m, a, b); walk(t[2], m, u1, a, b)
        else:
            m = (a + b) / 2; walk(t[1], u0, u1, a, m); walk(t[2], u0, u1, m, b)

    walk(t, Q(0), Q(1), Q(0), Q(4))
    return t, stats, total, gm[0]


def q(x: Q) -> str:
    return f"({x.numerator} / {x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"


def emit(t, out):
    if t[0] == "safe":
        out.append(f"(.safe {q(t[1])} {q(t[2])} {q(t[3])} {q(t[4])})")
    elif t[0] == "bad":
        out.append(".bad")
    else:
        out.append("(.split" + t[0] + " "); emit(t[1], out); out.append(" "); emit(t[2], out); out.append(")")


def lean_module(name, c, P, t, stats, area, gridmass):
    sfx = "19" if TOL19 else ""
    rows = 128 if TOL19 else 64
    buf = []; emit(t, buf); body = "".join(buf)
    P_s = ", ".join(f"{k} := {q(P[k])}" for k in ["al", "mu", "rho", "svl", "svh", "sxl", "sxh", "szl", "szh"])
    ab, sb, mb = c["alpha_bits"], c["sv_bits"], c["mu_bits"]
    text = f"""import Mathlib
import MtlxSpec.Extension.FloatEnergy
import MtlxSpec.Extension.FloatCellFacts

/-!
EXT-SUPPORT: EXT-001 — GENERATED by scripts/lobe-error/gen_float_cell_tree.py (do not edit).
Float cell alpha = {c['alpha']} (bits {ab:#x}), mu = {c['mu']}, view.x bits {sb:#x}:
{stats['safe']} safe leaves, {stats['bad']} unsafe leaves, area/3 = {float(area / 3):.3e},
grid mass + 64/N = {float(gridmass) + 64 / 16777216:.3e}.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MtlxSpec.LobeError

open MtlxSpec.Certified Binary32

def ax{name} : Bits := {ab}
def view{name} : BitVec3 := ⟨{sb}, 0, {mb}⟩
def params{name} : GParams := {{ {P_s} }}
def nl{name} : ℚ := {q(P['nl'])}
def nh{name} : ℚ := {q(P['nh'])}

def tree{name} : CTreeF :=
  {body}

theorem tree{name}_check : tree{name}.check params{name} ⟨0, 1, 0, 4⟩ = true := by decide +kernel

theorem tree{name}_mass :
    tree{name}.toCTree.gridMassQ ⟨0, 1, 0, 4⟩ + 64 / 16777216 ≤ cellMassBudget := by decide +kernel

def out{name} : StretchedViewCertificate :=
  (certifyStretchedView ax{name} ax{name} view{name}).get (by decide +kernel)

theorem cert{name} : certifyStretchedView ax{name} ax{name} view{name} =
    some out{name} := (Option.some_get _).symm

theorem hPal{name} : params{name}.al = value ax{name} := by decide +kernel
theorem hPmu{name} : params{name}.mu = value view{name}.z := by decide +kernel
theorem hPsvh{name} : params{name}.svh = value view{name}.x := by decide +kernel

theorem hF{name} : params{name}.Facts (value view{name}.x : ℝ)
    (sxG (value ax{name}) (value view{name}.x) (value view{name}.z))
    (szG (value ax{name}) (value view{name}.x) (value view{name}.z)) := by
  rw [← hPal{name}, ← hPsvh{name}, ← hPmu{name}]
  exact facts_float params{name} nl{name} nh{name} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

def data{name} : FloatCellData where
  ax := ax{name}
  ay := ax{name}
  view := view{name}
  out := out{name}
  h := cert{name}
  hax := by decide +kernel
  hay := by decide +kernel
  haeq := rfl
  hvy := by decide +kernel
  hwx := by decide +kernel
  hwz := by decide +kernel
  P := params{name}
  hrho := by decide +kernel
  hPal := hPal{name}
  hPmu := hPmu{name}
  hPsvh := hPsvh{name}
  hF := hF{name}

/-- Float-bad grid mass of this cell is within the cell budget, proved in the kernel. -/
theorem floatCell{name}_bound :
    (gridMeasure {{p | ¬ floatGood data{name} p}}).toReal ≤ (cellMassBudget : ℝ) := by
  refine (floatBad_mass_le data{name} tree{name} tree{name}_check).trans ?_
  have h := tree{name}_mass
  have h' : (((tree{name}.toCTree.gridMassQ ⟨0, 1, 0, 4⟩ + 64 / 16777216 : ℚ)) : ℝ) ≤
      (cellMassBudget : ℝ) := by exact_mod_cast h
  push_cast at h'
  have e : ((gridN : ℝ)) = 16777216 := by unfold gridN; norm_num
  rw [e]
  exact h'

end MtlxSpec.LobeError
"""
    if MUZ:
        text = text.replace("MtlxSpec.Extension.FloatEnergy", "MtlxSpec.Extension.FloatTreeZ")
        text = text.replace(".check params", ".checkZ params").replace(": FloatCellData where", ": FloatCellDataZ where")
        text = text.replace("floatBad_mass_le data", "floatBadZ_mass_le data")
        text = re.sub(r"floatGood (data\w+) p", r"floatGood \1.toFloatCellData p", text)
        text = text.replace("  hF := hF{0}\n".format(name), "  hF := hF{0}\n  hvx0 := by decide +kernel\n  hvz1 := by decide +kernel\n".format(name))
    if MU1:
        text = text.replace("cellMassBudget", "(7 / 20000 : ℚ)").replace("import MtlxSpec.Extension.FloatEnergy", "import MtlxSpec.Extension.EnergyBeta").replace("  exact h'\n", "  have e2 : (((7 / 20000 : ℚ)) : ℝ) = 7 / 20000 := by norm_num\n  rw [e2]; exact h'\n")
    if TOL19:
        text = text.replace("MtlxSpec.Extension.FloatEnergy", "MtlxSpec.Extension.Float19")
        text = text.replace(".check params", ".check19 params").replace("certifyStretchedView ", "certifyStretchedView19 ")
        text = text.replace(": FloatCellData where", ": FloatCellData19 where").replace("floatGood data", "floatGood19 data")
        text = text.replace("floatBad_mass_le data", "floatBad_mass_le19 data").replace("+ 64 / 16777216", "+ 128 / 16777216")
        text = text.replace("grid mass + 64/N", "grid mass + 128/N (2^-19 chain)")
    return text


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--all"); ap.add_argument("--target", type=float, default=1.2e-4)
    ap.add_argument("--only", default=None); ap.add_argument("--tol19", action="store_true"); ap.add_argument("--mu1", action="store_true"); ap.add_argument("--muz", action="store_true")
    args = ap.parse_args()
    cells = json.loads((ROOT / "doc/validation/float_cell_params.json").read_text())["cells"]
    names = []
    global TOL19
    TOL19 = args.tol19
    want = "ok19" if args.tol19 else ("okmu1" if (args.mu1 or args.muz) else "ok")
    global MU1, MUZ
    MU1 = args.mu1; MUZ = args.muz
    for c in cells:
        if c["status"] != want:
            continue
        nm = f"F{G.cname(Q(c['alpha']).limit_denominator(100))}M{G.cname(Q(c['mu']).limit_denominator(100))}" + ("Z" if MUZ else "")
        if args.only and args.only != nm:
            continue
        P = cell_params(c["alpha_bits"], c["sv_bits"], c["mu_bits"])
        t, stats, area, gm = build(P, Q(args.target))
        print(nm, stats, "area/3", float(area / 3), "total", float(gm) + (128 if TOL19 else 64) / 16777216, flush=True)
        if args.all:
            (Path(args.all) / (f"FloatCell19{nm}.lean" if TOL19 else (f"FloatCellZ{nm}.lean" if MUZ else (f"FloatCellMu1{nm}.lean" if MU1 else f"FloatCell{nm}.lean")))).write_text(lean_module(nm, c, P, t, stats, area, gm))
        names.append(nm)
    if args.all and not args.only and MUZ:
        imports = "\n".join(f"import MtlxSpec.Extension.FloatCellZ{n}" for n in names)
        lst = ", ".join(f"data{n}" for n in names)
        cases = "\n".join(f"  · exact floatCell{n}_bound" for n in names)
        rc = " | ".join("rfl" for _ in names)
        (Path(args.all) / "FloatCellZAll.lean").write_text(
            f"import Mathlib\n{imports}\n\n/-!\nGENERATED by gen_float_cell_tree.py --muz --all (do not edit).\n"
            f"`floatCellsZ_bound`: float-bad grid mass of the head-on cells (z-component transfer) is within\n"
            f"`cellMassBudget`; feed `.toFloatCellData` to `sampling_energy_float`.\n-/\n"
            f"set_option maxHeartbeats 0\nnamespace MtlxSpec.LobeError\n\n"
            f"def floatCellsZ : List FloatCellDataZ := [{lst}]\n\n"
            f"theorem floatCellsZ_length : floatCellsZ.length = {len(names)} := rfl\n\n"
            f"theorem floatCellsZ_bound : ∀ D ∈ floatCellsZ,\n"
            f"    (gridMeasure {{p | ¬ floatGood D.toFloatCellData p}}).toReal ≤ (cellMassBudget : ℝ) := by\n"
            f"  intro D hD\n"
            f"  simp only [floatCellsZ, List.mem_cons, List.not_mem_nil, or_false] at hD\n"
            f"  rcases hD with {rc}\n"
            f"{cases}\n\nend MtlxSpec.LobeError\n")
    elif args.all and not args.only and MU1:
        imports = "\n".join(f"import MtlxSpec.Extension.FloatCellMu1{n}" for n in names)
        lst = ", ".join(f"data{n}" for n in names)
        cases = "\n".join(f"  · exact floatCell{n}_bound" for n in names)
        rc = " | ".join("rfl" for _ in names)
        (Path(args.all) / "FloatCellMu1All.lean").write_text(
            f"import Mathlib\n{imports}\n\n/-!\nGENERATED by gen_float_cell_tree.py --mu1 --all (do not edit).\n"
            f"`floatCellsMu1_bound`: float-bad grid mass of the head-on cells is within `7/20000`;\n"
            f"feed it to `sampling_energy_float_beta` with `β = 7/20000`.\n-/\n"
            f"set_option maxHeartbeats 0\nnamespace MtlxSpec.LobeError\n\n"
            f"def floatCellsMu1 : List FloatCellData := [{lst}]\n\n"
            f"theorem floatCellsMu1_length : floatCellsMu1.length = {len(names)} := rfl\n\n"
            f"theorem floatCellsMu1_bound : ∀ D ∈ floatCellsMu1,\n"
            f"    (gridMeasure {{p | ¬ floatGood D p}}).toReal ≤ ((7 / 20000 : ℚ) : ℝ) := by\n"
            f"  intro D hD\n"
            f"  simp only [floatCellsMu1, List.mem_cons, List.not_mem_nil, or_false] at hD\n"
            f"  rcases hD with {rc}\n"
            f"{cases}\n\nend MtlxSpec.LobeError\n")
    elif args.all and not args.only and TOL19:
        imports = "\n".join(f"import MtlxSpec.Extension.FloatCell19{n}" for n in names)
        lst = ", ".join(f"data{n}" for n in names)
        cases = "\n".join(f"  · exact floatCell{n}_bound" for n in names)
        rc = " | ".join("rfl" for _ in names)
        (Path(args.all) / "FloatCell19All.lean").write_text(
            f"import Mathlib\n{imports}\n\n/-!\nGENERATED by gen_float_cell_tree.py --tol19 --all (do not edit).\n"
            f"`floatCells19_bound`: float-bad grid mass of the 2^-19-certified cells is within `cellMassBudget`;\n"
            f"feed it to `sampling_energy_float19`.\n-/\n"
            f"set_option maxHeartbeats 0\nnamespace MtlxSpec.LobeError\n\n"
            f"def floatCells19 : List FloatCellData19 := [{lst}]\n\n"
            f"theorem floatCells19_length : floatCells19.length = {len(names)} := rfl\n\n"
            f"theorem floatCells19_bound : ∀ D ∈ floatCells19,\n"
            f"    (gridMeasure {{p | ¬ floatGood19 D p}}).toReal ≤ (cellMassBudget : ℝ) := by\n"
            f"  intro D hD\n"
            f"  simp only [floatCells19, List.mem_cons, List.not_mem_nil, or_false] at hD\n"
            f"  rcases hD with {rc}\n"
            f"{cases}\n\nend MtlxSpec.LobeError\n")
    elif args.all and not args.only:
        imports = "\n".join(f"import MtlxSpec.Extension.FloatCell{n}" for n in names)
        lst = ", ".join(f"data{n}" for n in names)
        cases = "\n".join(f"  · exact floatCell{n}_bound" for n in names)
        rc = " | ".join("rfl" for _ in names)
        (Path(args.all) / "FloatCellAll.lean").write_text(
            f"import Mathlib\n{imports}\n\n/-!\nGENERATED by gen_float_cell_tree.py --all (do not edit).\n"
            f"`floatCells_bound`: every certified float cell's float-bad grid mass is within `cellMassBudget`;\n"
            f"feed `floatCells_bound D hD` to `sampling_energy_float D`.\n-/\n"
            f"set_option maxHeartbeats 0\nnamespace MtlxSpec.LobeError\n\n"
            f"def floatCells : List FloatCellData := [{lst}]\n\n"
            f"theorem floatCells_length : floatCells.length = {len(names)} := rfl\n\n"
            f"theorem floatCells_bound : ∀ D ∈ floatCells,\n"
            f"    (gridMeasure {{p | ¬ floatGood D p}}).toReal ≤ (cellMassBudget : ℝ) := by\n"
            f"  intro D hD\n"
            f"  simp only [floatCells, List.mem_cons, List.not_mem_nil, or_false] at hD\n"
            f"  rcases hD with {rc}\n"
            f"{cases}\n\nend MtlxSpec.LobeError\n")

if __name__ == "__main__":
    main()
