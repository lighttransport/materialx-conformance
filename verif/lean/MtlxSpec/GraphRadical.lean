import MtlxSpec.Eval
import MtlxSpec.OpsReal

namespace MtlxSpec

/-- An exact rational value or a nonnegative square root of a rational. -/
inductive RadicalVal
  | exact (v : Val)
  | root (q : ℚ)
  deriving Repr, DecidableEq

def rootGtRat (q r : ℚ) : Bool := decide (r < 0 ∨ r * r < q)

theorem rootGtRat_correct (q r : ℚ) :
    rootGtRat q r = true ↔ (r : ℝ) < Real.sqrt q := by
  by_cases hr : 0 ≤ r
  · have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
    rw [Real.lt_sqrt hr']
    simp only [rootGtRat, decide_eq_true_eq, not_lt.mpr hr, false_or]
    norm_cast
    simp [pow_two]
  · have hr' : (r : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hr)
    simp [rootGtRat, lt_of_not_ge hr, lt_of_lt_of_le hr' (Real.sqrt_nonneg _)]

def liftSrc : Src Val → Src RadicalVal
  | .val v => .val (.exact v)
  | .node n o => .node n o
  | .iface n => .iface n

def liftGraph (g : List (GNode Val)) : List (GNode RadicalVal) :=
  g.map fun n => ⟨n.name, n.op, n.ins.map fun p => (p.1, liftSrc p.2)⟩

def exactArgs (args : List (Str × RadicalVal)) : Option (List (Str × Val)) :=
  allSome (fun p => match p.2 with | .exact v => some (p.1, v) | .root _ => none) args

def radicalSem (lib : List NodeDef) (base : Sem Val) : Sem RadicalVal := fun op args out => do
  let nd ← lib.find? (·.name == op)
  let ty := nd.outType lib
  if nd.node == ("ifgreater" : Str) && ty == ("float" : Str) then
    match args.lookup ("value1" : Str), args.lookup ("value2" : Str) with
    | some (.root q), some (.exact (.num r)) =>
      let .exact (.num x) ← args.lookup ("in1" : Str) | none
      let .exact (.num y) ← args.lookup ("in2" : Str) | none
      some (.exact (.num (if rootGtRat q r then x else y)))
    | _, _ => (base op (← exactArgs args) out).map .exact
  else
    match exactArgs args with
    | none => none
    | some exact =>
      match base op exact out with
      | some v => some (.exact v)
      | none =>
        if nd.node == ("distance" : Str) && ty == ("float" : Str) then do
          let x ← (exact.lookup ("in1" : Str)).bind Val.chans
          let y ← (exact.lookup ("in2" : Str)).bind Val.chans
          if x.length ≠ y.length then none else
            let delta := List.zipWith (· - ·) x y
            let q := dotQ delta delta
            if q ≥ 0 then some (.root q) else none
        else if nd.node == ("sqrt" : Str) && ty == ("float" : Str) then do
          let .num q ← exact.lookup ("in" : Str) | none
          if q ≥ 0 then some (.root q) else none
        else none

end MtlxSpec
