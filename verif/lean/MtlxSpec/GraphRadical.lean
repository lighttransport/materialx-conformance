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

/-- Strict comparison in the other direction, valid also for negative radicands. -/
def ratGtRoot (r q : ℚ) : Bool := decide (0 < r ∧ q < r * r)

theorem ratGtRoot_correct (r q : ℚ) :
    ratGtRoot r q = true ↔ Real.sqrt q < (r : ℝ) := by
  by_cases hr : 0 < r
  · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [Real.sqrt_lt' hr']
    simp only [ratGtRoot, decide_eq_true_eq, hr, true_and]
    norm_cast
    simp [pow_two]
  · have hr' : (r : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hr)
    simp [ratGtRoot, hr, not_lt_of_ge (le_trans hr' (Real.sqrt_nonneg _))]

def rootGtRoot (q r : ℚ) : Bool := decide (max 0 r < max 0 q)

theorem rootGtRoot_correct (q r : ℚ) :
    rootGtRoot q r = true ↔ Real.sqrt r < Real.sqrt q := by
  have hq : Real.sqrt (max 0 (q : ℝ)) = Real.sqrt q := by
    by_cases h : 0 ≤ (q : ℝ)
    · simp [max_eq_right h]
    · simp [max_eq_left (le_of_not_ge h), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  have hr : Real.sqrt (max 0 (r : ℝ)) = Real.sqrt r := by
    by_cases h : 0 ≤ (r : ℝ)
    · simp [max_eq_right h]
    · simp [max_eq_left (le_of_not_ge h), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  rw [← hq, ← hr, Real.sqrt_lt_sqrt_iff (le_max_left _ _)]
  simp only [rootGtRoot, decide_eq_true_eq]
  exact_mod_cast Iff.rfl

/-- Compare scalar values without approximating irrational roots. -/
def radicalGt : RadicalVal → RadicalVal → Option Bool
  | .exact (.num a), .exact (.num b) => some (decide (a > b))
  | .root a, .exact (.num b) => some (rootGtRat a b)
  | .exact (.num a), .root b => some (ratGtRoot a b)
  | .root a, .root b => some (rootGtRoot a b)
  | _, _ => none

noncomputable def radicalScalar : RadicalVal → Option ℝ
  | .exact (.num a) => some a
  | .root a => some (Real.sqrt a)
  | _ => none

/-- A symbolic squared norm denotes the corresponding real magnitude. -/
theorem radicalMagnitude_correct (xs : List ℚ) :
    radicalScalar (.root ((xs.map fun x => x * x).sum)) =
      some (magnitudeR (xs.map fun x => (x : ℝ))) := by
  simp only [radicalScalar, magnitudeR, Option.some.injEq]
  congr 1
  induction xs with
  | nil => simp
  | cons a rest ih => simp [ih]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem radicalGt_correct (a b : RadicalVal) (c : Bool) (h : radicalGt a b = some c) :
    ∃ x y, radicalScalar a = some x ∧ radicalScalar b = some y ∧
      (c = true ↔ y < x) := by
  cases a with
  | exact av =>
    cases av <;> cases b with
    | exact bv =>
      cases bv <;> simp_all [radicalGt, radicalScalar] <;> subst c <;> simp [rootGtRat_correct, ratGtRoot_correct, rootGtRoot_correct]
    | root b => simp_all [radicalGt, radicalScalar] <;> subst c <;> simp [rootGtRat_correct, ratGtRoot_correct, rootGtRoot_correct]
  | root a =>
    cases b with
    | exact bv => cases bv <;> simp_all [radicalGt, radicalScalar] <;> subst c <;> simp [rootGtRat_correct, ratGtRoot_correct, rootGtRoot_correct]
    | root b => simp_all [radicalGt, radicalScalar] <;> subst c <;> simp [rootGtRat_correct, ratGtRoot_correct, rootGtRoot_correct]

def liftSrc : Src Val → Src RadicalVal
  | .val v => .val (.exact v)
  | .node n o => .node n o
  | .iface n => .iface n

def liftGraph (g : List (GNode Val)) : List (GNode RadicalVal) :=
  g.map fun n => ⟨n.name, n.op, n.ins.map fun p => (p.1, liftSrc p.2)⟩

def exactArgs (args : List (Str × RadicalVal)) : Option (List (Str × Val)) :=
  allSome (fun p => match p.2 with | .exact v => some (p.1, v) | .root _ => none) args

/-- Values accepted by the declared conditional output type. -/
def radicalHasType (v : RadicalVal) (ty : Str) : Bool :=
  match v with
  | .exact x => x.hasType (Ty.ofString (String.ofList ty))
  | .root _ => ty == ("float" : Str)

/-- Partial exact semantics: unsupported irrational operations return `none`. -/
def radicalSem (lib : List NodeDef) (base : Sem Val) : Sem RadicalVal := fun op args out => do
  let nd ← lib.find? (·.name == op)
  let ty := nd.outType lib
  match exactArgs args with
  | none =>
    if nd.node == ("ifgreater" : Str) || nd.node == ("ifgreatereq" : Str) ||
        nd.node == ("ifequal" : Str) then do
      let x ← args.lookup ("value1" : Str)
      let y ← args.lookup ("value2" : Str)
      let gt ← radicalGt x y
      let lt ← radicalGt y x
      let chosen := if nd.node == ("ifgreater" : Str) then gt
        else if nd.node == ("ifgreatereq" : Str) then !lt else !gt && !lt
      if ty == ("boolean" : Str) then some (.exact (.bool chosen)) else do
        let a ← args.lookup ("in1" : Str)
        let b ← args.lookup ("in2" : Str)
        if radicalHasType a ty && radicalHasType b ty then
          some (if chosen then a else b)
        else none
    else none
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
      else if nd.node == ("magnitude" : Str) && ty == ("float" : Str) then do
        let x ← (exact.lookup ("in" : Str)).bind Val.chans
        if x.length < 2 || x.length > 4 then none else
          let q := (x.map fun a => a * a).sum
          if q ≥ 0 then some (.root q) else none
      else if nd.node == ("sqrt" : Str) && ty == ("float" : Str) then do
        let .num q ← exact.lookup ("in" : Str) | none
        if q ≥ 0 then some (.root q) else none
      else none

end MtlxSpec
