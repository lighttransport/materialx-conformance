import MtlxSpec.RationalRangeWitness

namespace MtlxSpec.Certified
open Binary32
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Parent references are compact indices rather than recursively compared
expression trees. Program nodes separately carry checked semantic identities. -/
inductive RangeOp where
  | var : Nat → RangeOp
  | lit : Bits → RangeOp
  | neg : Nat → RangeOp
  | add : Nat → Nat → RangeOp
  | sub : Nat → Nat → RangeOp
  | mul : Nat → Nat → RangeOp
  | square : Nat → RangeOp
  | inv : Nat → RangeOp
  | divide : Nat → Nat → RangeOp
  | sqrt : Nat → RangeOp
  | nonneg : Nat → RangeOp
  | ifLE0 : Nat → Nat → Nat → RangeOp
  deriving Repr, DecidableEq

noncomputable def RangeOp.real (input values : Nat → ℝ) : RangeOp → ℝ
  | .var n => input n
  | .lit b => (value b:ℝ)
  | .neg a => -(values a)
  | .add a b => values a+values b
  | .sub a b => values a-values b
  | .mul a b => values a*values b
  | .square a => values a*values a
  | .inv a => 1/values a
  | .divide a b => values a/values b
  | .sqrt a => Real.sqrt (values a)
  | .nonneg a => max 0 (values a)
  | .ifLE0 c a b => if values c ≤ 0 then values a else values b

abbrev IndexedRangeCache := Nat → Option IntegralBounds

def RangeOp.range (box : Nat → IntegralBounds) (cache : IndexedRangeCache)
    (candidate : IntegralBounds) : RangeOp → Option IntegralBounds
  | .var n => acceptRationalRange candidate (rationalRangeSubset candidate (box n))
  | .lit b => acceptRationalRange candidate (rationalRangePoint candidate (value b))
  | .neg a => do let x ← cache a; acceptRationalRange candidate (rationalRangeNeg candidate x)
  | .add a b => do
      let x ← cache a; let y ← cache b; acceptRationalRange candidate (rationalRangeAdd candidate x y)
  | .sub a b => do
      let x ← cache a; let y ← cache b; acceptRationalRange candidate (rationalRangeSub candidate x y)
  | .mul a b => do
      let x ← cache a; let y ← cache b; acceptRationalRange candidate (rationalRangeMul candidate x y)
  | .square a => do let x ← cache a; acceptRationalRange candidate (rationalRangeSquare candidate x)
  | .inv a => do let x ← cache a; acceptRationalRange candidate (rationalRangeInv candidate x)
  | .divide a b => do
      let x ← cache a; let y ← cache b; acceptRationalRange candidate (rationalRangeDiv candidate x y)
  | .sqrt a => do let x ← cache a; acceptRationalRange candidate (rationalRangeSqrt candidate x)
  | .nonneg a => do let x ← cache a; acceptRationalRange candidate (rationalRangeNonneg candidate x)
  | .ifLE0 c a b => do
      let cond ← cache c
      if cond.upper ≤ 0 then do
        let x ← cache a; acceptRationalRange candidate (rationalRangeSubset candidate x)
      else if 0 < cond.lower then do
        let y ← cache b; acceptRationalRange candidate (rationalRangeSubset candidate y)
      else do
        let x ← cache a; let y ← cache b
        acceptRationalRange candidate (rationalRangeSubset candidate x && rationalRangeSubset candidate y)

def IndexedRangeCache.Sound (cache : IndexedRangeCache) (values : Nat → ℝ) : Prop :=
  ∀ i r, cache i = some r → r.Contains (values i)

theorem RangeOp.range_sound (op : RangeOp) (box : Nat → IntegralBounds)
    (cache : IndexedRangeCache) (candidate out : IntegralBounds) (input values : Nat → ℝ)
    (hb : ∀ n, (box n).Contains (input n)) (hc : cache.Sound values)
    (h : op.range box cache candidate = some out) : out.Contains (op.real input values) := by
  cases op with
  | var n =>
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeSubset_sound _ _ _ (hb n) hh
  | lit b =>
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangePoint_sound _ _ hh
  | neg a =>
    obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeNeg_sound _ _ _ (hc a x hx) hh
  | add a b =>
    obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeAdd_sound _ _ _ _ _ (hc a x hx) (hc b y hy) hh
  | sub a b =>
    obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeSub_sound _ _ _ _ _ (hc a x hx) (hc b y hy) hh
  | mul a b =>
    obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeMul_sound _ _ _ _ _ (hc a x hx) (hc b y hy) hh
  | square a =>
    obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeSquare_sound _ _ _ (hc a x hx) hh
  | inv a =>
    obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeInv_sound _ _ _ (hc a x hx) hh
  | divide a b =>
    obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeDiv_sound _ _ _ _ _ (hc a x hx) (hc b y hy) hh
  | sqrt a =>
    obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeSqrt_sound _ _ _ (hc a x hx) hh
  | nonneg a =>
    obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeNonneg_sound _ _ _ (hc a x hx) hh
  | ifLE0 c a b =>
    obtain ⟨cond,hcond,h⟩ := bindSome_exists _ _ _ h
    have hcondr := hc c cond hcond
    split_ifs at h with hle hgt
    · obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
      obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
      have hz : values c ≤ 0 := hcondr.2.trans (by exact_mod_cast hle)
      simpa only [RangeOp.real,if_pos hz] using rationalRangeSubset_sound candidate x _ (hc a x hx) hh
    · obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
      obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
      have hz : ¬ values c ≤ 0 := not_le.mpr (lt_of_lt_of_le (by exact_mod_cast hgt) hcondr.1)
      simpa only [RangeOp.real,if_neg hz] using rationalRangeSubset_sound candidate y _ (hc b y hy) hh
    · obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
      obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
      obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
      have hboth : rationalRangeSubset candidate x = true ∧ rationalRangeSubset candidate y = true := by
        simpa only [Bool.and_eq_true] using hh
      by_cases hz : values c ≤ 0
      · simpa only [RangeOp.real,if_pos hz] using rationalRangeSubset_sound candidate x _ (hc a x hx) hboth.1
      · simpa only [RangeOp.real,if_neg hz] using rationalRangeSubset_sound candidate y _ (hc b y hy) hboth.2

/-- Node identities are kernel-checked once and shared across all numerical
witnesses using the same physical expression program. -/
structure RangeProgramNode (expressions : Nat → Expr) (index : Nat) where
  op : RangeOp
  agrees : ∀ input : Nat → ℝ, (expressions index).real input =
    op.real input (fun i => (expressions i).real input)

structure RangeProgram where
  expressions : Nat → Expr
  node : (i : Nat) → Option (RangeProgramNode expressions i)

abbrev IndexedRangeWitness := List (Nat × IntegralBounds)

def evalIndexedRangeWitness (program : RangeProgram) (box : Nat → IntegralBounds) :
    IndexedRangeWitness → IndexedRangeCache → IndexedRangeCache
  | [],cache => cache
  | (index,candidate)::rest,cache =>
      let result := do
        let node ← program.node index
        node.op.range box cache candidate
      evalIndexedRangeWitness program box rest (fun i => if i=index then result else cache i)

theorem evalIndexedRangeWitness_sound (program : RangeProgram) (box : Nat → IntegralBounds)
    (code : IndexedRangeWitness) (cache : IndexedRangeCache) (input : Nat → ℝ)
    (hb : ∀ n, (box n).Contains (input n))
    (hc : cache.Sound (fun i => (program.expressions i).real input)) :
    (evalIndexedRangeWitness program box code cache).Sound
      (fun i => (program.expressions i).real input) := by
  induction code generalizing cache with
  | nil => exact hc
  | cons head rest ih =>
    obtain ⟨index,candidate⟩ := head
    apply ih
    intro i out hi
    dsimp only [evalIndexedRangeWitness] at hi
    split_ifs at hi with heq
    · subst i
      obtain ⟨node,hn,h⟩ := bindSome_exists _ _ _ hi
      have hs := RangeOp.range_sound node.op box cache candidate out input _ hb hc h
      rwa [← node.agrees input] at hs
    · exact hc i out hi

def checkIndexedRangeWitness (program : RangeProgram) (box : Nat → IntegralBounds)
    (code : IndexedRangeWitness) (target : Nat) : Option IntegralBounds :=
  evalIndexedRangeWitness program box code (fun _ => none) target

theorem checkIndexedRangeWitness_sound (program : RangeProgram) (box : Nat → IntegralBounds)
    (code : IndexedRangeWitness) (target : Nat) (out : IntegralBounds)
    (h : checkIndexedRangeWitness program box code target = some out) (input : Nat → ℝ)
    (hb : ∀ n, (box n).Contains (input n)) :
    out.Contains ((program.expressions target).real input) :=
  evalIndexedRangeWitness_sound program box code (fun _ => none) input hb
    (by intro i r h; cases h) target out h

theorem Expr.nonneg_real (c : Expr) (input : Nat → ℝ) :
    (Expr.ifLE0 c exprZero c).real input = max 0 (c.real input) := by
  simp only [Expr.real,exprZero_real]
  split_ifs with hz
  · exact (max_eq_left hz).symm
  · exact (max_eq_right (le_of_not_ge hz)).symm

end MtlxSpec.Certified
