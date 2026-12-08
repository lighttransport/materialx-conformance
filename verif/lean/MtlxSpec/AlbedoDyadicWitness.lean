import MtlxSpec.AlbedoCachedWitness

/-!
# Dyadic albedo certificates: the same check with integer arithmetic

Every bound in an albedo range witness is an endpoint of a binary32 enclosure, so it is a
dyadic rational. The rational checker (`RationalRangeWitness`) normalizes each `Rat`
operation with a gcd, and elaborating `((n : Rat) / d)` literals runs typeclass inference
for every number. Both dominate the cost of a certificate.

This module stores a bound as its integer numerator over the fixed scale `2^61`
(`DBounds`) and checks the frequent operations (negation, sums, products, squares, hulls)
with integer comparisons only: a product check `lo ≤ x y` becomes `lo · 2^61 ≤ x y`.
Rare operations (literal, variable, inverse, division, square root) reuse the rational check
on the converted bounds.

Why `2^61` and not `2^149`, which would hold every binary32 value exactly: the kernel hashes
a natural literal by its low machine word, so numerators over `2^149` (whose low 64 bits are
all zero) collide in its caches, and a cell then costs about 6x the rational check instead
of half of it. Generated witnesses use at most `2^44`; the converter widens the rare bound
that needs a finer scale (the `-2^-149` lower sentinels) outward, and the kernel re-checks
the widened witness.

The bridge is an equality, not an implication: `checkRationalRangeWitness_toQ` proves that
the rational checker on the converted witness returns exactly the converted result of the
dyadic checker. Each certificate wrapper keeps that equality
(`checkDyadicAlbedoCertificate_eq`, `checkDyadicIsotropicAlbedoCertificate_eq`), so a dyadic
certificate accepted by `decide +kernel` is a rational certificate accepted by the existing
checker. All soundness theorems then apply unchanged.
-/
namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- `2^61` as a raw literal: under Mathlib, `2 ^ 61` elaborates through `Monoid.npow`,
which the kernel unfolds at every use instead of calling its accelerated `Nat.pow`. -/
def dyadicDen : Int := Int.ofNat (nat_lit 2305843009213693952)

/-- `2^61` as a rational, built from the kernel-accelerated natural power (a `Rat` power
would be unfolded into 61 normalized multiplications at every use). -/
def dyadicDenQ : Rat := ((nat_lit 2305843009213693952 : Nat) : Rat)

theorem dyadicDenQ_pos : 0 < dyadicDenQ := by unfold dyadicDenQ; positivity

theorem dyadicDen_cast : ((dyadicDen : Int) : Rat) = dyadicDenQ := by
  unfold dyadicDen dyadicDenQ; rfl

theorem dyadicDenQ_eq : dyadicDenQ = (2 : Rat) ^ 61 := by unfold dyadicDenQ; norm_num

/-- Value of a numerator at the dyadic scale. -/
def dq (n : Int) : Rat := (n : Rat) / dyadicDenQ

structure DBounds where
  lower : Int
  upper : Int
  deriving Repr, DecidableEq

def DBounds.toQ (d : DBounds) : IntegralBounds := ⟨dq d.lower, dq d.upper⟩

/-! ## Scaling lemmas -/

theorem dq_le_iff (x y : Int) : dq x ≤ dq y ↔ x ≤ y := by
  unfold dq; rw [div_le_div_iff_of_pos_right dyadicDenQ_pos]; exact_mod_cast Iff.rfl

theorem dq_lt_iff (x y : Int) : dq x < dq y ↔ x < y := by
  unfold dq; rw [div_lt_div_iff_of_pos_right dyadicDenQ_pos]; exact_mod_cast Iff.rfl

theorem dq_zero : dq 0 = 0 := by simp [dq]

theorem dq_le_zero (x : Int) : dq x ≤ 0 ↔ x ≤ 0 := by rw [← dq_zero, dq_le_iff]
theorem zero_le_dq (x : Int) : 0 ≤ dq x ↔ 0 ≤ x := by rw [← dq_zero, dq_le_iff]
theorem zero_lt_dq (x : Int) : 0 < dq x ↔ 0 < x := by rw [← dq_zero, dq_lt_iff]

theorem dq_add (x y : Int) : dq x + dq y = dq (x + y) := by unfold dq; push_cast; ring
theorem dq_sub (x y : Int) : dq x - dq y = dq (x - y) := by unfold dq; push_cast; ring
theorem dq_neg (x : Int) : -dq x = dq (-x) := by unfold dq; push_cast; ring

theorem dq_le_mul_iff (o x y : Int) : dq o ≤ dq x * dq y ↔ o * dyadicDen ≤ x * y := by
  have hd := dyadicDenQ_pos
  unfold dq
  rw [div_mul_div_comm, div_le_div_iff₀ hd (by positivity)]
  rw [show (o : Rat) * (dyadicDenQ * dyadicDenQ) = ((o * dyadicDen : Int) : Rat) * dyadicDenQ by
    push_cast; rw [dyadicDen_cast]; ring]
  rw [mul_le_mul_iff_of_pos_right hd]
  exact_mod_cast Iff.rfl

theorem mul_le_dq_iff (o x y : Int) : dq x * dq y ≤ dq o ↔ x * y ≤ o * dyadicDen := by
  have hd := dyadicDenQ_pos
  unfold dq
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hd]
  rw [show (o : Rat) * (dyadicDenQ * dyadicDenQ) = ((o * dyadicDen : Int) : Rat) * dyadicDenQ by
    push_cast; rw [dyadicDen_cast]; ring]
  rw [mul_le_mul_iff_of_pos_right hd]
  exact_mod_cast Iff.rfl

theorem dq_max_zero (x : Int) : max 0 (dq x) = dq (max 0 x) := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, max_eq_right ((zero_le_dq x).2 h)]
  · rw [max_eq_left h, max_eq_left ((dq_le_zero x).2 h), dq_zero]

/-! ## Integer checks, each equal to the rational check on the converted bounds -/

def dSubset (o a : DBounds) : Bool := decide (o.lower ≤ a.lower ∧ a.upper ≤ o.upper)
def dNeg (o a : DBounds) : Bool := decide (o.lower ≤ -a.upper ∧ -a.lower ≤ o.upper)
def dAdd (o a b : DBounds) : Bool :=
  decide (o.lower ≤ a.lower + b.lower ∧ a.upper + b.upper ≤ o.upper)
def dSub (o a b : DBounds) : Bool :=
  decide (o.lower ≤ a.lower - b.upper ∧ a.upper - b.lower ≤ o.upper)
def dProd (o : DBounds) (x y : Int) : Bool :=
  decide (o.lower * dyadicDen ≤ x * y ∧ x * y ≤ o.upper * dyadicDen)
def dMul (o a b : DBounds) : Bool :=
  dProd o a.lower b.lower && dProd o a.lower b.upper && dProd o a.upper b.lower &&
    dProd o a.upper b.upper
def dSquare (o a : DBounds) : Bool :=
  decide ((o.lower ≤ 0 ∨ (0 ≤ a.lower ∧ o.lower * dyadicDen ≤ a.lower * a.lower) ∨
      (a.upper ≤ 0 ∧ o.lower * dyadicDen ≤ a.upper * a.upper)) ∧
    a.lower * a.lower ≤ o.upper * dyadicDen ∧ a.upper * a.upper ≤ o.upper * dyadicDen)
def dNonneg (o a : DBounds) : Bool :=
  decide (o.lower ≤ max 0 a.lower ∧ max 0 a.upper ≤ o.upper)

/-! ### Mixed and reciprocal checks, still integer-only -/

theorem dq_le_rat_iff (x : Int) (r : Rat) : dq x ≤ r ↔ x * r.den ≤ r.num * dyadicDen := by
  have hd := dyadicDenQ_pos
  have hr : (0 : Rat) < r.den := by exact_mod_cast r.den_pos
  conv_lhs => rw [← Rat.num_div_den r]
  unfold dq
  rw [div_le_div_iff₀ hd hr, ← dyadicDen_cast]
  exact_mod_cast Iff.rfl

theorem rat_le_dq_iff (x : Int) (r : Rat) : r ≤ dq x ↔ r.num * dyadicDen ≤ x * r.den := by
  have hd := dyadicDenQ_pos
  have hr : (0 : Rat) < r.den := by exact_mod_cast r.den_pos
  conv_lhs => rw [← Rat.num_div_den r]
  unfold dq
  rw [div_le_div_iff₀ hr hd, ← dyadicDen_cast]
  exact_mod_cast Iff.rfl

/-- `dq o ≤ dq x / dq y` (with `x / 0 = 0`), cross-multiplied by the sign of `y`. -/
def dDivLe (o x y : Int) : Prop :=
  (0 < y ∧ o * y ≤ x * dyadicDen) ∨ (y < 0 ∧ x * dyadicDen ≤ o * y) ∨ (y = 0 ∧ o ≤ 0)

def dDivGe (o x y : Int) : Prop :=
  (0 < y ∧ x * dyadicDen ≤ o * y) ∨ (y < 0 ∧ o * y ≤ x * dyadicDen) ∨ (y = 0 ∧ 0 ≤ o)

/-- Boolean forms with plain `if`s, so the kernel never reduces through a tactic-built
`Decidable` instance. -/
def dDivLeB (o x y : Int) : Bool :=
  if 0 < y then decide (o * y ≤ x * dyadicDen)
  else if y < 0 then decide (x * dyadicDen ≤ o * y) else decide (o ≤ 0)

def dDivGeB (o x y : Int) : Bool :=
  if 0 < y then decide (x * dyadicDen ≤ o * y)
  else if y < 0 then decide (o * y ≤ x * dyadicDen) else decide (0 ≤ o)

theorem dDivLeB_iff (o x y : Int) : dDivLeB o x y = true ↔ dDivLe o x y := by
  unfold dDivLeB dDivLe
  rcases lt_trichotomy y 0 with h | rfl | h
  · simp [h, not_lt.mpr h.le, h.ne]
  · simp
  · simp [h, not_lt.mpr h.le, h.ne']

theorem dDivGeB_iff (o x y : Int) : dDivGeB o x y = true ↔ dDivGe o x y := by
  unfold dDivGeB dDivGe
  rcases lt_trichotomy y 0 with h | rfl | h
  · simp [h, not_lt.mpr h.le, h.ne]
  · simp
  · simp [h, not_lt.mpr h.le, h.ne']

theorem dq_div (x y : Int) (hy : y ≠ 0) : dq x * (1 / dq y) = (x : Rat) / y := by
  have hd := dyadicDenQ_pos.ne'
  have hy' : (y : Rat) ≠ 0 := by exact_mod_cast hy
  unfold dq; field_simp

theorem dq_le_div_iff (o x y : Int) : dq o ≤ dq x * (1 / dq y) ↔ dDivLe o x y := by
  have hd := dyadicDenQ_pos
  unfold dDivLe
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [dq_div x y hy.ne]
    have hy' : (y : Rat) < 0 := by exact_mod_cast hy
    unfold dq
    rw [show (x : Rat) / y = (-x) / (-y) by rw [neg_div_neg_eq], div_le_div_iff₀ hd (by linarith)]
    constructor
    · intro h; right; left; refine ⟨hy, ?_⟩
      have : ((x * dyadicDen : Int) : Rat) ≤ ((o * y : Int) : Rat) := by
        push_cast; rw [dyadicDen_cast]; linarith
      exact_mod_cast this
    · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · omega
      · have : ((x * dyadicDen : Int) : Rat) ≤ ((o * y : Int) : Rat) := by exact_mod_cast h
        push_cast at this; rw [dyadicDen_cast] at this; linarith
      · omega
  · simp only [dq_zero, div_zero, mul_zero, lt_irrefl, false_and, true_and,
      false_or, dq_le_zero]
  · rw [dq_div x y hy.ne']
    have hy' : (0 : Rat) < y := by exact_mod_cast hy
    unfold dq
    rw [div_le_div_iff₀ hd hy']
    constructor
    · intro h; left; refine ⟨hy, ?_⟩
      have : ((o * y : Int) : Rat) ≤ ((x * dyadicDen : Int) : Rat) := by
        push_cast; rw [dyadicDen_cast]; linarith
      exact_mod_cast this
    · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · have : ((o * y : Int) : Rat) ≤ ((x * dyadicDen : Int) : Rat) := by exact_mod_cast h
        push_cast at this; rw [dyadicDen_cast] at this; linarith
      · omega
      · omega

theorem div_le_dq_iff (o x y : Int) : dq x * (1 / dq y) ≤ dq o ↔ dDivGe o x y := by
  have hd := dyadicDenQ_pos
  unfold dDivGe
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [dq_div x y hy.ne]
    have hy' : (y : Rat) < 0 := by exact_mod_cast hy
    unfold dq
    rw [show (x : Rat) / y = (-x) / (-y) by rw [neg_div_neg_eq], div_le_div_iff₀ (by linarith) hd]
    constructor
    · intro h; right; left; refine ⟨hy, ?_⟩
      have : ((o * y : Int) : Rat) ≤ ((x * dyadicDen : Int) : Rat) := by
        push_cast; rw [dyadicDen_cast]; linarith
      exact_mod_cast this
    · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · omega
      · have : ((o * y : Int) : Rat) ≤ ((x * dyadicDen : Int) : Rat) := by exact_mod_cast h
        push_cast at this; rw [dyadicDen_cast] at this; linarith
      · omega
  · simp only [dq_zero, div_zero, mul_zero, lt_irrefl, false_and, true_and,
      false_or, zero_le_dq]
  · rw [dq_div x y hy.ne']
    have hy' : (0 : Rat) < y := by exact_mod_cast hy
    unfold dq
    rw [div_le_div_iff₀ hy' hd]
    constructor
    · intro h; left; refine ⟨hy, ?_⟩
      have : ((x * dyadicDen : Int) : Rat) ≤ ((o * y : Int) : Rat) := by
        push_cast; rw [dyadicDen_cast]; linarith
      exact_mod_cast this
    · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · have : ((x * dyadicDen : Int) : Rat) ≤ ((o * y : Int) : Rat) := by exact_mod_cast h
        push_cast at this; rw [dyadicDen_cast] at this; linarith
      · omega
      · omega

theorem one_div_dq (y : Int) : 1 / dq y = dq dyadicDen * (1 / dq y) := by
  have : dq dyadicDen = 1 := by
    unfold dq; rw [dyadicDen_cast]; exact div_self dyadicDenQ_pos.ne'
  rw [this, one_mul]

theorem dq_le_inv_iff (o y : Int) : dq o ≤ 1 / dq y ↔ dDivLe o dyadicDen y := by
  rw [one_div_dq]; exact dq_le_div_iff _ _ _

theorem inv_le_dq_iff (o y : Int) : 1 / dq y ≤ dq o ↔ dDivGe o dyadicDen y := by
  rw [one_div_dq]; exact div_le_dq_iff _ _ _

def dVar (c : DBounds) (b : IntegralBounds) : Bool :=
  decide (c.lower * b.lower.den ≤ b.lower.num * dyadicDen ∧
    b.upper.num * dyadicDen ≤ c.upper * b.upper.den)

def dPoint (c : DBounds) (q : Rat) : Bool :=
  decide (c.lower * q.den ≤ q.num * dyadicDen ∧ q.num * dyadicDen ≤ c.upper * q.den)

def dInv (o a : DBounds) : Bool :=
  decide (0 < a.lower ∨ a.upper < 0) && dDivLeB o.lower dyadicDen a.upper &&
    dDivGeB o.upper dyadicDen a.lower

def dDivPoint (o : DBounds) (x y : Int) : Bool :=
  dDivLeB o.lower x y && dDivGeB o.upper x y

def dDiv (o a b : DBounds) : Bool :=
  decide (0 < b.lower ∨ b.upper < 0) &&
    (dDivPoint o a.lower b.upper && dDivPoint o a.lower b.lower &&
      dDivPoint o a.upper b.upper && dDivPoint o a.upper b.lower)

def dSqrt (o a : DBounds) : Bool :=
  decide (0 ≤ o.upper ∧ (o.lower ≤ 0 ∨ o.lower * o.lower ≤ a.lower * dyadicDen) ∧
    a.upper * dyadicDen ≤ o.upper * o.upper)

theorem dVar_eq (c : DBounds) (b : IntegralBounds) : dVar c b = rationalRangeSubset c.toQ b := by
  simp only [dVar, rationalRangeSubset, DBounds.toQ, dq_le_rat_iff, rat_le_dq_iff]

theorem dPoint_eq (c : DBounds) (q : Rat) : dPoint c q = rationalRangePoint c.toQ q := by
  simp only [dPoint, rationalRangePoint, DBounds.toQ, dq_le_rat_iff, rat_le_dq_iff]

theorem dInv_eq (o a : DBounds) : dInv o a = rationalRangeInv o.toQ a.toQ := by
  rw [Bool.eq_iff_iff]
  simp only [dInv, rationalRangeInv, Bool.and_eq_true, decide_eq_true_eq, dDivLeB_iff, dDivGeB_iff]
  simp only [DBounds.toQ, dq_le_inv_iff, inv_le_dq_iff, ← dq_zero, dq_lt_iff, and_assoc]

theorem dDivPoint_eq (o : DBounds) (x y : Int) :
    dDivPoint o x y = rationalRangePoint o.toQ (dq x * (1 / dq y)) := by
  rw [Bool.eq_iff_iff]
  simp only [dDivPoint, rationalRangePoint, Bool.and_eq_true, decide_eq_true_eq, dDivLeB_iff,
    dDivGeB_iff]
  simp only [DBounds.toQ, dq_le_div_iff, div_le_dq_iff]

theorem dDiv_eq (o a b : DBounds) : dDiv o a b = rationalRangeDiv o.toQ a.toQ b.toQ := by
  simp only [dDiv, rationalRangeDiv, rationalRangeMul, DBounds.toQ, dDivPoint_eq, ← dq_zero,
    dq_lt_iff]

theorem dSqrt_eq (o a : DBounds) : dSqrt o a = rationalRangeSqrt o.toQ a.toQ := by
  simp only [dSqrt, rationalRangeSqrt, DBounds.toQ, sq, zero_le_dq, dq_le_zero, dq_le_mul_iff,
    mul_le_dq_iff]

theorem dSubset_eq (o a : DBounds) : dSubset o a = rationalRangeSubset o.toQ a.toQ := by
  simp only [dSubset, rationalRangeSubset, DBounds.toQ, dq_le_iff]

theorem dNeg_eq (o a : DBounds) : dNeg o a = rationalRangeNeg o.toQ a.toQ := by
  simp only [dNeg, rationalRangeNeg, DBounds.toQ, dq_neg, dq_le_iff]

theorem dAdd_eq (o a b : DBounds) : dAdd o a b = rationalRangeAdd o.toQ a.toQ b.toQ := by
  simp only [dAdd, rationalRangeAdd, DBounds.toQ, dq_add, dq_le_iff]

theorem dSub_eq (o a b : DBounds) : dSub o a b = rationalRangeSub o.toQ a.toQ b.toQ := by
  simp only [dSub, rationalRangeSub, DBounds.toQ, dq_sub, dq_le_iff]

theorem dProd_eq (o : DBounds) (x y : Int) :
    dProd o x y = rationalRangePoint o.toQ (dq x * dq y) := by
  simp only [dProd, rationalRangePoint, DBounds.toQ, dq_le_mul_iff, mul_le_dq_iff]

theorem dMul_eq (o a b : DBounds) : dMul o a b = rationalRangeMul o.toQ a.toQ b.toQ := by
  simp only [dMul, rationalRangeMul, dProd_eq, DBounds.toQ]

theorem dSquare_eq (o a : DBounds) : dSquare o a = rationalRangeSquare o.toQ a.toQ := by
  simp only [dSquare, rationalRangeSquare, DBounds.toQ, sq, dq_le_zero, zero_le_dq,
    dq_le_mul_iff, mul_le_dq_iff]

theorem dNonneg_eq (o a : DBounds) : dNonneg o a = rationalRangeNonneg o.toQ a.toQ := by
  simp only [dNonneg, rationalRangeNonneg, DBounds.toQ, dq_max_zero, dq_le_iff]

/-! ## Shallow node check and witness evaluation -/

/-- An input box entry: a rational parameter range, or a dyadic bound produced by an
earlier stage (kept dyadic so later variable checks stay integer-only). -/
inductive BoxEntry where
  | rat : IntegralBounds → BoxEntry
  | dy : DBounds → BoxEntry

def BoxEntry.toQ : BoxEntry → IntegralBounds
  | .rat b => b
  | .dy d => d.toQ

def dVarBox (c : DBounds) : BoxEntry → Bool
  | .rat b => dVar c b
  | .dy d => dSubset c d

theorem dVarBox_eq (c : DBounds) (e : BoxEntry) : dVarBox c e = rationalRangeSubset c.toQ e.toQ := by
  cases e with
  | rat b => exact dVar_eq c b
  | dy d => exact dSubset_eq c d

abbrev DyadicRangeCache := Expr → Option DBounds
abbrev DyadicExpressionWitness := List (Expr × DBounds)

def acceptDyadic (candidate : DBounds) (check : Bool) : Option DBounds :=
  if check then some candidate else none

def Expr.dyadicShallow (box : Nat → BoxEntry) (cache : DyadicRangeCache)
    (candidate : DBounds) : Expr → Option DBounds
  | .var n => acceptDyadic candidate (dVarBox candidate (box n))
  | .lit x => acceptDyadic candidate (dPoint candidate (Binary32.value x))
  | .neg a => do let x ← cache a; acceptDyadic candidate (dNeg candidate x)
  | .add a b => do
      let x ← cache a; let y ← cache b; acceptDyadic candidate (dAdd candidate x y)
  | .sub a b => do
      let x ← cache a; let y ← cache b; acceptDyadic candidate (dSub candidate x y)
  | .mul a b => do
      let x ← cache a
      if a=b then acceptDyadic candidate (dSquare candidate x) else do
        let y ← cache b; acceptDyadic candidate (dMul candidate x y)
  | .inv a => do
      let x ← cache a; acceptDyadic candidate (dInv candidate x)
  | .divide a b => do
      let x ← cache a; let y ← cache b
      acceptDyadic candidate (dDiv candidate x y)
  | .sqrt a => do
      let x ← cache a; acceptDyadic candidate (dSqrt candidate x)
  | .ifLE0 c a b => do
      let cond ← cache c
      if a=exprZero ∧ b=c then acceptDyadic candidate (dNonneg candidate cond)
      else if cond.upper ≤ 0 then do
        let x ← cache a; acceptDyadic candidate (dSubset candidate x)
      else if 0 < cond.lower then do
        let y ← cache b; acceptDyadic candidate (dSubset candidate y)
      else do
        let x ← cache a; let y ← cache b
        acceptDyadic candidate (dSubset candidate x && dSubset candidate y)

theorem acceptRationalRange_toQ (c : DBounds) (b : Bool) :
    acceptRationalRange c.toQ b = (acceptDyadic c b).map DBounds.toQ := by
  cases b <;> rfl

/-- The rational shallow check on converted data is the converted dyadic shallow check. -/
theorem Expr.rationalShallow_toQ (box : Nat → BoxEntry) (cache : DyadicRangeCache)
    (c : DBounds) (e : Expr) :
    e.rationalShallow (fun n => (box n).toQ) (fun q => (cache q).map DBounds.toQ) c.toQ =
      (e.dyadicShallow box cache c).map DBounds.toQ := by
  cases e with
  | var n =>
    simp only [Expr.rationalShallow, Expr.dyadicShallow, dVarBox_eq, acceptRationalRange_toQ]
  | lit x =>
    simp only [Expr.rationalShallow, Expr.dyadicShallow, dPoint_eq, acceptRationalRange_toQ]
  | neg a =>
    simp only [Expr.rationalShallow, Expr.dyadicShallow]
    cases cache a <;> simp [dNeg_eq, acceptRationalRange_toQ]
  | add a b =>
    simp only [Expr.rationalShallow, Expr.dyadicShallow]
    cases cache a <;> cases cache b <;> simp [dAdd_eq, acceptRationalRange_toQ]
  | sub a b =>
    simp only [Expr.rationalShallow, Expr.dyadicShallow]
    cases cache a <;> cases cache b <;> simp [dSub_eq, acceptRationalRange_toQ]
  | mul a b =>
    simp only [Expr.rationalShallow, Expr.dyadicShallow]
    by_cases hab : a = b
    · subst hab; cases cache a <;> simp [dSquare_eq, acceptRationalRange_toQ]
    · cases cache a <;> cases cache b <;> simp [hab, dMul_eq, acceptRationalRange_toQ]
  | inv a =>
    simp only [Expr.rationalShallow, Expr.dyadicShallow]
    cases cache a <;> simp [dInv_eq, acceptRationalRange_toQ]
  | divide a b =>
    simp only [Expr.rationalShallow, Expr.dyadicShallow]
    cases cache a <;> cases cache b <;> simp [dDiv_eq, acceptRationalRange_toQ]
  | sqrt a =>
    simp only [Expr.rationalShallow, Expr.dyadicShallow]
    cases cache a <;> simp [dSqrt_eq, acceptRationalRange_toQ]
  | ifLE0 c a b =>
    simp only [Expr.rationalShallow, Expr.dyadicShallow]
    cases hc : cache c with
    | none => simp
    | some cond =>
      simp only [Option.map_some]
      by_cases hz : a = exprZero ∧ b = c
      · simp [hz, dNonneg_eq, acceptRationalRange_toQ]
      · have hq1 : ((cond.toQ).upper ≤ 0) ↔ cond.upper ≤ 0 := dq_le_zero _
        have hq2 : (0 < (cond.toQ).lower) ↔ 0 < cond.lower := zero_lt_dq _
        simp only [hz, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
        by_cases h1 : cond.upper ≤ 0
        · simp only [hq1.mpr h1, h1, ↓reduceIte]
          cases cache a <;> simp [dSubset_eq, acceptRationalRange_toQ]
        · have h1' : ¬ (cond.toQ).upper ≤ 0 := fun h => h1 (hq1.mp h)
          simp only [h1, h1', ↓reduceIte]
          by_cases h2 : 0 < cond.lower
          · simp only [hq2.mpr h2, h2, ↓reduceIte]
            cases cache b <;> simp [dSubset_eq, acceptRationalRange_toQ]
          · have h2' : ¬ 0 < (cond.toQ).lower := fun h => h2 (hq2.mp h)
            simp only [h2, h2', ↓reduceIte]
            cases cache a <;> cases cache b <;> simp [dSubset_eq, acceptRationalRange_toQ]

def evalDyadicRangeWitness (box : Nat → BoxEntry) :
    DyadicExpressionWitness → DyadicRangeCache → DyadicRangeCache
  | [], cache => cache
  | (e, candidate) :: rest, cache =>
      let result := e.dyadicShallow box cache candidate
      evalDyadicRangeWitness box rest (fun q => if q = e then result else cache q)

def DyadicExpressionWitness.toQ (code : DyadicExpressionWitness) : RationalExpressionWitness :=
  code.map fun p => (p.1, p.2.toQ)

theorem evalRationalRangeWitness_toQ (box : Nat → BoxEntry)
    (code : DyadicExpressionWitness) (cache : DyadicRangeCache) :
    evalRationalRangeWitness (fun n => (box n).toQ) code.toQ (fun q => (cache q).map DBounds.toQ) =
      fun q => (evalDyadicRangeWitness box code cache q).map DBounds.toQ := by
  induction code generalizing cache with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨e, c⟩ := p
    simp only [DyadicExpressionWitness.toQ, List.map_cons] at ih ⊢
    simp only [evalRationalRangeWitness, evalDyadicRangeWitness]
    rw [Expr.rationalShallow_toQ]
    have : (fun q => if q = e then (e.dyadicShallow box cache c).map DBounds.toQ
        else (cache q).map DBounds.toQ) =
        fun q => ((fun q => if q = e then e.dyadicShallow box cache c else cache q) q).map
          DBounds.toQ := by
      funext q; by_cases hq : q = e <;> simp [hq]
    rw [this]
    exact ih _

/-- Strict evaluation: each node's result is matched (forced to `none`/`some`) before it
enters the cache. The kernel reduces lazily, so the lazy cache of
`evalDyadicRangeWitness` re-evaluates a node check at every lookup of that node, and
recursively its children's. Forcing makes each node check run exactly once. -/
def evalDyadicRangeWitnessStrict (box : Nat → BoxEntry) :
    DyadicExpressionWitness → DyadicRangeCache → DyadicRangeCache
  | [], cache => cache
  | (e, candidate) :: rest, cache =>
      match e.dyadicShallow box cache candidate with
      | none => evalDyadicRangeWitnessStrict box rest (fun q => if q = e then none else cache q)
      | some r => evalDyadicRangeWitnessStrict box rest (fun q => if q = e then some r else cache q)

theorem evalDyadicRangeWitnessStrict_eq (box : Nat → BoxEntry)
    (code : DyadicExpressionWitness) (cache : DyadicRangeCache) :
    evalDyadicRangeWitnessStrict box code cache = evalDyadicRangeWitness box code cache := by
  induction code generalizing cache with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨e, c⟩ := p
    simp only [evalDyadicRangeWitnessStrict, evalDyadicRangeWitness]
    cases h : e.dyadicShallow box cache c <;> simp only [ih]

def checkDyadicRangeWitnessD (box : Nat → BoxEntry) (code : DyadicExpressionWitness)
    (target : Expr) : Option DBounds :=
  evalDyadicRangeWitnessStrict box code (fun _ => none) target

theorem checkRationalRangeWitness_toQ (box : Nat → BoxEntry)
    (code : DyadicExpressionWitness) (target : Expr) :
    checkRationalRangeWitness (fun n => (box n).toQ) code.toQ target =
      (checkDyadicRangeWitnessD box code target).map DBounds.toQ := by
  unfold checkRationalRangeWitness checkDyadicRangeWitnessD
  rw [evalDyadicRangeWitnessStrict_eq]
  have h := congrFun (evalRationalRangeWitness_toQ box code (fun _ => none)) target
  simpa using h

/-! ## Certificate wrappers -/

structure DyadicAlbedoRangeWitness where
  sine : IntegralBounds
  cosine : IntegralBounds
  half : Fin 3 → DyadicExpressionWitness
  fresnel : Option DyadicExpressionWitness
  reflection : Option DyadicExpressionWitness
  transmission : Option DyadicExpressionWitness

def DyadicAlbedoRangeWitness.toQ (w : DyadicAlbedoRangeWitness) : RationalAlbedoRangeWitness :=
  ⟨w.sine, w.cosine, fun k => (w.half k).toQ, w.fresnel.map DyadicExpressionWitness.toQ,
    w.reflection.map DyadicExpressionWitness.toQ, w.transmission.map DyadicExpressionWitness.toQ⟩

def dyadicGeometryBox (params : RationalAlbedoParameters) (sine cosine : IntegralBounds)
    (c d : Rat) (i : Nat) : BoxEntry :=
  .rat (rationalAlbedoGeometryBox params sine cosine c d i)

/-- The three half-vector components, each forced once and kept dyadic. -/
def checkDyadicAlbedoHalf (params : RationalAlbedoParameters) (sine cosine : IntegralBounds)
    (c d : Rat) (code : Fin 3 → DyadicExpressionWitness) : Option (Fin 3 → DBounds) :=
  let box := dyadicGeometryBox params sine cosine c d
  match checkDyadicRangeWitnessD box (code 0) (albedoHalfExpr 0),
      checkDyadicRangeWitnessD box (code 1) (albedoHalfExpr 1),
      checkDyadicRangeWitnessD box (code 2) (albedoHalfExpr 2) with
  | some x, some y, some z => some ![x, y, z]
  | _, _, _ => none

theorem checkDyadicAlbedoHalf_eq (params : RationalAlbedoParameters) (sine cosine : IntegralBounds)
    (c d : Rat) (code : Fin 3 → DyadicExpressionWitness) :
    checkRationalAlbedoHalf params sine cosine c d (fun k => (code k).toQ) =
      (checkDyadicAlbedoHalf params sine cosine c d code).map fun h k => (h k).toQ := by
  have hb : rationalAlbedoGeometryBox params sine cosine c d =
      fun n => (dyadicGeometryBox params sine cosine c d n).toQ := rfl
  unfold checkRationalAlbedoHalf checkDyadicAlbedoHalf
  simp only [hb, checkRationalRangeWitness_toQ]
  cases checkDyadicRangeWitnessD (dyadicGeometryBox params sine cosine c d) (code 0) (albedoHalfExpr 0) <;>
  cases checkDyadicRangeWitnessD (dyadicGeometryBox params sine cosine c d) (code 1) (albedoHalfExpr 1) <;>
  cases checkDyadicRangeWitnessD (dyadicGeometryBox params sine cosine c d) (code 2) (albedoHalfExpr 2) <;>
  simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some, Option.some.injEq,
    Option.bind_eq_bind]
  funext k; fin_cases k <;> rfl

def dyadicStageBox (params : RationalAlbedoParameters) (half : Fin 3 → DBounds) (i : Nat) : BoxEntry :=
  match i with
  | 0 => .rat (params 0)
  | 1 => .rat (params 1)
  | 3 => .dy (half 0)
  | 4 => .dy (half 1)
  | 5 => .dy (half 2)
  | _ => .rat (params 2)

theorem dyadicStageBox_toQ (params : RationalAlbedoParameters) (half : Fin 3 → DBounds) :
    rationalAlbedoStageBox params (fun k => (half k).toQ) =
      fun n => (dyadicStageBox params half n).toQ := by
  funext n
  rcases n with _ | _ | _ | _ | _ | _ | n <;> rfl

def checkDyadicOptionalUnitRange (box : Nat → BoxEntry)
    (code : Option DyadicExpressionWitness) (expr : Expr) : Option IntegralBounds :=
  match code with
  | none => some ⟨0,1⟩
  | some proof =>
    match checkDyadicRangeWitnessD box proof expr with
    | none => none
    | some r => some (r.toQ.intersect ⟨0,1⟩)

theorem checkDyadicOptionalUnitRange_eq (box : Nat → BoxEntry)
    (code : Option DyadicExpressionWitness) (expr : Expr) :
    checkOptionalUnitRange (fun n => (box n).toQ) (code.map DyadicExpressionWitness.toQ) expr =
      checkDyadicOptionalUnitRange box code expr := by
  cases code with
  | none => rfl
  | some proof =>
    simp only [checkOptionalUnitRange, checkDyadicOptionalUnitRange, Option.map_some,
      checkRationalRangeWitness_toQ]
    cases checkDyadicRangeWitnessD box proof expr <;> rfl

def checkDyadicFresnelRange (box : Nat → BoxEntry)
    (code : Option DyadicExpressionWitness) (expr : Expr) (floor : Rat) : Option IntegralBounds :=
  match checkDyadicOptionalUnitRange box code expr with
  | none => none
  | some r => some (r.intersect ⟨floor,1⟩)

theorem checkDyadicFresnelRange_eq (box : Nat → BoxEntry)
    (code : Option DyadicExpressionWitness) (expr : Expr) (floor : Rat) :
    checkRationalFresnelRange (fun n => (box n).toQ) (code.map DyadicExpressionWitness.toQ) expr floor =
      checkDyadicFresnelRange box code expr floor := by
  simp only [checkRationalFresnelRange, checkDyadicFresnelRange, checkDyadicOptionalUnitRange_eq]
  cases checkDyadicOptionalUnitRange box code expr <;> rfl

/-- Shared tail of both range checks: the three stage ranges, each forced once. -/
def dyadicStageRange (params : RationalAlbedoParameters) (proof : DyadicAlbedoRangeWitness)
    (half : Fin 3 → DBounds) (rexpr texpr : Expr) : Option IntegralBounds :=
  let box := dyadicStageBox params half
  match checkDyadicFresnelRange box proof.fresnel
      (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr) (albedoParameterFresnelFloor params),
    checkDyadicOptionalUnitRange box proof.reflection rexpr,
    checkDyadicOptionalUnitRange box proof.transmission texpr with
  | some f, some r, some t => some (rationalConvexBounds f r t)
  | _, _, _ => none

def checkDyadicAlbedoRange (params : RationalAlbedoParameters) (a b c d : Rat)
    (proof : DyadicAlbedoRangeWitness) : Option IntegralBounds :=
  if checkRationalAzimuth a b proof.sine proof.cosine then
    match checkDyadicAlbedoHalf params proof.sine proof.cosine c d proof.half with
    | none => none
    | some half => dyadicStageRange params proof half
        ((anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr)
        ((anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr)
  else none

theorem dyadicStageRange_eq (params : RationalAlbedoParameters) (proof : DyadicAlbedoRangeWitness)
    (half : Fin 3 → DBounds) (rexpr texpr : Expr) :
    (do
      let f ← checkRationalFresnelRange (rationalAlbedoStageBox params fun k => (half k).toQ)
        (proof.fresnel.map DyadicExpressionWitness.toQ)
        (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr) (albedoParameterFresnelFloor params)
      let r ← checkOptionalUnitRange (rationalAlbedoStageBox params fun k => (half k).toQ)
        (proof.reflection.map DyadicExpressionWitness.toQ) rexpr
      let t ← checkOptionalUnitRange (rationalAlbedoStageBox params fun k => (half k).toQ)
        (proof.transmission.map DyadicExpressionWitness.toQ) texpr
      some (rationalConvexBounds f r t)) = dyadicStageRange params proof half rexpr texpr := by
  rw [dyadicStageBox_toQ]
  simp only [checkDyadicFresnelRange_eq, checkDyadicOptionalUnitRange_eq, dyadicStageRange]
  cases checkDyadicFresnelRange (dyadicStageBox params half) proof.fresnel
      (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr) (albedoParameterFresnelFloor params) <;>
  cases checkDyadicOptionalUnitRange (dyadicStageBox params half) proof.reflection rexpr <;>
  cases checkDyadicOptionalUnitRange (dyadicStageBox params half) proof.transmission texpr <;> rfl

theorem checkDyadicAlbedoRange_eq (params : RationalAlbedoParameters) (a b c d : Rat)
    (proof : DyadicAlbedoRangeWitness) :
    checkRationalAlbedoRange params a b c d proof.toQ = checkDyadicAlbedoRange params a b c d proof := by
  unfold checkRationalAlbedoRange checkDyadicAlbedoRange
  simp only [DyadicAlbedoRangeWitness.toQ]
  by_cases h : checkRationalAzimuth a b proof.sine proof.cosine = true
  · simp only [h, ↓reduceIte]
    rw [checkDyadicAlbedoHalf_eq]
    cases checkDyadicAlbedoHalf params proof.sine proof.cosine c d proof.half with
    | none => rfl
    | some half => exact dyadicStageRange_eq params proof half _ _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

def checkDyadicIsotropicAlbedoRange (params : RationalAlbedoParameters) (a b c d : Rat)
    (proof : DyadicAlbedoRangeWitness) : Option IntegralBounds :=
  if (params 0).upper ≤ 1 ∧ d < 1 then
    if checkRationalAzimuth a b proof.sine proof.cosine then
      match checkDyadicAlbedoHalf params proof.sine proof.cosine c d proof.half with
      | none => none
      | some half => dyadicStageRange params proof half
          ((isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr)
          (isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr)
    else none
  else none

theorem checkDyadicIsotropicAlbedoRange_eq (params : RationalAlbedoParameters) (a b c d : Rat)
    (proof : DyadicAlbedoRangeWitness) :
    checkIsotropicAlbedoRange params a b c d proof.toQ =
      checkDyadicIsotropicAlbedoRange params a b c d proof := by
  unfold checkIsotropicAlbedoRange checkDyadicIsotropicAlbedoRange
  simp only [DyadicAlbedoRangeWitness.toQ]
  by_cases h1 : (params 0).upper ≤ 1 ∧ d < 1
  · simp only [h1, and_self, ↓reduceIte]
    by_cases h : checkRationalAzimuth a b proof.sine proof.cosine = true
    · simp only [h, ↓reduceIte]
      rw [checkDyadicAlbedoHalf_eq]
      cases checkDyadicAlbedoHalf params proof.sine proof.cosine c d proof.half with
      | none => rfl
      | some half => exact dyadicStageRange_eq params proof half _ _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

def dyadicAlbedoLeaf (params : RationalAlbedoParameters)
    (proof : Option DyadicAlbedoRangeWitness) (a b c d : Rat) : Option UvPartitionBounds :=
  if 0 < (params 0).lower ∧ 0 < (params 1).lower ∧ 0 ≤ (params 2).lower ∧
      a ≤ b ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 then
    match (match proof with
      | none => some ⟨0,1⟩
      | some w => checkDyadicAlbedoRange params a b c d w) with
    | none => none
    | some range => some ⟨range,rectangleRangeIntegral range a b c d⟩
  else none

theorem dyadicAlbedoLeaf_eq (params : RationalAlbedoParameters)
    (proof : Option DyadicAlbedoRangeWitness) (a b c d : Rat) :
    rationalAlbedoLeaf params (proof.map DyadicAlbedoRangeWitness.toQ) a b c d =
      dyadicAlbedoLeaf params proof a b c d := by
  unfold rationalAlbedoLeaf dyadicAlbedoLeaf
  split_ifs with h
  · cases proof with
    | none => rfl
    | some w =>
      simp only [Option.map_some, rationalAlbedoProposedRange, checkDyadicAlbedoRange_eq]
      cases checkDyadicAlbedoRange params a b c d w <;> rfl
  · rfl

def dyadicIsotropicAlbedoLeaf (params : RationalAlbedoParameters)
    (proof : Option DyadicAlbedoRangeWitness) (a b c d : Rat) : Option UvPartitionBounds :=
  if (params 0).upper ≤ 1 ∧ d < 1 then
    if 0 < (params 0).lower ∧ 0 < (params 1).lower ∧ 0 ≤ (params 2).lower ∧
        a ≤ b ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 then
      match (match proof with
        | none => some ⟨0,1⟩
        | some w => checkDyadicIsotropicAlbedoRange params a b c d w) with
      | none => none
      | some range => some ⟨range,rectangleRangeIntegral range a b c d⟩
    else none
  else dyadicAlbedoLeaf params proof a b c d

theorem dyadicIsotropicAlbedoLeaf_eq (params : RationalAlbedoParameters)
    (proof : Option DyadicAlbedoRangeWitness) (a b c d : Rat) :
    isotropicAlbedoLeaf params (proof.map DyadicAlbedoRangeWitness.toQ) a b c d =
      dyadicIsotropicAlbedoLeaf params proof a b c d := by
  unfold isotropicAlbedoLeaf dyadicIsotropicAlbedoLeaf
  split_ifs with h1 h2
  · unfold checkedIsotropicAlbedoLeaf
    rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
    cases proof with
    | none => rfl
    | some w =>
      simp only [Option.map_some, isotropicAlbedoProposedRange, checkDyadicIsotropicAlbedoRange_eq]
      cases checkDyadicIsotropicAlbedoRange params a b c d w <;> rfl
  · unfold checkedIsotropicAlbedoLeaf
    rw [if_neg h2]
  · exact dyadicAlbedoLeaf_eq params proof a b c d

def WitnessUvPartition.map {V W : Type} (f : V → W) : WitnessUvPartition V → WitnessUvPartition W
  | .leaf w => .leaf (f w)
  | .splitU q l r => .splitU q (l.map f) (r.map f)
  | .splitV q l r => .splitV q (l.map f) (r.map f)

theorem checkWitnessUvIntegralPartition_map {V W : Type} (f : V → W)
    (leafW : W → Rat → Rat → Rat → Rat → Option UvPartitionBounds)
    (leafV : V → Rat → Rat → Rat → Rat → Option UvPartitionBounds)
    (hleaf : ∀ v a b c d, leafW (f v) a b c d = leafV v a b c d)
    (tree : WitnessUvPartition V) (a b c d : Rat) :
    checkWitnessUvIntegralPartition leafW (tree.map f) a b c d =
      checkWitnessUvIntegralPartition leafV tree a b c d := by
  induction tree generalizing a b c d with
  | leaf v => simp only [WitnessUvPartition.map, checkWitnessUvIntegralPartition, hleaf]
  | splitU q l r il ir =>
    simp only [WitnessUvPartition.map, checkWitnessUvIntegralPartition, il, ir]
  | splitV q l r il ir =>
    simp only [WitnessUvPartition.map, checkWitnessUvIntegralPartition, il, ir]

abbrev DyadicAlbedoCertificate := WitnessUvPartition (Option DyadicAlbedoRangeWitness)

def DyadicAlbedoCertificate.toQ (tree : DyadicAlbedoCertificate) : RationalAlbedoCertificate :=
  tree.map (Option.map DyadicAlbedoRangeWitness.toQ)

def checkDyadicAlbedoCertificate (params : RationalAlbedoParameters)
    (tree : DyadicAlbedoCertificate) (upper : Rat) : Bool :=
  match checkWitnessUvIntegralPartition (dyadicAlbedoLeaf params) tree 0 1 0 1 with
  | none => false
  | some out => decide (out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1)

theorem checkDyadicAlbedoCertificate_eq (params : RationalAlbedoParameters)
    (tree : DyadicAlbedoCertificate) (upper : Rat) :
    checkRationalAlbedoCertificate params tree.toQ upper =
      checkDyadicAlbedoCertificate params tree upper := by
  unfold checkRationalAlbedoCertificate checkDyadicAlbedoCertificate
    checkRationalAlbedoCertificateBounds DyadicAlbedoCertificate.toQ
  rw [checkWitnessUvIntegralPartition_map _ _ _ (dyadicAlbedoLeaf_eq params)]
  cases checkWitnessUvIntegralPartition (dyadicAlbedoLeaf params) tree 0 1 0 1 <;> rfl

def checkDyadicIsotropicAlbedoCertificate (params : RationalAlbedoParameters)
    (tree : DyadicAlbedoCertificate) (upper : Rat) : Bool :=
  match checkWitnessUvIntegralPartition (dyadicIsotropicAlbedoLeaf params) tree 0 1 0 1 with
  | none => false
  | some out => decide (out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1)

theorem checkDyadicIsotropicAlbedoCertificate_eq (params : RationalAlbedoParameters)
    (tree : DyadicAlbedoCertificate) (upper : Rat) :
    checkIsotropicAlbedoCertificate params tree.toQ upper =
      checkDyadicIsotropicAlbedoCertificate params tree upper := by
  unfold checkIsotropicAlbedoCertificate checkDyadicIsotropicAlbedoCertificate
    checkIsotropicAlbedoCertificateBounds DyadicAlbedoCertificate.toQ
  rw [checkWitnessUvIntegralPartition_map _ _ _ (dyadicIsotropicAlbedoLeaf_eq params)]
  cases checkWitnessUvIntegralPartition (dyadicIsotropicAlbedoLeaf params) tree 0 1 0 1 <;> rfl

/-- Installed-cell bound from a dyadic certificate (anisotropic checker). -/
theorem installedVisibleAlbedoCell_of_dyadic_certificate (e j i : Nat) (he : e < 4) (hj : 0 < j)
    (hi : 0 < i) (cert : DyadicAlbedoCertificate)
    (h : checkDyadicAlbedoCertificate (installedAlbedoCellParameters e j i) cert
      (installedEntryQ e j i) = true) :
    InstalledVisibleAlbedoCellBound e j i :=
  installedVisibleAlbedoCell_of_certificate e j i he hj hi cert.toQ
    ((checkDyadicAlbedoCertificate_eq _ _ _).trans h)

/-- Installed-cell bound from a dyadic certificate (isotropic checker). -/
theorem installedVisibleAlbedoCell_of_dyadic_isotropic_certificate (e j i : Nat) (he : e < 4)
    (hj : 0 < j) (hi : 0 < i) (cert : DyadicAlbedoCertificate)
    (h : checkDyadicIsotropicAlbedoCertificate (installedAlbedoCellParameters e j i) cert
      (installedEntryQ e j i) = true) :
    InstalledVisibleAlbedoCellBound e j i :=
  installedVisibleAlbedoCell_of_isotropic_certificate e j i he hj hi cert.toQ
    ((checkDyadicIsotropicAlbedoCertificate_eq _ _ _).trans h)

/-! ## Per-leaf sharding

A large cell checked as one `decide +kernel` term costs more than linearly in its leaf count.
The sharded format (`AlbedoCachedWitness`) proves each leaf by its own `decide +kernel` and
assembles the cell from the cached results. `ValidatedAlbedoLeaf.ofDyadic` lets that format
accept leaves checked by the dyadic checker. -/

def dyadicNumericalAlbedoLeaf (params : RationalAlbedoParameters) (isotropic : Bool)
    (proof : Option DyadicAlbedoRangeWitness) (a b c d : Rat) : Option UvPartitionBounds :=
  if isotropic then dyadicIsotropicAlbedoLeaf params proof a b c d
  else dyadicAlbedoLeaf params proof a b c d

theorem dyadicNumericalAlbedoLeaf_eq (params : RationalAlbedoParameters) (isotropic : Bool)
    (proof : Option DyadicAlbedoRangeWitness) (a b c d : Rat) :
    numericalAlbedoLeaf params isotropic (proof.map DyadicAlbedoRangeWitness.toQ) a b c d =
      dyadicNumericalAlbedoLeaf params isotropic proof a b c d := by
  cases isotropic
  · exact dyadicAlbedoLeaf_eq params proof a b c d
  · exact dyadicIsotropicAlbedoLeaf_eq params proof a b c d

/-- A leaf accepted by the dyadic checker, as a cached leaf of the rational format. -/
def ValidatedAlbedoLeaf.ofDyadic {params : RationalAlbedoParameters} {isotropic : Bool}
    (w : DyadicAlbedoRangeWitness) (a b c d : Rat) (bounds : UvPartitionBounds)
    (h : dyadicNumericalAlbedoLeaf params isotropic (some w) a b c d = some bounds) :
    ValidatedAlbedoLeaf params isotropic :=
  ⟨w.toQ, a, b, c, d, bounds, (dyadicNumericalAlbedoLeaf_eq params isotropic (some w) a b c d).trans h⟩

end MtlxSpec.Certified
