import MtlxSpec.GgxNormalCertificate

/-! Untrusted rational operation bounds checked without floating-point search.
This is an ideal-real certificate utility, not a finite instruction model.
Every accepted bound must follow from previously checked operand intervals.
-/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def rationalRangePoint (out : IntegralBounds) (q : Rat) : Bool :=
  decide (out.lower ≤ q ∧ q ≤ out.upper)

def rationalRangeSubset (out a : IntegralBounds) : Bool :=
  decide (out.lower ≤ a.lower ∧ a.upper ≤ out.upper)

def rationalRangeNeg (out a : IntegralBounds) : Bool :=
  decide (out.lower ≤ -a.upper ∧ -a.lower ≤ out.upper)

def rationalRangeAdd (out a b : IntegralBounds) : Bool :=
  decide (out.lower ≤ a.lower+b.lower ∧ a.upper+b.upper ≤ out.upper)

def rationalRangeSub (out a b : IntegralBounds) : Bool :=
  decide (out.lower ≤ a.lower-b.upper ∧ a.upper-b.lower ≤ out.upper)

def rationalRangeMul (out a b : IntegralBounds) : Bool :=
  rationalRangePoint out (a.lower*b.lower) && rationalRangePoint out (a.lower*b.upper) &&
    rationalRangePoint out (a.upper*b.lower) && rationalRangePoint out (a.upper*b.upper)

def rationalRangeInv (out a : IntegralBounds) : Bool :=
  decide ((0 < a.lower ∨ a.upper < 0) ∧ out.lower ≤ 1/a.upper ∧ 1/a.lower ≤ out.upper)

/-- Bounds for total real sqrt, including nonpositive radicands. -/
def rationalRangeSqrt (out a : IntegralBounds) : Bool :=
  decide (0 ≤ out.upper ∧ (out.lower ≤ 0 ∨ out.lower^2 ≤ a.lower) ∧ a.upper ≤ out.upper^2)

def rationalRangeSquare (out a : IntegralBounds) : Bool :=
  decide ((out.lower ≤ 0 ∨ (0 ≤ a.lower ∧ out.lower ≤ a.lower^2) ∨
      (a.upper ≤ 0 ∧ out.lower ≤ a.upper^2)) ∧
    a.lower^2 ≤ out.upper ∧ a.upper^2 ≤ out.upper)

theorem rationalRangePoint_sound (out : IntegralBounds) (q : Rat)
    (h : rationalRangePoint out q = true) : out.Contains (q:ℝ) := by
  have hp := of_decide_eq_true h
  exact ⟨(Rat.cast_le (K := ℝ)).mpr hp.1,(Rat.cast_le (K := ℝ)).mpr hp.2⟩

theorem rationalRangeSubset_sound (out a : IntegralBounds) (x : ℝ)
    (ha : a.Contains x) (h : rationalRangeSubset out a = true) : out.Contains x := by
  have hp := of_decide_eq_true h
  exact ⟨((Rat.cast_le (K := ℝ)).mpr hp.1).trans ha.1,ha.2.trans ((Rat.cast_le (K := ℝ)).mpr hp.2)⟩

theorem rationalRangeNeg_sound (out a : IntegralBounds) (x : ℝ)
    (ha : a.Contains x) (h : rationalRangeNeg out a = true) : out.Contains (-x) := by
  have hp : out.lower ≤ -a.upper ∧ -a.lower ≤ out.upper := of_decide_eq_true h
  have hh : (out.lower:ℝ) ≤ -(a.upper:ℝ) ∧ -(a.lower:ℝ) ≤ (out.upper:ℝ) := by exact_mod_cast hp
  constructor <;> linarith [ha.1,ha.2,hh.1,hh.2]

theorem rationalRangeAdd_sound (out a b : IntegralBounds) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) (h : rationalRangeAdd out a b = true) : out.Contains (x+y) := by
  have hp : out.lower ≤ a.lower+b.lower ∧ a.upper+b.upper ≤ out.upper := of_decide_eq_true h
  have hh : (out.lower:ℝ) ≤ (a.lower:ℝ)+(b.lower:ℝ) ∧
      (a.upper:ℝ)+(b.upper:ℝ) ≤ (out.upper:ℝ) := by exact_mod_cast hp
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2,hh.1,hh.2]

theorem rationalRangeSub_sound (out a b : IntegralBounds) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) (h : rationalRangeSub out a b = true) : out.Contains (x-y) := by
  have hp : out.lower ≤ a.lower-b.upper ∧ a.upper-b.lower ≤ out.upper := of_decide_eq_true h
  have hh : (out.lower:ℝ) ≤ (a.lower:ℝ)-(b.upper:ℝ) ∧
      (a.upper:ℝ)-(b.lower:ℝ) ≤ (out.upper:ℝ) := by exact_mod_cast hp
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2,hh.1,hh.2]

theorem rationalRangeMul_sound (out a b : IntegralBounds) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) (h : rationalRangeMul out a b = true) : out.Contains (x*y) := by
  simp only [rationalRangeMul,Bool.and_eq_true] at h
  have hll := rationalRangePoint_sound out _ h.1.1.1
  have hlu := rationalRangePoint_sound out _ h.1.1.2
  have hul := rationalRangePoint_sound out _ h.1.2
  have huu := rationalRangePoint_sound out _ h.2
  simp only [Rat.cast_mul] at hll hlu hul huu
  exact product_rectangle_bounds _ _ _ _ x y _ _ ha hb hll hlu hul huu

theorem rationalRangeInv_sound (out a : IntegralBounds) (x : ℝ)
    (ha : a.Contains x) (h : rationalRangeInv out a = true) : out.Contains (1/x) := by
  have hp : (0 < a.lower ∨ a.upper < 0) ∧ out.lower ≤ 1/a.upper ∧ 1/a.lower ≤ out.upper := of_decide_eq_true h
  have he : (out.lower:ℝ) ≤ 1/(a.upper:ℝ) ∧ 1/(a.lower:ℝ) ≤ (out.upper:ℝ) := by exact_mod_cast hp.2
  have hh : 1/(a.upper:ℝ) ≤ 1/x ∧ 1/x ≤ 1/(a.lower:ℝ) := by
    rcases hp.1 with hl | hu
    · have hlr : (0:ℝ) < (a.lower:ℝ) := by exact_mod_cast hl
      exact ⟨one_div_le_one_div_of_le (hlr.trans_le ha.1) ha.2,one_div_le_one_div_of_le hlr ha.1⟩
    · have hur : (a.upper:ℝ) < 0 := by exact_mod_cast hu
      exact ⟨one_div_le_one_div_of_neg_of_le hur ha.2,
        one_div_le_one_div_of_neg_of_le (ha.2.trans_lt hur) ha.1⟩
  exact ⟨he.1.trans hh.1,hh.2.trans he.2⟩

theorem rationalRangeSqrt_sound (out a : IntegralBounds) (x : ℝ)
    (ha : a.Contains x) (h : rationalRangeSqrt out a = true) : out.Contains (Real.sqrt x) := by
  have hp : 0 ≤ out.upper ∧ (out.lower ≤ 0 ∨ out.lower^2 ≤ a.lower) ∧
      a.upper ≤ out.upper^2 := of_decide_eq_true h
  have hu : (0:ℝ) ≤ (out.upper:ℝ) := by exact_mod_cast hp.1
  have hhi : (a.upper:ℝ) ≤ (out.upper:ℝ)^2 := by exact_mod_cast hp.2.2
  constructor
  · rcases hp.2.1 with hl | hl
    · exact le_trans (by exact_mod_cast hl) (Real.sqrt_nonneg x)
    · have hlr : (out.lower:ℝ)^2 ≤ (a.lower:ℝ) := by exact_mod_cast hl
      exact Real.le_sqrt_of_sq_le (hlr.trans ha.1)
  · exact (Real.sqrt_le_iff).mpr ⟨hu,ha.2.trans hhi⟩

theorem rationalRangeSquare_sound (out a : IntegralBounds) (x : ℝ)
    (ha : a.Contains x) (h : rationalRangeSquare out a = true) : out.Contains (x*x) := by
  have hp : (out.lower ≤ 0 ∨ (0 ≤ a.lower ∧ out.lower ≤ a.lower^2) ∨
      (a.upper ≤ 0 ∧ out.lower ≤ a.upper^2)) ∧
      a.lower^2 ≤ out.upper ∧ a.upper^2 ≤ out.upper := of_decide_eq_true h
  have hl : (out.lower:ℝ) ≤ 0 ∨ ((0:ℝ) ≤ (a.lower:ℝ) ∧ (out.lower:ℝ) ≤ (a.lower:ℝ)^2) ∨
      ((a.upper:ℝ) ≤ 0 ∧ (out.lower:ℝ) ≤ (a.upper:ℝ)^2) := by exact_mod_cast hp.1
  have hu : (a.lower:ℝ)^2 ≤ (out.upper:ℝ) ∧ (a.upper:ℝ)^2 ≤ (out.upper:ℝ) := by exact_mod_cast hp.2
  constructor
  · rcases hl with hl | hl | hl
    · nlinarith [sq_nonneg x]
    · nlinarith [ha.1]
    · nlinarith [ha.2]
  · by_cases hx : 0 ≤ x
    · nlinarith [ha.2,hu.2]
    · nlinarith [ha.1,hu.1]

def rationalRangeDiv (out a b : IntegralBounds) : Bool :=
  decide (0 < b.lower ∨ b.upper < 0) && rationalRangeMul out a ⟨1/b.upper,1/b.lower⟩

theorem rationalRangeDiv_sound (out a b : IntegralBounds) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) (h : rationalRangeDiv out a b = true) : out.Contains (x/y) := by
  simp only [rationalRangeDiv,Bool.and_eq_true,decide_eq_true_eq] at h
  have hi : rationalRangeInv ⟨1/b.upper,1/b.lower⟩ b = true := by
    simp only [rationalRangeInv,decide_eq_true_eq]
    exact ⟨h.1,le_rfl,le_rfl⟩
  have hs := rationalRangeMul_sound out a ⟨1/b.upper,1/b.lower⟩ x (1/y)
    ha (rationalRangeInv_sound _ b y hb hi) h.2
  simpa only [div_eq_mul_inv,one_mul] using hs

def rationalRangeNonneg (out a : IntegralBounds) : Bool :=
  decide (out.lower ≤ max 0 a.lower ∧ max 0 a.upper ≤ out.upper)

theorem rationalRangeNonneg_sound (out a : IntegralBounds) (x : ℝ)
    (ha : a.Contains x) (h : rationalRangeNonneg out a = true) : out.Contains (max 0 x) := by
  have hp : out.lower ≤ max 0 a.lower ∧ max 0 a.upper ≤ out.upper := of_decide_eq_true h
  have hh : (out.lower:ℝ) ≤ max 0 (a.lower:ℝ) ∧ max 0 (a.upper:ℝ) ≤ (out.upper:ℝ) := by exact_mod_cast hp
  exact ⟨hh.1.trans (max_le_max_left 0 ha.1),(max_le_max_left 0 ha.2).trans hh.2⟩

abbrev RationalRangeCache := Expr → Option IntegralBounds

def acceptRationalRange (candidate : IntegralBounds) (check : Bool) : Option IntegralBounds :=
  if check then some candidate else none

theorem acceptRationalRange_some (candidate out : IntegralBounds) (check : Bool)
    (h : acceptRationalRange candidate check = some out) : candidate = out ∧ check = true := by
  unfold acceptRationalRange at h
  split_ifs at h with hc
  exact ⟨Option.some.inj h,hc⟩

def Expr.rationalShallow (box : Nat → IntegralBounds) (cache : RationalRangeCache)
    (candidate : IntegralBounds) : Expr → Option IntegralBounds
  | .var n => acceptRationalRange candidate (rationalRangeSubset candidate (box n))
  | .lit x => acceptRationalRange candidate (rationalRangePoint candidate (value x))
  | .neg a => do let x ← cache a; acceptRationalRange candidate (rationalRangeNeg candidate x)
  | .add a b => do
      let x ← cache a; let y ← cache b; acceptRationalRange candidate (rationalRangeAdd candidate x y)
  | .sub a b => do
      let x ← cache a; let y ← cache b; acceptRationalRange candidate (rationalRangeSub candidate x y)
  | .mul a b => do
      let x ← cache a
      if a=b then acceptRationalRange candidate (rationalRangeSquare candidate x) else do
        let y ← cache b; acceptRationalRange candidate (rationalRangeMul candidate x y)
  | .inv a => do let x ← cache a; acceptRationalRange candidate (rationalRangeInv candidate x)
  | .divide a b => do
      let x ← cache a; let y ← cache b; acceptRationalRange candidate (rationalRangeDiv candidate x y)
  | .sqrt a => do let x ← cache a; acceptRationalRange candidate (rationalRangeSqrt candidate x)
  | .ifLE0 c a b => do
      let cond ← cache c
      if a=exprZero ∧ b=c then acceptRationalRange candidate (rationalRangeNonneg candidate cond)
      else if cond.upper ≤ 0 then do
        let x ← cache a; acceptRationalRange candidate (rationalRangeSubset candidate x)
      else if 0 < cond.lower then do
        let y ← cache b; acceptRationalRange candidate (rationalRangeSubset candidate y)
      else do
        let x ← cache a; let y ← cache b
        acceptRationalRange candidate (rationalRangeSubset candidate x && rationalRangeSubset candidate y)

def RationalRangeCache.Sound (cache : RationalRangeCache) (env : Nat → ℝ) : Prop :=
  ∀ e r, cache e = some r → r.Contains (e.real env)

theorem Expr.rationalShallow_sound (expr : Expr) (box : Nat → IntegralBounds)
    (cache : RationalRangeCache) (candidate out : IntegralBounds) (env : Nat → ℝ)
    (hb : ∀ n, (box n).Contains (env n)) (hc : cache.Sound env)
    (h : expr.rationalShallow box cache candidate = some out) : out.Contains (expr.real env) := by
  cases expr with
  | var n =>
    obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
    exact rationalRangeSubset_sound _ _ _ (hb n) hh
  | lit x =>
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
    split_ifs at h with hab
    · obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
      subst b
      exact rationalRangeSquare_sound _ _ _ (hc a x hx) hh
    · obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
      obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
      exact rationalRangeMul_sound _ _ _ _ _ (hc a x hx) (hc b y hy) hh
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
  | ifLE0 c a b =>
    obtain ⟨cond,hcond,h⟩ := bindSome_exists _ _ _ h
    have hcondr := hc c cond hcond
    split_ifs at h with hspecial hle hgt
    · obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
      have hs := rationalRangeNonneg_sound candidate cond _ hcondr hh
      have hreal : (Expr.ifLE0 c a b).real env = max 0 (c.real env) := by
        rw [hspecial.1,hspecial.2]
        simp only [Expr.real,exprZero_real]
        split_ifs with hz
        · exact (max_eq_left hz).symm
        · exact (max_eq_right (le_of_not_ge hz)).symm
      change candidate.Contains ((Expr.ifLE0 c a b).real env)
      rw [hreal]
      exact hs
    · obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
      obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
      have hz : c.real env ≤ 0 := hcondr.2.trans (by exact_mod_cast hle)
      simpa only [Expr.real,if_pos hz] using rationalRangeSubset_sound candidate x _ (hc a x hx) hh
    · obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
      obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
      have hz : ¬ c.real env ≤ 0 := not_le.mpr (lt_of_lt_of_le (by exact_mod_cast hgt) hcondr.1)
      simpa only [Expr.real,if_neg hz] using rationalRangeSubset_sound candidate y _ (hc b y hy) hh
    · obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
      obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
      obtain ⟨rfl,hh⟩ := acceptRationalRange_some candidate out _ h
      have hboth : rationalRangeSubset candidate x = true ∧ rationalRangeSubset candidate y = true := by
        simpa only [Bool.and_eq_true] using hh
      by_cases hz : c.real env ≤ 0
      · simpa only [Expr.real,if_pos hz] using rationalRangeSubset_sound candidate x _ (hc a x hx) hboth.1
      · simpa only [Expr.real,if_neg hz] using rationalRangeSubset_sound candidate y _ (hc b y hy) hboth.2

def evalRationalRangeWitness (box : Nat → IntegralBounds) :
    List (Expr × IntegralBounds) → RationalRangeCache → RationalRangeCache
  | [],cache => cache
  | (e,candidate)::rest,cache =>
      let result := e.rationalShallow box cache candidate
      evalRationalRangeWitness box rest (fun q => if q=e then result else cache q)

theorem evalRationalRangeWitness_sound (box : Nat → IntegralBounds)
    (code : List (Expr × IntegralBounds)) (cache : RationalRangeCache) (env : Nat → ℝ)
    (hb : ∀ n, (box n).Contains (env n)) (hc : cache.Sound env) :
    (evalRationalRangeWitness box code cache).Sound env := by
  induction code generalizing cache with
  | nil => exact hc
  | cons head rest ih =>
    obtain ⟨e,candidate⟩ := head
    apply ih
    intro q out hq
    dsimp only [evalRationalRangeWitness] at hq
    split_ifs at hq with heq
    · subst q
      exact Expr.rationalShallow_sound e box cache candidate out env hb hc hq
    · exact hc q out hq

def checkRationalRangeWitness (box : Nat → IntegralBounds)
    (code : List (Expr × IntegralBounds)) (target : Expr) : Option IntegralBounds :=
  evalRationalRangeWitness box code (fun _ => none) target

theorem checkRationalRangeWitness_sound (box : Nat → IntegralBounds)
    (code : List (Expr × IntegralBounds)) (target : Expr) (out : IntegralBounds)
    (h : checkRationalRangeWitness box code target = some out) (env : Nat → ℝ)
    (hb : ∀ n, (box n).Contains (env n)) : out.Contains (target.real env) :=
  evalRationalRangeWitness_sound box code (fun _ => none) env hb (by intro e r h; cases h) target out h

end MtlxSpec.Certified
