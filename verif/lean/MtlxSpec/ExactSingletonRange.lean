import MtlxSpec.IntervalExpr

/-! Exact singleton add/multiply nodes need no artificial neighboring ulps.
All other cases retain the existing outward interval arithmetic. -/
namespace MtlxSpec.Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem roundRat_inexact_false_value (q : Rat) (nz : Bool)
    (h : (roundRat q nz).flags.inexact=false) : value (roundRat q nz).bits=q := by
  have ha : (if q<0 then -q else q)=|q| := by
    split_ifs with hn
    · exact (abs_of_neg hn).symm
    · exact (abs_of_nonneg (le_of_not_gt hn)).symm
  by_cases ho : magnitudeRat maxFinite+pow2 103≤|q|
  · simp [roundRat,ha,ho] at h
  · have hm : magnitudeRat (nearestMagnitude |q|)=|q| := by
      simpa [roundRat,ha,ho] using h
    rw [roundRat_bits_of_abs q nz (lt_of_not_ge ho),
      value_pack _ _ (nearestMagnitude_le_max _ (abs_nonneg _)),hm]
    by_cases hz : q=0
    · subst q;cases nz <;> simp
    · by_cases hn : q<0
      · simp [hz,hn,abs_of_neg hn]
      · simp [hz,hn,abs_of_nonneg (le_of_not_gt hn)]

def exactSingletonAdd (a b : Enclosure) : Option Enclosure :=
  let result := add a.lower b.lower
  if a.WellFormed ∧ b.WellFormed ∧ a.lower=a.upper ∧ b.lower=b.upper ∧
      result.flags.inexact=false ∧ exponent result.bits<255 then
    some ⟨result.bits,result.bits⟩
  else rangeAdd a b

def exactSingletonMul (a b : Enclosure) : Option Enclosure :=
  let result := mul a.lower b.lower
  if a.WellFormed ∧ b.WellFormed ∧ a.lower=a.upper ∧ b.lower=b.upper ∧
      result.flags.inexact=false ∧ exponent result.bits<255 then
    some ⟨result.bits,result.bits⟩
  else rangeMul a b

private theorem singleton_contains_eq (a : Enclosure) (x : ℝ)
    (h : a.Contains x) (he : a.lower=a.upper) : x=(value a.lower:ℝ) := by
  have hu : x≤(value a.lower:ℝ) := by simpa only [←he] using h.2.2
  exact le_antisymm hu h.2.1

theorem exactSingletonAdd_sound (a b out : Enclosure) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) (h : exactSingletonAdd a b=some out) :
    out.Contains (x+y) := by
  unfold exactSingletonAdd at h
  dsimp only at h
  split_ifs at h with hg
  · cases Option.some.inj h
    have he := roundRat_inexact_false_value (value a.lower+value b.lower)
      (sign a.lower && sign b.lower)
      (by simpa only [add_of_finite _ _ ha.1.1 hb.1.1] using hg.2.2.2.2.1)
    rw [singleton_contains_eq a x ha hg.2.2.1,singleton_contains_eq b y hb hg.2.2.2.1]
    have hv : (value (add a.lower b.lower).bits:ℝ)=(value a.lower:ℝ)+(value b.lower:ℝ) := by
      rw [add_of_finite _ _ ha.1.1 hb.1.1,he];push_cast;rfl
    exact ⟨⟨hg.2.2.2.2.2,hg.2.2.2.2.2⟩,hv.le,hv.ge⟩
  · exact rangeAdd_sound a b out x y ha hb h

theorem exactSingletonMul_sound (a b out : Enclosure) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) (h : exactSingletonMul a b=some out) :
    out.Contains (x*y) := by
  unfold exactSingletonMul at h
  dsimp only at h
  split_ifs at h with hg
  · cases Option.some.inj h
    have he := roundRat_inexact_false_value (value a.lower*value b.lower)
      (sign a.lower != sign b.lower)
      (by simpa only [mul_of_finite _ _ ha.1.1 hb.1.1] using hg.2.2.2.2.1)
    rw [singleton_contains_eq a x ha hg.2.2.1,singleton_contains_eq b y hb hg.2.2.2.1]
    have hv : (value (mul a.lower b.lower).bits:ℝ)=(value a.lower:ℝ)*(value b.lower:ℝ) := by
      rw [mul_of_finite _ _ ha.1.1 hb.1.1,he];push_cast;rfl
    exact ⟨⟨hg.2.2.2.2.2,hg.2.2.2.2.2⟩,hv.le,hv.ge⟩
  · exact rangeMul_sound a b out x y ha hb h

end MtlxSpec.Binary32

namespace MtlxSpec.Certified
open Binary32
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def Expr.exactRange : Expr → (Nat → Enclosure) → Option Enclosure
  | .var n, env => if (env n).WellFormed then some (env n) else none
  | .lit x, _ => rangePoint x
  | .neg a, env => do let x ← a.exactRange env; rangeNeg x
  | .add a b, env => do let x ← a.exactRange env; let y ← b.exactRange env; exactSingletonAdd x y
  | .sub a b, env => do let x ← a.exactRange env; let y ← b.exactRange env; rangeSub x y
  | .mul a b, env => do let x ← a.exactRange env; let y ← b.exactRange env; exactSingletonMul x y
  | .inv a, env => do let x ← a.exactRange env; rangeInv x
  | .divide a b, env => do let x ← a.exactRange env; let y ← b.exactRange env; rangeDiv x y
  | .sqrt a, env => do let x ← a.exactRange env; rangeSqrt x
  | .ifLE0 c a b, env => do
      let condition ← c.exactRange env
      if value condition.upper≤0 then a.exactRange env
      else if 0<value condition.lower then b.exactRange env else none

theorem Expr.exactRange_sound (expr : Expr) (box : Nat → Enclosure) (env : Nat → ℝ)
    (hEnv : ∀ n, (box n).Contains (env n)) (out : Enclosure)
    (he : expr.exactRange box=some out) : out.Contains (expr.real env) := by
  induction expr generalizing out with
  | var n =>
    simp only [Expr.exactRange] at he
    split_ifs at he with h
    cases (Option.some.inj he)
    exact hEnv n
  | lit x => exact (rangePoint_sound x out he).2
  | neg a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact rangeNeg_sound x out _ (ih _ hx) he
  | add a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact exactSingletonAdd_sound x y out _ _ (iha _ hx) (ihb _ hy) he
  | sub a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact rangeSub_sound x y out _ _ (iha _ hx) (ihb _ hy) he
  | mul a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact exactSingletonMul_sound x y out _ _ (iha _ hx) (ihb _ hy) he
  | inv a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact (rangeInv_sound x out _ (ih _ hx) he).2
  | divide a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact (rangeDiv_sound x y out _ _ (iha _ hx) (ihb _ hy) he).2
  | sqrt a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact (rangeSqrt_sound x out _ (ih _ hx) he).2
  | ifLE0 c a b ihc iha ihb =>
    obtain ⟨condition,hc,he⟩ := bindSome_exists _ _ _ he
    have hcond := ihc _ hc
    split_ifs at he with hle hgt
    · have hbranch : c.real env ≤ 0 := by
        have hu : (value condition.upper:ℝ) ≤ 0 := by exact_mod_cast hle
        exact hcond.2.2.trans hu
      simpa only [Expr.real,if_pos hbranch] using iha _ he
    · have hbranch : ¬c.real env ≤ 0 := by
        have hl : (0:ℝ) < (value condition.lower:ℝ) := by exact_mod_cast hgt
        linarith [hcond.2.1]
      simpa only [Expr.real,if_neg hbranch] using ihb _ he

end MtlxSpec.Certified
