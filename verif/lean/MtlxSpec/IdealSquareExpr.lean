import MtlxSpec.IdealNormalizeUpper

/-! Square-aware ideal-real expression enclosures.
SPEC: MaterialX.PBRSpec.md L319-350
The existing finite/common evaluator is unchanged. Repeated syntactically equal
factors can use exact square bounds only in this ideal-real evaluator.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def idealSquareRange (a : Enclosure) : Option Enclosure := do
  if a.WellFormed then do
    let lo := squareIntervalLower a
    let hi := max ((value a.lower)^2) ((value a.upper)^2)
    let out ← rationalRealBand ((lo+hi)/2) ((hi-lo)/2)
    some ⟨if value out.lower<0 then 0 else out.lower,out.upper⟩
  else none

theorem idealSquareRange_sound (a out : Enclosure) (h : idealSquareRange a=some out)
    (x : ℝ) (hx : a.Contains x) : out.Contains (x^2) := by
  unfold idealSquareRange at h
  split_ifs at h with ha
  obtain ⟨raw,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hlo := squareIntervalLower_le a x hx
  have hhi : x^2≤((max ((value a.lower)^2) ((value a.upper)^2):Rat):ℝ) := by
    push_cast
    by_cases hpos : 0≤x
    · apply le_trans _ (le_max_right _ _)
      nlinarith [hx.2.2]
    · apply le_trans _ (le_max_left _ _)
      nlinarith [hx.2.1]
  have hm : |x^2-(((squareIntervalLower a+max ((value a.lower)^2) ((value a.upper)^2))/2:Rat):ℝ)|≤
      (((max ((value a.lower)^2) ((value a.upper)^2)-squareIntervalLower a)/2:Rat):ℝ) := by
    push_cast at hlo hhi ⊢
    apply abs_le.mpr
    constructor <;> linarith
  have hb := rationalRealBand_sound _ _ raw hr (x^2) hm
  split_ifs with hn
  · have hf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
    refine ⟨⟨hf,hb.1.2⟩,?_,hb.2.2⟩
    simpa [value,toRat,exponent,magnitude,sign,magnitudeRat] using sq_nonneg x
  · exact hb

def Expr.idealRange : Expr → (Nat → Enclosure) → Option Enclosure
  | .var n, env => if (env n).WellFormed then some (env n) else none
  | .lit x, _ => rangePoint x
  | .neg a, env => do let x ← a.idealRange env; rangeNeg x
  | .add a b, env => do let x ← a.idealRange env; let y ← b.idealRange env; rangeAdd x y
  | .sub a b, env => do let x ← a.idealRange env; let y ← b.idealRange env; rangeSub x y
  | .mul a b, env => do
      let x ← a.idealRange env
      if a=b then idealSquareRange x else do
        let y ← b.idealRange env
        rangeMul x y
  | .inv a, env => do let x ← a.idealRange env; rangeInv x
  | .divide a b, env => do let x ← a.idealRange env; let y ← b.idealRange env; rangeDiv x y
  | .sqrt a, env => do let x ← a.idealRange env; idealSqrtRange x
  | .ifLE0 c a b, env => do
      let condition ← c.idealRange env
      if a=exprZero ∧ b=c then nonnegativePartRange condition
      else if value condition.upper ≤ 0 then a.idealRange env
      else if 0 < value condition.lower then b.idealRange env
      else do
        let x ← a.idealRange env
        let y ← b.idealRange env
        some (hull x y)

theorem Expr.idealRange_sound (expr : Expr) (box : Nat → Enclosure) (env : Nat → ℝ)
    (hEnv : ∀ n, (box n).Contains (env n)) (out : Enclosure)
    (he : expr.idealRange box=some out) : out.Contains (expr.real env) := by
  induction expr generalizing out with
  | var n =>
    simp only [Expr.idealRange] at he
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
    exact rangeAdd_sound x y out _ _ (iha _ hx) (ihb _ hy) he
  | sub a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact rangeSub_sound x y out _ _ (iha _ hx) (ihb _ hy) he
  | mul a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists (a.idealRange box)
      (fun x => if a=b then idealSquareRange x else (b.idealRange box).bind (fun y => rangeMul x y)) out he
    split_ifs at he with hab
    · have hs := idealSquareRange_sound x out he (a.real env) (iha _ hx)
      simpa only [Expr.real,← hab,pow_two] using hs
    · obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
      exact rangeMul_sound x y out _ _ (iha _ hx) (ihb _ hy) he
  | inv a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact (rangeInv_sound x out _ (ih _ hx) he).2
  | divide a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact (rangeDiv_sound x y out _ _ (iha _ hx) (ihb _ hy) he).2
  | sqrt a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact idealSqrtRange_sound x out he _ (ih _ hx)
  | ifLE0 c a b ihc iha ihb =>
    obtain ⟨condition,hc,he⟩ := bindSome_exists _ _ _ he
    have hcond := ihc _ hc
    split_ifs at he with hspecial hle hgt
    · have hp := nonnegativePartRange_sound condition out he (c.real env) hcond
      obtain ⟨ha,hb⟩ := hspecial
      subst a
      subst b
      by_cases hc : c.real env≤0
      · simpa only [Expr.real,exprZero_real,if_pos hc,max_eq_left hc] using hp
      · simpa only [Expr.real,exprZero_real,if_neg hc,max_eq_right (le_of_not_ge hc)] using hp
    · have hbranch : c.real env ≤ 0 := by
        have hu : (value condition.upper:ℝ) ≤ 0 := by exact_mod_cast hle
        exact hcond.2.2.trans hu
      simpa only [Expr.real,if_pos hbranch] using iha _ he
    · have hbranch : ¬c.real env ≤ 0 := by
        have hl : (0:ℝ) < (value condition.lower:ℝ) := by exact_mod_cast hgt
        linarith [hcond.2.1]
      simpa only [Expr.real,if_neg hbranch] using ihb _ he
    · obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
      obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
      cases Option.some.inj he
      have ha := iha _ hx
      have hb := ihb _ hy
      by_cases hc : c.real env≤0
      · simpa only [Expr.real,if_pos hc] using hull_contains_left x y _ ha hb.1
      · simpa only [Expr.real,if_neg hc] using hull_contains_right x y _ ha.1 hb

end MtlxSpec.Certified
