import MtlxSpec.IdealCapCell

/-! Dependency-aware positive normalization component upper bounds.
SPEC: MaterialX.PBRSpec.md L319-350
These are ideal-real bounds; no finite rounding claim is inferred.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def squareIntervalLower (a : Enclosure) : Rat :=
  if 0≤value a.lower then (value a.lower)^2
  else if value a.upper≤0 then (value a.upper)^2 else 0

theorem squareIntervalLower_nonneg (a : Enclosure) : 0≤squareIntervalLower a := by
  unfold squareIntervalLower
  split_ifs <;> positivity

theorem squareIntervalLower_le (a : Enclosure) (x : ℝ) (hx : a.Contains x) :
    (squareIntervalLower a:ℝ)≤x^2 := by
  unfold squareIntervalLower
  split_ifs with hl hu
  · have hlr : (0:ℝ)≤(value a.lower:ℝ) := by exact_mod_cast hl
    push_cast
    nlinarith [hx.2.1]
  · have hur : (value a.upper:ℝ)≤0 := by exact_mod_cast hu
    push_cast
    nlinarith [hx.2.2]
  · simpa using sq_nonneg x

theorem positiveComponentRatio_upper (A S z Z : ℝ) (hS : 0≤S) (hA : S≤A)
    (hz : 0<z) (hZ : z≤Z) :
    z/Real.sqrt (A+z^2)≤Z/Real.sqrt (S+Z^2) := by
  have hZ0 : 0<Z := hz.trans_le hZ
  have hA0 : 0≤A := hS.trans hA
  have hl : 0<Real.sqrt (A+z^2) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0<Real.sqrt (S+Z^2) := Real.sqrt_pos.mpr (by positivity)
  apply (div_le_div_iff₀ hl hr).mpr
  have hzsq : z^2≤Z^2 := by nlinarith
  have hp : z^2*S≤Z^2*A :=
    (mul_le_mul_of_nonneg_right hzsq hS).trans (mul_le_mul_of_nonneg_left hA (sq_nonneg Z))
  have hs1 := Real.sq_sqrt (show 0≤S+Z^2 by positivity)
  have hs2 := Real.sq_sqrt (show 0≤A+z^2 by positivity)
  have hsq : (z*Real.sqrt (S+Z^2))^2≤(Z*Real.sqrt (A+z^2))^2 := by
    rw [mul_pow,mul_pow,hs1,hs2]
    nlinarith
  have hleft := mul_pos hz hr
  have hright := mul_pos hZ0 hl
  nlinarith

def positiveNormalizedUpper (x y z : Enclosure) : Option Enclosure := do
  if 0<value z.upper then do
    let q := squareIntervalLower x+squareIntervalLower y+(value z.upper)^2
    let qb ← rationalRealBand q 0
    let den ← rangeSqrt qb
    let num ← rangePoint z.upper
    rangeDiv num den
  else none

theorem positiveNormalizedUpper_sound (xb yb zb out : Enclosure)
    (h : positiveNormalizedUpper xb yb zb=some out) (x y z : ℝ)
    (hx : xb.Contains x) (hy : yb.Contains y) (hz : zb.Contains z) :
    out.Finite ∧ z/Real.sqrt (x^2+y^2+z^2)≤(value out.upper:ℝ) := by
  unfold positiveNormalizedUpper at h
  split_ifs at h with hp
  obtain ⟨qb,hq,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨den,hd,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨num,hn,h⟩ := bindSome_exists _ _ _ h
  have hqb := rationalRealBand_sound _ _ qb hq
    ((squareIntervalLower xb+squareIntervalLower yb+(value zb.upper)^2:Rat):ℝ) (by simp)
  have hden := (rangeSqrt_sound _ _ _ hqb hd).2
  have hnum := (rangePoint_sound _ _ hn).2
  have hdiv := (rangeDiv_sound _ _ _ _ _ hnum hden h).2
  have hs : (0:ℝ)≤(squareIntervalLower xb:ℝ)+(squareIntervalLower yb:ℝ) := by
    exact_mod_cast add_nonneg (squareIntervalLower_nonneg xb) (squareIntervalLower_nonneg yb)
  have ha := add_le_add (squareIntervalLower_le xb x hx) (squareIntervalLower_le yb y hy)
  push_cast at hdiv
  refine ⟨hdiv.1,?_⟩
  by_cases hz0 : 0<z
  · have hb := positiveComponentRatio_upper (x^2+y^2) _ z (value zb.upper) hs ha hz0 hz.2.2
    exact hb.trans hdiv.2.2
  · have hzneg : z/Real.sqrt (x^2+y^2+z^2)≤0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hz0) (Real.sqrt_nonneg _)
    have hZ : (0:ℝ)≤(value zb.upper:ℝ) := by exact_mod_cast hp.le
    have hn : (0:ℝ)≤(value zb.upper:ℝ)/Real.sqrt
        ((squareIntervalLower xb:ℝ)+(squareIntervalLower yb:ℝ)+(value zb.upper:ℝ)^2) :=
      div_nonneg hZ (Real.sqrt_nonneg _)
    exact hzneg.trans (hn.trans hdiv.2.2)

def squareIntervalUpper (a : Enclosure) : Rat := max ((value a.lower)^2) ((value a.upper)^2)

theorem squareIntervalUpper_ge (a : Enclosure) (x : ℝ) (hx : a.Contains x) :
    x^2≤(squareIntervalUpper a:ℝ) := by
  by_cases hp : 0≤x
  · have hs : x^2≤(value a.upper:ℝ)^2 := by nlinarith [hx.2.2]
    exact hs.trans (by unfold squareIntervalUpper;exact_mod_cast (le_max_right ((value a.lower)^(2:Nat)) ((value a.upper)^(2:Nat))))
  · have hs : x^2≤(value a.lower:ℝ)^2 := by nlinarith [hx.2.1]
    exact hs.trans (by unfold squareIntervalUpper;exact_mod_cast (le_max_left ((value a.lower)^(2:Nat)) ((value a.upper)^(2:Nat))))

def positiveNormalizedLower (x y z : Enclosure) : Option Enclosure := do
  if 0<value z.lower then do
    let q := squareIntervalUpper x+squareIntervalUpper y+(value z.lower)^2
    let qb ← rationalRealBand q 0
    let den ← rangeSqrt qb
    let num ← rangePoint z.lower
    rangeDiv num den
  else none

theorem positiveNormalizedLower_sound (xb yb zb out : Enclosure)
    (h : positiveNormalizedLower xb yb zb=some out) (x y z : ℝ)
    (hx : xb.Contains x) (hy : yb.Contains y) (hz : zb.Contains z) :
    out.Finite ∧ (value out.lower:ℝ)≤z/Real.sqrt (x^2+y^2+z^2) := by
  unfold positiveNormalizedLower at h
  split_ifs at h with hp
  obtain ⟨qb,hq,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨den,hd,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨num,hn,h⟩ := bindSome_exists _ _ _ h
  have hqb := rationalRealBand_sound _ _ qb hq
    ((squareIntervalUpper xb+squareIntervalUpper yb+(value zb.lower)^2:Rat):ℝ) (by simp)
  have hden := (rangeSqrt_sound _ _ _ hqb hd).2
  have hnum := (rangePoint_sound _ _ hn).2
  have hdiv := (rangeDiv_sound _ _ _ _ _ hnum hden h).2
  have ha := add_le_add (squareIntervalUpper_ge xb x hx) (squareIntervalUpper_ge yb y hy)
  have hl : (0:ℝ)<(value zb.lower:ℝ) := by exact_mod_cast hp
  have hb := positiveComponentRatio_upper
    ((squareIntervalUpper xb:ℝ)+(squareIntervalUpper yb:ℝ)) (x^2+y^2) (value zb.lower) z
    (by positivity) ha hl hz.2.1
  push_cast at hdiv
  exact ⟨hdiv.1,hdiv.2.1.trans hb⟩


def signedNormalizedUpper (x y z : Enclosure) : Option Enclosure := do
  if value z.upper<0 then do
    let nz ← rangeNeg z
    let b ← positiveNormalizedLower x y nz
    some ⟨negate b.upper,negate b.lower⟩
  else positiveNormalizedUpper x y z

theorem signedNormalizedUpper_sound (xb yb zb out : Enclosure)
    (h : signedNormalizedUpper xb yb zb=some out) (x y z : ℝ)
    (hx : xb.Contains x) (hy : yb.Contains y) (hz : zb.Contains z) :
    out.Finite ∧ z/Real.sqrt (x^2+y^2+z^2)≤(value out.upper:ℝ) := by
  unfold signedNormalizedUpper at h
  split_ifs at h
  · obtain ⟨nz,hn,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨b,hb,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hs := positiveNormalizedLower_sound xb yb nz b hb x y (-z) hx hy
      (rangeNeg_sound zb nz z hz hn)
    constructor
    · simpa only [Enclosure.Finite,exponent_negate] using And.intro hs.1.2 hs.1.1
    · have hneg := neg_le_neg hs.2
      have hv := value_negate b.lower hs.1.1
      dsimp only
      rw [hv]
      push_cast
      simpa only [neg_sq,neg_div,neg_neg] using hneg
  · exact positiveNormalizedUpper_sound xb yb zb out h x y z hx hy hz

def signedNormalizedLower (x y z : Enclosure) : Option Enclosure := do
  if value z.lower<0 then do
    let nz ← rangeNeg z
    let b ← positiveNormalizedUpper x y nz
    some ⟨negate b.upper,negate b.lower⟩
  else positiveNormalizedLower x y z

theorem signedNormalizedLower_sound (xb yb zb out : Enclosure)
    (h : signedNormalizedLower xb yb zb=some out) (x y z : ℝ)
    (hx : xb.Contains x) (hy : yb.Contains y) (hz : zb.Contains z) :
    out.Finite ∧ (value out.lower:ℝ)≤z/Real.sqrt (x^2+y^2+z^2) := by
  unfold signedNormalizedLower at h
  split_ifs at h
  · obtain ⟨nz,hn,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨b,hb,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hs := positiveNormalizedUpper_sound xb yb nz b hb x y (-z) hx hy
      (rangeNeg_sound zb nz z hz hn)
    constructor
    · simpa only [Enclosure.Finite,exponent_negate] using And.intro hs.1.2 hs.1.1
    · have hneg := neg_le_neg hs.2
      have hv := value_negate b.upper hs.1.2
      dsimp only
      rw [hv]
      push_cast
      simpa only [neg_sq,neg_div,neg_neg] using hneg
  · exact positiveNormalizedLower_sound xb yb zb out h x y z hx hy hz

end MtlxSpec.Certified
