import MtlxSpec.OpenPBRGgx
import Mathlib.Analysis.Real.Pi.Bounds

namespace MtlxSpec.OpenPbr
open MeasureTheory Real Set
noncomputable section
set_option maxHeartbeats 2000000

/-- SPEC: MaterialX.PBRSpec.md L375-389. Normalize only excess energy. -/
def normalize (f : ℝ → ℝ) (hi : Integrable f polarMeasure) (hn : ∀ t, 0 ≤ f t) :
    EnergyLobe polarMeasure :=
  let k := max 1 (directionalEnergy polarMeasure f)
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  ⟨fun t => f t / k, hi.div_const _, fun t => div_nonneg (hn t) hk.le, by
    unfold directionalEnergy
    rw [integral_div, div_le_one hk]
    exact le_max_right _ _⟩

/-- SPEC: MaterialX.PBRSpec.md L2352-2375.
SPEC-ISSUE: LEAN-704 — the fitted offset can outweigh the Gaussian at normal view. -/
def amplitude (x y : ℝ) : ℝ :=
  let s := y*(0.0206607+1.58491*y)/(0.0379424+y*(1.32227+y))
  let m := y*(-0.193854+y*(-1.14885+y*(1.7932-0.95943*y^2)))/(0.046391+y)
  let o := y*(0.000654023+(-0.0207818+0.119681*y)*y)/(1.26264+y*(-1.92021+y))
  exp (-((x-m)/s)^2/2)/(s*√(2*π))+o

theorem amplitude_negative : amplitude 1 (1/10) < 0 := by
  have he : exp (-72) < 1/1000000 := by
    rw [Real.exp_neg, ← one_div, one_div_lt_one_div (by positivity) (by norm_num)]
    have h := Real.add_one_le_exp 1
    have h2 : (2:ℝ)^72 ≤ exp 72 := by
      convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : 2 ≤ exp 1) 72 using 1
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hs : 2 ≤ √(2*π) := by
    apply Real.le_sqrt_of_sq_le
    linarith [pi_gt_three]
  norm_num [amplitude]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hs
  rw [div_lt_iff₀ (by positivity)]
  exact lt_trans (lt_of_le_of_lt (exp_le_exp.mpr (by norm_num)) he) (by linarith)

/-- SPEC: MaterialX.PBRSpec.md L2312-2349. Squared length of the inverse LTC transform. -/
def lenSq (a b : ℝ) (p : ℝ × ℝ) :=
  (a*sin p.1*cos p.2+b*cos p.1)^2+(a*sin p.1*sin p.2)^2+cos p.1^2

theorem len_pos (a b : ℝ) (ha : 0 < a) (p : ℝ × ℝ) : 0 < lenSq a b p := by
  unfold lenSq
  by_cases h : cos p.1 = 0
  · rw [h]
    have h1 := sin_sq_add_cos_sq p.1
    rw [h] at h1
    have he : (a*sin p.1*cos p.2)^2 + (a*sin p.1*sin p.2)^2 =
        a^2 * sin p.1^2 * (sin p.2^2+cos p.2^2) := by ring
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), he,
      sin_sq_add_cos_sq, show sin p.1^2 = 1 by linarith, mul_one]
    positivity
  · exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero h)

/-- SPEC: MaterialX.PBRSpec.md L2312-2375. Cosine-weighted LTC with polar Jacobian. -/
def ltc (a b E : ℝ) (p : ℝ × ℝ) :=
  max 0 E / π * (a/lenSq a b p)^2 * max 0 (cos p.1*sin p.1)

theorem ltc_integrable (a b E : ℝ) (ha : 0 < a) :
    Integrable (ltc a b E) (polarMeasure.prod azimuthMeasure) := by
  have hc : Continuous (ltc a b E) := by
    have hl : Continuous (lenSq a b) := by unfold lenSq; fun_prop
    have hd : Continuous (fun p => a/lenSq a b p) :=
      continuous_const.div hl (fun p => (len_pos a b ha p).ne')
    unfold ltc
    fun_prop
  rw [polarMeasure, azimuthMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- SPEC: MaterialX.PBRSpec.md L2312-2375. Normalize the untinted, nonnegative LTC. -/
def zeltner (x r : ℝ) (hx : 0 ≤ x) : EnergyLobe polarMeasure :=
  let y := max 0.01 (min 1 r)
  have hy : 0 < y := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let a := (2.58126*x+0.813703*y)*y/(1+0.310327*x^2+2.60994*x*y)
  let b := √(1-x)*(y-1)*y^3/(0.0000254053+1.71228*x-1.71506*x*y+1.34174*y^2)
  let f := ltc a b (amplitude x y)
  normalize (angularMarginal f) (angularMarginal_integrable _
    (ltc_integrable _ _ _ (by unfold a; positivity))) (by
      intro θ
      unfold angularMarginal
      split
      · apply integral_nonneg
        intro φ
        unfold f ltc
        positivity
      · exact le_rfl)
end
end MtlxSpec.OpenPbr
