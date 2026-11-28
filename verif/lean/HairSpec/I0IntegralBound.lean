import HairSpec.I0Bound
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rigorous two-sided bounds for the longitudinal kernel

The exact normalization identity remains blocked (`HAIR-GAP-001`). This module
proves rigorous upper and lower bounds on the numerator integral

    ∫_{-1}^{1} exp(-s_i·s/v) · I₀(c_i·sqrt(1-s²)/v) ds

using only already-proved scalar bounds and totalized measure integrals:
`I₀ ≥ 1` gives the elementary lower bound `2v·sinh(s_i/v)/s_i`, and
`I₀ ≤ exp(x²/4)` gives the upper bound `2·exp(1/v + 1/(4v²))`. The bounds are
loose but rigorous; no axioms and no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

/-- The series definition of I₀ is measurable as a pointwise limit. -/
theorem measurable_hairBesselI0 : Measurable hairBesselI0 := by
  unfold hairBesselI0 besselI0Term
  apply Measurable.tsum
  intro n
  fun_prop

/-- A conservative constant bound on the numerator on `[-1, 1]`. -/
theorem numerator_bound {v si ci s : ℝ} (hv : 0 < v)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v) ≤
      exp (1 / v + 1 / (4 * v ^ 2)) := by
  have hsAbs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hsis : -(si * s) ≤ 1 := by
    have hsq : (si + s) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [hsi, hsAbs, abs_nonneg s, sq_abs s]
  have hExp : exp (-(si * s) / v) ≤ exp (1 / v) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right hsis hv.le
  have hsq' : s ^ 2 ≤ (1 : ℝ) ^ 2 := by
    exact (sq_le_sq).2 (by simpa using hsAbs)
  have hsSq : s ^ 2 ≤ 1 := by simpa using hsq'
  have hsNonneg : 0 ≤ 1 - s ^ 2 := by linarith
  have hroot : (sqrt (1 - s ^ 2)) ^ 2 ≤ 1 := by
    rw [sq_sqrt hsNonneg]
    have hsNonnegSq : 0 ≤ s ^ 2 := sq_nonneg s
    linarith
  have hprod : (ci * sqrt (1 - s ^ 2)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (ci * sqrt (1 - s ^ 2)), hci, hroot,
      sq_nonneg (ci - sqrt (1 - s ^ 2))]
  have hzSq : (ci * sqrt (1 - s ^ 2) / v) ^ 2 ≤ 1 / v ^ 2 := by
    have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
    calc
      (ci * sqrt (1 - s ^ 2) / v) ^ 2 =
          (ci * sqrt (1 - s ^ 2)) ^ 2 / v ^ 2 := by ring
      _ ≤ 1 / v ^ 2 := div_le_div_of_nonneg_right hprod hv2.le
  have hI0 : hairBesselI0 (ci * sqrt (1 - s ^ 2) / v) ≤
      exp (1 / (4 * v ^ 2)) := by
    calc
      hairBesselI0 (ci * sqrt (1 - s ^ 2) / v) ≤
          exp ((ci * sqrt (1 - s ^ 2) / v) ^ 2 / 4) :=
        hairBesselI0_le_exp_sq_div_four _
      _ ≤ exp (1 / (4 * v ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have h4 : (ci * sqrt (1 - s ^ 2) / v) ^ 2 / 4 ≤ (1 / v ^ 2) / 4 :=
          div_le_div_of_nonneg_right hzSq (by norm_num)
        have hEq : (1 / v ^ 2) / 4 = 1 / (4 * v ^ 2) := by
          field_simp [ne_of_gt hv]
        rwa [hEq] at h4
  calc
    exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v) ≤
        exp (1 / v) * exp (1 / (4 * v ^ 2)) :=
      mul_le_mul hExp hI0 (hairBesselI0_nonneg _) (Real.exp_pos _).le
    _ = exp (1 / v + 1 / (4 * v ^ 2)) := by rw [← Real.exp_add]

/-- Upper bound on the unnormalized numerator integral. -/
theorem numerator_integral_le (v si ci : ℝ) (hv : 0 < v)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) :
    (∫ s, exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v) ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) ≤
      2 * exp (1 / v + 1 / (4 * v ^ 2)) := by
  let f : ℝ → ℝ := fun s =>
    exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
  change (∫ s, f s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) ≤
    2 * exp (1 / v + 1 / (4 * v ^ 2))
  have hfMeas : Measurable f := by
    apply Measurable.mul
    · fun_prop
    · exact measurable_hairBesselI0.comp (by fun_prop)
  have hfAesm : AEStronglyMeasurable f (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    hfMeas.aestronglyMeasurable
  have hBound : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
      ‖f s‖ ≤ exp (1 / v + 1 / (4 * v ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h := numerator_bound hv hsi hci hs
    have hnonneg : 0 ≤ f s := mul_nonneg (Real.exp_pos _).le
      (hairBesselI0_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact h
  have hnorm := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Set.Icc (-1 : ℝ) 1)) hBound
  have hvol : (volume.restrict (Set.Icc (-1 : ℝ) 1)).real Set.univ = 2 := by
    simp
    norm_num
  rw [hvol] at hnorm
  calc
    ∫ s, f s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
        ‖∫ s, f s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))‖ := le_norm_self _
    _ ≤ exp (1 / v + 1 / (4 * v ^ 2)) * 2 := hnorm
    _ = 2 * exp (1 / v + 1 / (4 * v ^ 2)) := by ring

/-- Improved constant bound using `I₀ ≤ exp |·|`: the numerator is at most
`exp(2/v)`. For `v < 1/4` this is sharper than `exp(1/v + 1/(4v²))`. -/
theorem numerator_bound_exp_two {v si ci s : ℝ} (hv : 0 < v)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v) ≤
      exp (2 / v) := by
  have hsAbs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hsis : -(si * s) ≤ 1 := by
    have hsq : (si + s) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [hsi, hsAbs, abs_nonneg s, sq_abs s]
  have hExp : exp (-(si * s) / v) ≤ exp (1 / v) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsis hv.le)
  have hsSq : s ^ 2 ≤ 1 := by nlinarith [sq_abs s, hsAbs, abs_nonneg s]
  have hroot0 : 0 ≤ sqrt (1 - s ^ 2) := sqrt_nonneg _
  have hroot1 : sqrt (1 - s ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg s]
  have hciAbs : |ci| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hprod : |ci| * sqrt (1 - s ^ 2) ≤ 1 := by
    nlinarith [abs_nonneg ci, hroot0]
  have harg : |ci * sqrt (1 - s ^ 2) / v| ≤ 1 / v := by
    rw [abs_div, abs_of_pos hv]
    gcongr
    rw [abs_mul, abs_of_nonneg hroot0]
    exact hprod
  have hI0 : hairBesselI0 (ci * sqrt (1 - s ^ 2) / v) ≤ exp (1 / v) :=
    (hairBesselI0_le_exp_abs _).trans (Real.exp_le_exp.mpr harg)
  calc
    exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v) ≤
        exp (1 / v) * exp (1 / v) :=
      mul_le_mul hExp hI0 (hairBesselI0_nonneg _) (Real.exp_pos _).le
    _ = exp (2 / v) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Upper bound on the unnormalized numerator integral (improved small-`v`
branch). -/
theorem numerator_integral_le_exp_two (v si ci : ℝ) (hv : 0 < v)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) :
    (∫ s, exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
      ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) ≤ 2 * exp (2 / v) := by
  let f : ℝ → ℝ := fun s =>
    exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
  change (∫ s, f s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) ≤ 2 * exp (2 / v)
  have hfMeas : Measurable f := by
    apply Measurable.mul
    · fun_prop
    · exact measurable_hairBesselI0.comp (by fun_prop)
  have hfAesm : AEStronglyMeasurable f (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    hfMeas.aestronglyMeasurable
  have hBound : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
      ‖f s‖ ≤ exp (2 / v) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h := numerator_bound_exp_two hv hsi hci hs
    have hnonneg : 0 ≤ f s := mul_nonneg (Real.exp_pos _).le
      (hairBesselI0_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact h
  have hnorm := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Set.Icc (-1 : ℝ) 1)) hBound
  have hvol : (volume.restrict (Set.Icc (-1 : ℝ) 1)).real Set.univ = 2 := by
    simp
    norm_num
  rw [hvol] at hnorm
  calc
    ∫ s, f s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
        ‖∫ s, f s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))‖ := le_norm_self _
    _ ≤ exp (2 / v) * 2 := hnorm
    _ = 2 * exp (2 / v) := by ring

/-- Combined numerator bound: the smaller of the two proved constants. -/
theorem numerator_integral_le_min (v si ci : ℝ) (hv : 0 < v)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) :
    (∫ s, exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
      ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) ≤
      min (2 * exp (1 / v + 1 / (4 * v ^ 2))) (2 * exp (2 / v)) := by
  exact le_min (numerator_integral_le v si ci hv hsi hci)
    (numerator_integral_le_exp_two v si ci hv hsi hci)

/-- Upper bound on the normalized longitudinal integral (the quantity that
would equal one if the exact normalization identity were available). -/
theorem longitudinal_kernel_integral_le (v si ci : ℝ) (hv : 0 < v)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) :
    (∫ s, exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
      ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) / (2 * v * sinh (1 / v)) ≤
      exp (1 / v + 1 / (4 * v ^ 2)) / (v * sinh (1 / v)) := by
  have hnum := numerator_integral_le v si ci hv hsi hci
  have hden : 0 < 2 * v * sinh (1 / v) := by
    apply mul_pos
    · positivity
    · exact Real.sinh_pos_iff.mpr (by positivity)
  have hdiv := div_le_div_of_nonneg_right hnum hden.le
  calc
    (∫ s, exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
        ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) / (2 * v * sinh (1 / v)) ≤
        (2 * exp (1 / v + 1 / (4 * v ^ 2))) / (2 * v * sinh (1 / v)) := hdiv
    _ = exp (1 / v + 1 / (4 * v ^ 2)) / (v * sinh (1 / v)) := by ring

/-- The elementary exponential integral on `[-1, 1]`: exact value for the
lower-bound comparison. -/
theorem integral_exp_neg_mul_Icc {a : ℝ} (ha : a ≠ 0) :
    (∫ s, exp (-(a * s)) ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) =
      2 * sinh a / a := by
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (-1 : ℝ)) (b := 1))]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun s => -exp (-(a * s)) / a) (exp (-(a * s))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => -(a * s)) (-a) s := by
      have h := ((hasDerivAt_id s).const_mul a).neg
      have hfun : (-fun y : ℝ => a * id y) = fun y => -(a * y) := by
        funext y; simp
      have hder : (-(a * 1) : ℝ) = -a := by ring
      rwa [hfun, hder] at h
    have h2 : HasDerivAt (fun s : ℝ => exp (-(a * s))) (exp (-(a * s)) * (-a)) s :=
      (Real.hasDerivAt_exp _).comp s h1
    have h3 : HasDerivAt (fun s => exp (-(a * s)) / a) (exp (-(a * s)) * (-a) / a) s :=
      h2.div_const a
    have h4 := h3.neg
    have hfun : (-fun s : ℝ => exp (-(a * s)) / a) = fun s => -exp (-(a * s)) / a := by
      funext y; simp [neg_div]
    have hder : (-(exp (-(a * s)) * (-a) / a) : ℝ) = exp (-(a * s)) := by
      field_simp [ha]
    rwa [hfun, hder] at h4
  have hint : IntervalIntegrable (fun s => exp (-(a * s))) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f := fun s => -exp (-(a * s)) / a) (f' := fun s => exp (-(a * s)))
    (by intro x _; exact hderiv x) hint
  rw [h]
  have hval : -exp (-(a * 1)) / a - -exp (-(a * -1)) / a = 2 * sinh a / a := by
    rw [Real.sinh_eq]
    field_simp [ha]
    ring
  simpa using hval

/-- Lower bound on the numerator integral: `I₀ ≥ 1` alone gives the bare
exponential integral. -/
theorem numerator_integral_ge_exp (v si ci : ℝ) (hv : 0 < v)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) :
    (∫ s, exp (-(si * s) / v) ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) ≤
      ∫ s, exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
        ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  let f : ℝ → ℝ := fun s =>
    exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
  change (∫ s, exp (-(si * s) / v) ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) ≤
    ∫ s, f s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))
  have hfMeas : Measurable f := by
    apply Measurable.mul
    · fun_prop
    · exact measurable_hairBesselI0.comp (by fun_prop)
  have hvolfinite : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) < ⊤ := by simp
  have hf_int : Integrable f (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    apply IntegrableOn.of_bound hvolfinite hfMeas.aestronglyMeasurable
      (exp (1 / v + 1 / (4 * v ^ 2)) + 1)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hbound := numerator_bound hv hsi hci hs
    have hnonneg : 0 ≤ f s := mul_nonneg (Real.exp_pos _).le (hairBesselI0_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    linarith
  have hg_int : Integrable (fun s => exp (-(si * s) / v))
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    have hc : Continuous (fun s : ℝ => exp (-(si * s) / v)) := by fun_prop
    exact hc.integrableOn_Icc
  apply integral_mono hg_int hf_int
  intro s
  simpa using mul_le_mul_of_nonneg_left (hairBesselI0_ge_one _)
    (Real.exp_pos (-(si * s) / v)).le

/-- Evaluated lower bound for positive `s_i`: the numerator integral dominates
`2v·sinh(s_i/v)/s_i`. -/
theorem numerator_integral_ge_sinh (v si ci : ℝ) (hv : 0 < v) (hsi0 : 0 < si)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) :
    2 * v * sinh (si / v) / si ≤
      ∫ s, exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
        ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have h := numerator_integral_ge_exp v si ci hv hsi hci
  have hsi_ne : si ≠ 0 := ne_of_gt hsi0
  have ha : si / v ≠ 0 := div_ne_zero hsi_ne (ne_of_gt hv)
  have heval := integral_exp_neg_mul_Icc (a := si / v) ha
  have hfun : (fun s : ℝ => exp (-((si / v) * s))) = fun s => exp (-(si * s) / v) := by
    funext s; congr 1; ring
  rw [hfun] at heval
  rw [heval] at h
  have hEq : 2 * sinh (si / v) / (si / v) = 2 * v * sinh (si / v) / si := by
    field_simp [ne_of_gt hv, hsi_ne]
  linarith [hEq]

/-- Normalized lower bound: the normalized longitudinal integral is at least
`sinh(s_i/v) / (s_i·sinh(1/v))`. Together with `longitudinal_kernel_integral_le`
this brackets the quantity that the exact identity would pin to one. -/
theorem longitudinal_kernel_integral_ge (v si ci : ℝ) (hv : 0 < v) (hsi0 : 0 < si)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) :
    sinh (si / v) / (si * sinh (1 / v)) ≤
      (∫ s, exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
        ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) / (2 * v * sinh (1 / v)) := by
  have h := numerator_integral_ge_sinh v si ci hv hsi0 hsi hci
  have hden : 0 < 2 * v * sinh (1 / v) := by
    apply mul_pos
    · positivity
    · exact Real.sinh_pos_iff.mpr (by positivity)
  have hdiv := div_le_div_of_nonneg_right h hden.le
  calc
    sinh (si / v) / (si * sinh (1 / v)) =
        (2 * v * sinh (si / v) / si) / (2 * v * sinh (1 / v)) := by
      field_simp [ne_of_gt hv, ne_of_gt hsi0,
        ne_of_gt (Real.sinh_pos_iff.mpr (by positivity : (0 : ℝ) < 1 / v))]
    _ ≤ _ := hdiv

/-- Two-sided bracket for the normalized longitudinal integral. -/
theorem longitudinal_kernel_integral_bracket (v si ci : ℝ) (hv : 0 < v) (hsi0 : 0 < si)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) :
    sinh (si / v) / (si * sinh (1 / v)) ≤
        (∫ s, exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
          ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) / (2 * v * sinh (1 / v)) ∧
      (∫ s, exp (-(si * s) / v) * hairBesselI0 (ci * sqrt (1 - s ^ 2) / v)
          ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) / (2 * v * sinh (1 / v)) ≤
        exp (1 / v + 1 / (4 * v ^ 2)) / (v * sinh (1 / v)) :=
  ⟨longitudinal_kernel_integral_ge v si ci hv hsi0 hsi hci,
   longitudinal_kernel_integral_le v si ci hv hsi hci⟩

end HairSpec
