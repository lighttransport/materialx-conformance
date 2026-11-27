import HairSpec.I0Bound
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Rigorous integral upper bound for the longitudinal kernel

The exact normalization identity remains blocked (`HAIR-GAP-001`). This module
proves a conservative upper bound on the numerator integral

    ∫_{-1}^{1} exp(-s_i·s/v) · I₀(c_i·sqrt(1-s²)/v) ds

using only already-proved scalar bounds and totalized measure integrals. The
bound is loose but rigorous; no axioms and no `sorry`.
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

end HairSpec
