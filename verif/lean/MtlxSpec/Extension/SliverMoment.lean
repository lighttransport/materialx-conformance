import Mathlib
import MtlxSpec.Extension.SliverPowerMass

/-!
EXT-SUPPORT: EXT-001 — Markov bound for a sublevel set of a positive function.

Generic measure-theoretic step for the analytic sliver-mass route: for positive `c`,
`μ{c < rho} ≤ rho^2 * ∫⁻ c^-2`.  A finite moment of order `p` gives the analogous
`rho^p` bound; at the grazing cell the measured `p = 3/2` moment is ~25.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Extension

open MeasureTheory ENNReal Real Set

/-- Markov inequality for `{c < rho}` from the second inverse moment. -/
theorem measure_sublevel_le_inverse_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {c : Ω → ℝ} (hc_meas : Measurable c) (hc_pos : ∀ x, 0 < c x)
    {rho : ℝ} (hrho : 0 < rho) :
    μ {x | c x < rho} ≤ ENNReal.ofReal (rho ^ 2) *
      ∫⁻ x, ENNReal.ofReal ((c x)⁻¹ ^ 2) ∂μ := by
  let f : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (rho ^ 2 * (c x)⁻¹ ^ 2)
  have hf_meas : AEMeasurable f μ := by
    exact (ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((hc_meas.inv).pow_const 2))).aemeasurable
  have hsub : {x | c x < rho} ⊆ {x | (1 : ℝ≥0∞) ≤ f x} := by
    intro x hx
    have hx' : c x < rho := hx
    have hcx : 0 < c x := hc_pos x
    have hlt : c x ^ 2 < rho ^ 2 := by nlinarith [sq_pos_of_pos hcx, sq_pos_of_pos hrho]
    have hgt : 1 < rho ^ 2 * (c x)⁻¹ ^ 2 := by
      rw [inv_pow]
      have hpos : 0 < c x ^ 2 := sq_pos_of_pos hcx
      have hdiv : 1 < rho ^ 2 / c x ^ 2 := (lt_div_iff₀ hpos).mpr (by simpa using hlt)
      simpa [div_eq_mul_inv] using hdiv
    dsimp [f]
    simpa using (ENNReal.ofReal_le_ofReal hgt.le)
  have hmarkov := meas_ge_le_lintegral_div hf_meas (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
  have hle : μ {x | c x < rho} ≤ μ {x | (1 : ℝ≥0∞) ≤ f x} := measure_mono hsub
  calc
    μ {x | c x < rho} ≤ μ {x | (1 : ℝ≥0∞) ≤ f x} := hle
    _ ≤ ∫⁻ x, f x ∂μ := by simpa using hmarkov
    _ = ENNReal.ofReal (rho ^ 2) * ∫⁻ x, ENNReal.ofReal ((c x)⁻¹ ^ 2) ∂μ := by
      -- ofReal(a*b) = ofReal a * ofReal b for nonnegative a, b; the lintegral of
      -- a constant times a measurable function is the constant times its integral.
      have hfun : f = fun x => ENNReal.ofReal (rho ^ 2) * ENNReal.ofReal ((c x)⁻¹ ^ 2) := by
        funext x
        rw [← ENNReal.ofReal_mul (sq_nonneg rho)]
      rw [hfun]
      change (∫⁻ x, ENNReal.ofReal (rho ^ 2) *
          ENNReal.ofReal ((c x)⁻¹ ^ 2) ∂μ) =
        ENNReal.ofReal (rho ^ 2) * ∫⁻ x, ENNReal.ofReal ((c x)⁻¹ ^ 2) ∂μ
      have hmeas2 : Measurable (fun x => ENNReal.ofReal ((c x)⁻¹ ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((hc_meas.inv).pow_const 2)
      rw [lintegral_const_mul (ENNReal.ofReal (rho ^ 2)) hmeas2]

end MtlxSpec.Extension
