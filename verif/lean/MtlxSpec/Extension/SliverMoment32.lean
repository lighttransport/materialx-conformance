import Mathlib
import MtlxSpec.Extension.SliverMoment

/-!
EXT-SUPPORT: EXT-001 — p = 3/2 Markov lemma for the grazing sliver.

The p = 2 moment `∫ c⁻²` diverges at grazing, but `∫ (c·sqrt c)⁻¹` is finite.
This module proves the corresponding Markov bound

    μ{c < rho} ≤ (rho·sqrt rho) * ∫⁻ (c·sqrt c)⁻¹ .

Together with a proved bound on the p = 3/2 moment (measured ~25 at the herr cell)
it closes the analytic cap-mass obligation.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Extension

open MeasureTheory ENNReal Real Set
set_option linter.unusedSimpArgs false

/-- Markov inequality for `{c < rho}` from the p = 3/2 inverse moment. -/
theorem measure_sublevel_le_inverse_sqrt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {c : Ω → ℝ} (hc_meas : Measurable c) (hc_pos : ∀ x, 0 < c x)
    {rho : ℝ} (hrho : 0 < rho) :
    μ {x | c x < rho} ≤ ENNReal.ofReal (rho * Real.sqrt rho) *
      ∫⁻ x, ENNReal.ofReal ((c x * Real.sqrt (c x))⁻¹) ∂μ := by
  let f : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (rho * Real.sqrt rho * (c x * Real.sqrt (c x))⁻¹)
  have hsqrt_meas : Measurable (fun x => Real.sqrt (c x)) := Real.continuous_sqrt.measurable.comp hc_meas
  have hf_meas : AEMeasurable f μ := by
    exact (ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((hc_meas.mul hsqrt_meas).inv))).aemeasurable
  have hsub : {x | c x < rho} ⊆ {x | (1 : ℝ≥0∞) ≤ f x} := by
    intro x hx
    have hx' : c x < rho := hx
    have hcx : 0 < c x := hc_pos x
    have hsqrt_lt : Real.sqrt (c x) < Real.sqrt rho := Real.sqrt_lt_sqrt (le_of_lt hcx) hx'
    have hprod_lt : c x * Real.sqrt (c x) < rho * Real.sqrt rho := by
      exact mul_lt_mul hx' (le_of_lt hsqrt_lt) (Real.sqrt_pos.mpr hcx) hrho.le
    have hpos : 0 < c x * Real.sqrt (c x) := mul_pos hcx (Real.sqrt_pos.mpr hcx)
    have hgt : 1 < rho * Real.sqrt rho * (c x * Real.sqrt (c x))⁻¹ := by
      have hdiv : 1 < (rho * Real.sqrt rho) / (c x * Real.sqrt (c x)) :=
        (lt_div_iff₀ hpos).mpr (by simpa using hprod_lt)
      simpa [div_eq_mul_inv] using hdiv
    dsimp [f]
    simpa using (ENNReal.ofReal_le_ofReal hgt.le)
  have hmarkov := meas_ge_le_lintegral_div hf_meas (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
  have hle : μ {x | c x < rho} ≤ μ {x | (1 : ℝ≥0∞) ≤ f x} := measure_mono hsub
  calc
    μ {x | c x < rho} ≤ μ {x | (1 : ℝ≥0∞) ≤ f x} := hle
    _ ≤ ∫⁻ x, f x ∂μ := by simpa using hmarkov
    _ = ENNReal.ofReal (rho * Real.sqrt rho) *
        ∫⁻ x, ENNReal.ofReal ((c x * Real.sqrt (c x))⁻¹) ∂μ := by
      have hfun : f = fun x => ENNReal.ofReal (rho * Real.sqrt rho) *
          ENNReal.ofReal ((c x * Real.sqrt (c x))⁻¹) := by
        funext x
        rw [← ENNReal.ofReal_mul (mul_nonneg hrho.le (Real.sqrt_nonneg rho))]
      rw [hfun]
      change (∫⁻ x, ENNReal.ofReal (rho * Real.sqrt rho) *
          ENNReal.ofReal ((c x * Real.sqrt (c x))⁻¹) ∂μ) =
        ENNReal.ofReal (rho * Real.sqrt rho) *
          ∫⁻ x, ENNReal.ofReal ((c x * Real.sqrt (c x))⁻¹) ∂μ
      have hmeas2 : Measurable (fun x => ENNReal.ofReal ((c x * Real.sqrt (c x))⁻¹)) :=
        ENNReal.measurable_ofReal.comp ((hc_meas.mul hsqrt_meas).inv)
      rw [lintegral_const_mul (ENNReal.ofReal (rho * Real.sqrt rho)) hmeas2]

end MtlxSpec.Extension
