import Mathlib

/-! EXT-SUPPORT: EXT-003 — polar coordinates on the unit disk, for the cap law of the `lb_half` sampler.

`lintegral_disk_polar`: `∫_{x² + y² < 1} G = ∫_{(0,1) × (-π, π)} r G(r cos φ, r sin φ) dr dφ`, from Mathlib's
`lintegral_comp_polarCoord_symm`. -/

namespace MtlxSpec.LightBsdf.HalfCap

open MeasureTheory Set Real
open scoped ENNReal

theorem lintegral_disk_polar (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in {q : ℝ × ℝ | q.1 * q.1 + q.2 * q.2 < 1}, G q =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 * G (p.1 * cos p.2, p.1 * sin p.2) := by
  set D : Set (ℝ × ℝ) := {q | q.1 * q.1 + q.2 * q.2 < 1} with hD
  have hDm : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have h1 := lintegral_comp_polarCoord_symm (D.indicator G)
  rw [← lintegral_indicator hDm, ← h1]
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
  have hbox : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) := measurableSet_Ioo.prod measurableSet_Ioo
  have htm : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hsymm : ∀ p : ℝ × ℝ, polarCoord.symm p = (p.1 * cos p.2, p.1 * sin p.2) := fun p => rfl
  have key : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (D.indicator G) (polarCoord.symm p) =
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π).indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * G (p.1 * cos p.2, p.1 * sin p.2)) p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hsq : (p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) = p.1 * p.1 := by
      nlinarith [sin_sq_add_cos_sq p.2]
    by_cases h : p.1 < 1
    · have hmem : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π := ⟨⟨hp1, h⟩, hp.2⟩
      have hD' : polarCoord.symm p ∈ D := by
        rw [hsymm]
        change (p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) < 1
        rw [hsq]; nlinarith
      rw [indicator_of_mem hmem, indicator_of_mem hD', hsymm]
      simp
    · have hmem : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π := fun hh => h hh.1.2
      have hD' : polarCoord.symm p ∉ D := by
        rw [hsymm]
        change ¬ ((p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) < 1)
        rw [hsq]; nlinarith
      rw [indicator_of_notMem hmem, indicator_of_notMem hD']
      simp
  rw [setLIntegral_congr_fun htm key, lintegral_indicator hbox, Measure.restrict_restrict hbox,
    inter_eq_left.2 hsub]

end MtlxSpec.LightBsdf.HalfCap
