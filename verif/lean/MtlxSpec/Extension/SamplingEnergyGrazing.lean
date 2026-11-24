import Mathlib
import MtlxSpec.SamplingSplit

/-!
EXT-SUPPORT: EXT-001 — the alpha=0.15 energy theorem with a grazing good/bad split.

The existing `sampling_energy_alpha015_split` fixes the good set `{oh≥1/2, nl≥1/16}`
whose bad-set mass exceeds the budget.  Here the good set is arbitrary; the only
hypotheses are a good-set absolute error `11/10000` (from the uniform sharp-Fresnel
bound plus the mask bound), a coarse off-good-set error `(1+u)·f`, and an
error-weighted bad-set mass `3/10000`.  The latter is the lobe-weighted grazing
sliver mass studied in `doc/validation/grazing-sliver-budget-2026-11-24.md`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Real

/-- Budget check for the sharper good-set bound and a 3/10000 bad-set mass. -/
theorem sampling_budget_alpha015_grazing :
    ((2 : ℝ)⁻¹ ^ 24) * (1 + 0) * (1 - 3 / 2000) +
        (1 + (2 : ℝ)⁻¹ ^ 24) * (11 / 10000 + 3 / 10000) ≤ 3 / 2000 := by
  norm_num

/-- Concrete alpha=0.15 sampling-path theorem with a generic grazing split. -/
theorem sampling_energy_alpha015_grazing {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ (11 / 10000 : ℝ))
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * f x)
    (hmass : ∫ x in Gᶜ, (1 + (2 : ℝ)⁻¹ ^ 24) * f x ∂μ ≤ 3 / 10000)
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 := by
  exact sampling_energy_of_split_bound μ hG (by norm_num) (by norm_num) (by norm_num)
    hf0 hf hfh hgood hbad hmass hE (by norm_num) (by norm_num) hv
    sampling_budget_alpha015_grazing

end MtlxSpec.LobeError
