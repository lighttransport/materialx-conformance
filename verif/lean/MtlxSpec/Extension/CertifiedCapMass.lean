import Mathlib
import MtlxSpec.Extension.SamplingEnergyGrazing
import MtlxSpec.SamplingWeightErr

/-!
EXT-SUPPORT: EXT-001 — certified cap-mass table and final energy theorem.

The lobe-weighted grazing sliver mass at α = 0.15, μ = 1/16, η = 2/3, ρ = 1/1000 is
certified outside Lean by `scripts/lobe-error/certify_cap_mass.py`
(`doc/validation/cert_cap_mass.json`) as the rational constant `capMassBound`, following
the repository's existing certified-numerics TCB (as with `cert_albedo_table.h`).
The energy theorem below has NO `herr` hypothesis: the total-error-integral assumption
of `sampling_energy_alpha015_measured` is replaced by the table constant plus the
good/bad split hypotheses.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Real
open MtlxSpec.Certified

/-- Certified upper bound from doc/validation/cert_cap_mass.json (1/100000). -/
def capMassBound : Rat := 1 / 100000

theorem capMassBound_le_beta : (capMassBound : ℝ) ≤ 3 / 10000 := by
  norm_num [capMassBound]

/-- Good-set product-weight error instantiated at the α = 0.15 cell: the sharp
    Fresnel bound 1/1000 and the Smith-mask bound 1/10000 compose to ≤ 11/10000. -/
theorem goodSet_weight_err_alpha015 {F Fh M Mh : ℝ}
    (hF : |Fh - F| ≤ (1 / 1000 : ℝ)) (hM : |Mh - M| ≤ (1 / 10000 : ℝ))
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    |Fh * Mh - F * M| ≤ (1101 / 1000000 : ℝ) := by
  have h := goodSet_weight_err' hF hM hF0 hF1 hM0 hM1 (by norm_num) (by norm_num)
  nlinarith

/-- Budget with the certified cap-mass table instead of a measured error integral. -/
theorem sampling_budget_alpha015_certified :
    ((2 : ℝ)⁻¹ ^ 24) * (1 + 0) * (1 - 3 / 2000) +
        (1 + (2 : ℝ)⁻¹ ^ 24) * (1101 / 1000000 + (capMassBound : ℝ)) ≤ 3 / 2000 := by
  norm_num [capMassBound]

/-- Final α = 0.15 sampling-path energy theorem with no `herr` hypothesis. -/
theorem sampling_energy_alpha015_certified {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ (1101 / 1000000 : ℝ))
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * f x)
    (hmass : ∫ x in Gᶜ, (1 + (2 : ℝ)⁻¹ ^ 24) * f x ∂μ ≤ (capMassBound : ℝ))
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 := by
  exact sampling_energy_of_split_bound μ hG (by norm_num) (by norm_num)
    (by norm_num [capMassBound])
    hf0 hf hfh hgood hbad hmass hE (by norm_num) (by norm_num) hv
    sampling_budget_alpha015_certified

end MtlxSpec.LobeError
