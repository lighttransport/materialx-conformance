import Mathlib
import MtlxSpec.SamplingSplit

/-!
EXT-SUPPORT: EXT-001 — absolute complement bound for the good/bad split.

`SamplingSplit.sampling_energy_of_split_bound` bounds the off-good-set error by
`(1+u)·f`, which is too restrictive at the critical-angle sliver: there `f → 0`
while the binary32 input cosine can still be wrong by a ulp.  This module keeps the
same structural assembly but allows an arbitrary integrable bound `M` on the bad
set and only asks for its integral mass to be bounded.  That is the form needed by
the analytic cap-mass argument of EXT-001.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Real

/-- Sampling-path energy from a good/bad split with an ABSOLUTE bad-set bound.
On `G` the error is `eg`; off `G` it is bounded by `M x`, whose integral is `≤ beta`.
The budget is `u·up + (1+u)(eg + beta) ≤ δ`. -/
theorem sampling_energy_of_split_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh M : Ω → ℝ} {G : Set Ω} {eg beta up δ u v : ℝ}
    (hG : MeasurableSet G) (hu : 0 ≤ u) (heg : 0 ≤ eg) (hbeta : 0 ≤ beta)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hM : Integrable M μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ eg)
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ M x)
    (hmass : ∫ x in Gᶜ, M x ∂μ ≤ beta)
    (hE : ∫ x, f x ∂μ ≤ up) (hp : 0 < up + δ) (hcap : up + δ ≤ 1)
    (hv : Fl u (AlbedoTableCert.scale up δ * ∫ x, fh x ∂μ) v)
    (hbudget : u * up + (1 + u) * (eg + beta) ≤ δ) :
    v ≤ 1 := by
  have hsplit := integral_error_split_const μ hG hf hfh hM hgood hbad
  have hμG := measureReal_le_one μ G
  have hsum : |(∫ x, fh x ∂μ) - ∫ x, f x ∂μ| ≤ eg + beta := by
    nlinarith [hsplit, hmass, hμG, heg]
  have hR : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
  have hv' : Fl u (AlbedoTableCert.scale up δ * (∫ x, fh x ∂μ + 0)) v := by simpa using hv
  exact conservative_le_one_additive (R := ∫ x, f x ∂μ) (T := 0)
    (Rh := ∫ x, fh x ∂μ) (Th := 0)
    (up := up) (δ := δ) (u := u) (ρ := 0) (β := eg + beta) (v := v)
    hR le_rfl (by simpa using hE) hp hcap hu (le_refl 0) (by positivity) (by simpa using hsum)
    hv' (by simpa using hbudget)

end MtlxSpec.LobeError
