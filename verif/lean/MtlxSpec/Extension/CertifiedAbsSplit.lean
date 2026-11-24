import Mathlib
import MtlxSpec.Extension.CertifiedCapMass
import MtlxSpec.Extension.SamplingSplitAbs

/-!
EXT-SUPPORT: EXT-001 — absolute bad-set split, discharging hbad.

`SamplingSplitAbs` accepts an arbitrary absolute bound M on the bad set.  Taking
`M = 1+u` (the range bound for sampled weights) removes the strong relative hypothesis
`hbad`; only the unweighted sliver mass, certified by
`doc/validation/cert_cap_mass.json` as `capMassUnweighted = 1/5000`, remains as data.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Real
open MtlxSpec.Certified

/-- Certified unweighted grazing sliver mass (1/5000). -/
def capMassUnweighted : Rat := 1 / 5000

theorem capMassUnweighted_nonneg : 0 ≤ capMassUnweighted := by norm_num [capMassUnweighted]

/-- Budget: 1/1000-scale good error plus the (1+u)-scaled 1/5000 mass fits 3/2000. -/
theorem sampling_budget_alpha015_abs :
    ((2 : ℝ)⁻¹ ^ 24) * (1 - 3 / 2000) +
        (1 + (2 : ℝ)⁻¹ ^ 24) *
          (1101 / 1000000 + (1 + (2 : ℝ)⁻¹ ^ 24) * (capMassUnweighted : ℝ)) ≤ 3 / 2000 := by
  norm_num [capMassUnweighted]

/-- Energy theorem with the bad-set range bound derived from weight ranges, not assumed. -/
theorem sampling_energy_alpha015_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ (1101 / 1000000 : ℝ))
    (hm : (μ Gᶜ).toReal ≤ (capMassUnweighted : ℝ))
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 := by
  have hbad : ∀ x ∉ G, |fh x - f x| ≤ (1 + (2 : ℝ)⁻¹ ^ 24) := by
    intro x hx
    exact abs_err_of_weight_range (hf0 x) (hf1 x) (hfh0 x) (hfh1 x) (by norm_num)
  have hmass : ∫ x in Gᶜ, (1 + (2 : ℝ)⁻¹ ^ 24) ∂μ ≤
      (1 + (2 : ℝ)⁻¹ ^ 24) * (capMassUnweighted : ℝ) := by
    exact bad_set_mass μ hG (by norm_num) hm
  have hMint : Integrable (fun _ : Ω => 1 + (2 : ℝ)⁻¹ ^ 24) μ := integrable_const _
  have hcR : (0 : ℝ) ≤ (capMassUnweighted : ℝ) := by exact_mod_cast capMassUnweighted_nonneg
  have hbeta0 : 0 ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * (capMassUnweighted : ℝ) :=
    mul_nonneg (by norm_num) hcR
  exact sampling_energy_of_split_abs μ hG (by norm_num) (by norm_num) hbeta0
    hf0 hf hfh hMint hgood hbad hmass hE (by norm_num)
    (by norm_num) hv sampling_budget_alpha015_abs

end MtlxSpec.LobeError
