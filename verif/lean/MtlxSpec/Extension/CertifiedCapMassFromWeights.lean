import Mathlib
import MtlxSpec.Extension.CertifiedCapMass
import MtlxSpec.Extension.GoodSetFromFl

/-!
EXT-SUPPORT: EXT-001 — `hgood` derived from the weight-level error.

`CertifiedCapMass.sampling_energy_alpha015_certified` takes the good-set error as
a hypothesis:

    hgood : ∀ x ∈ G, |fh x - f x| ≤ 1101 / 1000000

This module removes it.  Given the weight-level relative bound
`|fh x - f x| ≤ (1101/1000000) · |f x|` on the good set — which
`GoodSetFromFl.lobe_weight_rel_error_24` supplies from the per-step `Fl u24`
facts of the assembly chains — and the pointwise weight bound `|f x| ≤ 1` from
`SmithMaskEnergy`, `goodSet_error_abs` gives `hgood` outright.

So the certified energy theorem no longer needs a numerically motivated absolute
error constant: it needs the per-direction `Fl` facts, which is the remaining
derived-range obligation.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Real

/-- The α = 0.15 certified energy theorem with `hgood` *derived* from the
weight-level relative error and the pointwise weight bound. -/
theorem sampling_energy_alpha015_certified_from_weights
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hWrel : ∀ x ∈ G, |fh x - f x| ≤ (1101 / 1000000 : ℝ) * |f x|)
    (hf1 : ∀ x ∈ G, |f x| ≤ 1)
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * f x)
    (hmass : ∫ x in Gᶜ, (1 + (2 : ℝ)⁻¹ ^ 24) * f x ∂μ ≤ (capMassBound : ℝ))
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 :=
  sampling_energy_alpha015_certified μ hG hf0 hf hfh
    (fun x hx => goodSet_error_abs (hWrel x hx) (hf1 x hx))
    hbad hmass hE hv

/-- The same theorem with the weight-level bound produced by the assembly chain's
`Fl` facts, so the only remaining premise about the evaluator is the per-step
`Fl u24` chain at each good-set point. -/
theorem sampling_energy_alpha015_certified_from_fl
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ)
    {F Fh G2 G2h g1 g1h : Ω → ℝ}
    (hF : ∀ x ∈ G, Fl ((2 : ℝ)⁻¹ ^ 24) (F x) (Fh x))
    (hG2 : ∀ x ∈ G, Fl ((2 : ℝ)⁻¹ ^ 24) (G2 x) (G2h x))
    (hg1 : ∀ x ∈ G, Fl ((2 : ℝ)⁻¹ ^ 24) (g1 x) (g1h x))
    (hg1nz : ∀ x ∈ G, g1 x ≠ 0)
    (hW : ∀ x ∈ G, Fl ((2 : ℝ)⁻¹ ^ 24) (Fh x * G2h x / g1h x) (fh x))
    (hfeq : ∀ x ∈ G, f x = F x * G2 x / g1 x)
    (hf1 : ∀ x ∈ G, |f x| ≤ 1)
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * f x)
    (hmass : ∫ x in Gᶜ, (1 + (2 : ℝ)⁻¹ ^ 24) * f x ∂μ ≤ (capMassBound : ℝ))
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 := by
  refine sampling_energy_alpha015_certified_from_weights μ hG hf0 hf hfh ?_ hf1 hbad hmass hE hv
  intro x hx
  have h := lobe_weight_rel_error_24 (hF x hx) (hG2 x hx) (hg1 x hx) (hg1nz x hx) (hW x hx)
  rw [hfeq x hx]
  exact h

end MtlxSpec.LobeError
