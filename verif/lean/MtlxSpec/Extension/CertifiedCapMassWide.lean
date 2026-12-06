import Mathlib
import MtlxSpec.LobeErrorCalculus
import MtlxSpec.Extension.CertifiedCapMassFromWeights
import MtlxSpec.Extension.CertifiedCapMassFromBits
import MtlxSpec.Extension.GoodSetFromFl

/-!
EXT-SUPPORT: EXT-001 — the certified energy theorem with the honest weight constant.

`sampling_energy_alpha015_certified_from_fl` assumes `Fl u24` for the weight
`(F·G2)/g1`.  That is unattainable: the weight rounds a product *and* a quotient,
so its relative error is at least `3u`.  This module restates the theorem with
the final-step constant as a parameter, composes it with the three factor facts
(`rel_mul` + `rel_div`), and proves the numeric bound that keeps the budget:

    weightErrGen weightErr ≤ 1/1000000 ≤ 1101/1000000.

`sampling_energy_wide` is then the energy theorem whose weight hypothesis is
`Fl weightErr`, discharged from `maskFlFacts` + `weightErrBound`.

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 1000000

namespace MtlxSpec.LobeError

open MeasureTheory Real

/-- Composed relative error of the weight when the final product+quotient step
has constant `uw`: product of the three factors (`(1+u)³`), then `uw`, then the
quotient's denominator and its own rounding. -/
noncomputable def weightErrGen (uw : ℝ) : ℝ := weightErr + uw + weightErr * uw

/-- At `uw = weightErr` the composed constant is under `10⁻⁶`, i.e. inside the
`1101/1000000` good-set budget with three orders of magnitude to spare. -/
theorem weightErrGen_le : weightErrGen weightErr ≤ 1 / 1000000 := by
  unfold weightErrGen weightErr
  norm_num [u24]

/-- Composing the three factor `Fl` facts with an arbitrary final-step constant:
`|W − F·G2/g1| ≤ (uw·(1+weightErr) + weightErr)·|F·G2/g1|`. -/
theorem lobe_weight_rel_error_gen {uw F Fh G2 G2h g1 g1h W : ℝ}
    (huw : 0 ≤ uw)
    (hF : Fl u24 F Fh) (hG2 : Fl u24 G2 G2h) (hg1 : Fl u24 g1 g1h)
    (hg1nz : g1 ≠ 0) (hW : Fl uw (Fh * G2h / g1h) W) :
    |W - F * G2 / g1| ≤ weightErrGen uw * |F * G2 / g1| := by
  have hu : (0:ℝ) ≤ u24 := by positivity
  have hu1 : u24 < 1 := by norm_num [u24]
  set a : ℝ := Fh * G2h / g1h
  set f : ℝ := F * G2 / g1
  have hFu : Rel F Fh u24 := hF.abs_sub
  have hG2u : Rel G2 G2h u24 := hG2.abs_sub
  have hprod : Rel (F * G2) (Fh * G2h) ((1 + u24) * (1 + u24) * (1 + u24) - 1) :=
    rel_mul hu hu hu hFu hG2u ⟨0, by simpa using hu, by ring⟩
  have ha0 : 0 ≤ (1 + u24) * (1 + u24) * (1 + u24) - 1 := by nlinarith [hu]
  have hid : Fl u24 a a := by
    refine ⟨0, ?_, ?_⟩
    · simpa using hu
    · ring
  have hcf : |a - f| ≤ weightErr * |f| := by
    have hdiv := rel_div hu ha0 hu hu1 hg1nz hprod hg1.abs_sub hid
    unfold Rel at hdiv
    have hc : ((1 + ((1 + u24) * (1 + u24) * (1 + u24) - 1)) * (1 + u24) + u24 - 1) / (1 - u24) + 0
        = weightErr := by
      unfold weightErr
      have h1u : ((1 + u24) * (1 + u24) * (1 + u24)) = (1 + u24) ^ 3 := by ring
      rw [h1u]
      ring_nf
    rw [hc] at hdiv
    exact hdiv
  have h1 : |W - a| ≤ uw * |a| := hW.abs_sub
  have h3 : |a| ≤ (1 + weightErr) * |f| := by
    have he : |a| = |f + (a - f)| := by ring_nf
    rw [he]
    have hle := abs_add_le f (a - f)
    nlinarith [hle, hcf, abs_nonneg f]
  have hmain : |W - f| ≤ uw * |a| + weightErr * |f| := by
    have he : |W - f| = |(W - a) + (a - f)| := by ring_nf
    rw [he]
    nlinarith [abs_add_le (W - a) (a - f), h1, hcf]
  have hb : uw * |a| ≤ uw * ((1 + weightErr) * |f|) :=
    mul_le_mul_of_nonneg_left h3 huw
  have hfin : uw * ((1 + weightErr) * |f|) + weightErr * |f|
      = weightErrGen uw * |f| := by
    unfold weightErrGen; ring
  linarith [hmain, hb, hfin]

/-- The energy theorem with the weight's `Fl` constant widened to `weightErr`:
the hypothesis `hW` is now attainable (`maskFlFacts` + `weightErrBound`). -/
theorem sampling_energy_wide
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ)
    {F Fh G2 G2h g1 g1h : Ω → ℝ}
    (hF : ∀ x ∈ G, Fl u24 (F x) (Fh x))
    (hG2 : ∀ x ∈ G, Fl u24 (G2 x) (G2h x))
    (hg1 : ∀ x ∈ G, Fl u24 (g1 x) (g1h x))
    (hg1nz : ∀ x ∈ G, g1 x ≠ 0)
    (hW : ∀ x ∈ G, Fl weightErr (Fh x * G2h x / g1h x) (fh x))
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
  have hrel := lobe_weight_rel_error_gen (uw := weightErr)
    (by unfold weightErr; norm_num [u24])
    (hF x hx) (hG2 x hx) (hg1 x hx) (hg1nz x hx) (hW x hx)
  rw [hfeq x hx]
  have hconst : weightErrGen weightErr ≤ 1101 / 1000000 :=
    le_trans weightErrGen_le (by norm_num)
  calc |fh x - F x * G2 x / g1 x| ≤ weightErrGen weightErr * |F x * G2 x / g1 x| := hrel
    _ ≤ (1101 / 1000000) * |F x * G2 x / g1 x| :=
        mul_le_mul_of_nonneg_right hconst (abs_nonneg _)

end MtlxSpec.LobeError
