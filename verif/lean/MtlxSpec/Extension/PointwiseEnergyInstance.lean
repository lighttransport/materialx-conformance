import Mathlib
import MtlxSpec.Extension.CertifiedCapMassWide
import MtlxSpec.Extension.CertifiedAbsSplit

/-!
EXT-SUPPORT: EXT-001 — pointwise instantiation of `sampling_energy_wide`.

Defines the ideal/rounded `G2` and `g1` as functions of per-sample `Bits`
(`a2 v l : Ω → Bits`) and discharges the `hG2`/`hg1` hypotheses of
`sampling_energy_wide` on the good set from `maskFlFacts`.  The only per-point
inputs left are the Bits range conditions, the Fresnel `Fl` fact, `g1 ≠ 0`
and the final weight rounding (`Fl u24`, widened to `weightErr`).

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 1000000

namespace MtlxSpec.LobeError

open MeasureTheory Binary32

/-- `Fl` is monotone in its constant. -/
theorem Fl.mono {u u' r rh : ℝ} (h : Fl u r rh) (hu : u ≤ u') : Fl u' r rh := by
  obtain ⟨δ, hδ, e⟩ := h
  exact ⟨δ, le_trans hδ hu, e⟩

/-- Range conditions on the Bits inputs at one sample. -/
structure BitsRanged (a2 v l : Bits) : Prop where
  ha2 : exponent a2 < 255
  hv : exponent v < 255
  hl : exponent l < 255
  ha2lo : pow2 (-6) ≤ value a2
  ha2hi : value a2 ≤ 1
  hvlo : pow2 (-40) ≤ value v
  hvhi : value v ≤ 1
  hllo : pow2 (-40) ≤ value l
  hlhi : value l ≤ 1

theorem BitsRanged.facts {a2 v l : Bits} (h : BitsRanged a2 v l) :
    Fl u24 (g2Ideal a2 v l) (g2Rounded a2 v l) ∧
    Fl u24 (g1Ideal a2 v) (g1Rounded a2 v) :=
  maskFlFacts a2 v l h.ha2 h.hv h.hl h.ha2lo h.ha2hi h.hvlo h.hvhi h.hllo h.hlhi

/-- `g1` is nonzero at every ranged sample: its rounded value is `≥ 2⁻⁴⁵`
(`ggxG1FlChainDerived`) and `Fl` ties it to the ideal value, so the ideal one
cannot vanish. -/
theorem BitsRanged.g1_ne_zero {a2 v l : Bits} (h : BitsRanged a2 v l) :
    g1Ideal a2 v ≠ 0 := by
  have hv0 : (0 : Rat) ≤ value v := le_trans (by norm_num [pow2]) h.hvlo
  have hmv := maskSqrtFeeds a2 v h.ha2 h.hv h.ha2lo h.ha2hi hv0 h.hvhi
  have hg1 := ggxG1FlChainDerived v (maskLv a2 v) h.hv hmv.1 h.hvlo h.hvhi
    (le_trans (by norm_num [pow2]) hmv.2.1) hmv.2.1 hmv.2.2
  obtain ⟨_, _, _, _, _, hFl, hlo, _⟩ := hg1
  intro h0
  obtain ⟨δ, _, hδ⟩ := hFl
  have h0' : (((value (mul twoBits v).bits : Rat) : ℝ) /
      ((value (add v (maskLv a2 v)).bits : Rat) : ℝ)) = 0 := h0
  rw [h0', zero_mul] at hδ
  have : ((pow2 (-45) : Rat) : ℝ) ≤ 0 := by
    have := (Rat.cast_le (K := ℝ)).2 hlo
    simpa [hδ] using this
  have hp : (0 : ℝ) < ((pow2 (-45) : Rat) : ℝ) := by norm_num [pow2]
  linarith

/-- The energy theorem with `G2`/`g1` defined from per-sample Bits. -/
theorem sampling_energy_wide_bits
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (a2 vb lb : Ω → Bits) {F Fh : Ω → ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hrange : ∀ x ∈ G, BitsRanged (a2 x) (vb x) (lb x))
    (hF : ∀ x ∈ G, Fl u24 (F x) (Fh x))
    (hW : ∀ x ∈ G, Fl u24 (Fh x * g2Rounded (a2 x) (vb x) (lb x)
      / g1Rounded (a2 x) (vb x)) (fh x))
    (hfeq : ∀ x ∈ G, f x = F x * g2Ideal (a2 x) (vb x) (lb x) / g1Ideal (a2 x) (vb x))
    (hf1 : ∀ x ∈ G, |f x| ≤ 1)
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * f x)
    (hmass : ∫ x in Gᶜ, (1 + (2 : ℝ)⁻¹ ^ 24) * f x ∂μ ≤ (capMassBound : ℝ))
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 :=
  sampling_energy_wide μ hG hf0 hf hfh
    (G2 := fun x => g2Ideal (a2 x) (vb x) (lb x))
    (G2h := fun x => g2Rounded (a2 x) (vb x) (lb x))
    (g1 := fun x => g1Ideal (a2 x) (vb x))
    (g1h := fun x => g1Rounded (a2 x) (vb x))
    hF (fun x hx => (hrange x hx).facts.1) (fun x hx => (hrange x hx).facts.2)
    (fun x hx => (hrange x hx).g1_ne_zero) (fun x hx => (hW x hx).mono (by unfold weightErr; norm_num [u24]))
    hfeq hf1 hbad hmass hE hv

/-- `hbad` and the weighted bad-set mass are *removed*: off `G` only the weight
ranges (`0 ≤ f ≤ 1`, `0 ≤ fh ≤ 1+u`) and the unweighted sliver mass are used.
(The relative `hbad` cannot be derived from ranges alone; the absolute split
`sampling_energy_alpha015_abs` is the route that needs no relative hypothesis.) -/
theorem sampling_energy_wide_abs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f μ) (hfh : Integrable fh μ)
    {F Fh G2 G2h g1 g1h : Ω → ℝ}
    (hF : ∀ x ∈ G, Fl u24 (F x) (Fh x))
    (hG2 : ∀ x ∈ G, Fl u24 (G2 x) (G2h x))
    (hg1 : ∀ x ∈ G, Fl u24 (g1 x) (g1h x))
    (hg1nz : ∀ x ∈ G, g1 x ≠ 0)
    (hW : ∀ x ∈ G, Fl weightErr (Fh x * G2h x / g1h x) (fh x))
    (hfeq : ∀ x ∈ G, f x = F x * G2 x / g1 x)
    (hm : (μ Gᶜ).toReal ≤ (capMassUnweighted : ℝ))
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 := by
  refine sampling_energy_alpha015_abs μ hG hf0 hf1 hfh0 hfh1 hf hfh ?_ hm hE hv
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
    _ ≤ (1101 / 1000000) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← hfeq x hx, abs_of_nonneg (hf0 x)]; exact hf1 x
    _ = 1101 / 1000000 := by norm_num

/-- Bits-level form of `sampling_energy_wide_abs`: no `hbad`, no weighted mass. -/
theorem sampling_energy_wide_bits_abs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (a2 vb lb : Ω → Bits) {F Fh : Ω → ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hrange : ∀ x ∈ G, BitsRanged (a2 x) (vb x) (lb x))
    (hF : ∀ x ∈ G, Fl u24 (F x) (Fh x))
    (hW : ∀ x ∈ G, Fl u24 (Fh x * g2Rounded (a2 x) (vb x) (lb x)
      / g1Rounded (a2 x) (vb x)) (fh x))
    (hfeq : ∀ x ∈ G, f x = F x * g2Ideal (a2 x) (vb x) (lb x) / g1Ideal (a2 x) (vb x))
    (hm : (μ Gᶜ).toReal ≤ (capMassUnweighted : ℝ))
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 :=
  sampling_energy_wide_abs μ hG hf0 hf1 hfh0 hfh1 hf hfh
    (G2 := fun x => g2Ideal (a2 x) (vb x) (lb x))
    (G2h := fun x => g2Rounded (a2 x) (vb x) (lb x))
    (g1 := fun x => g1Ideal (a2 x) (vb x))
    (g1h := fun x => g1Rounded (a2 x) (vb x))
    hF (fun x hx => (hrange x hx).facts.1) (fun x hx => (hrange x hx).facts.2)
    (fun x hx => (hrange x hx).g1_ne_zero) (fun x hx => (hW x hx).mono (by unfold weightErr; norm_num [u24]))
    hfeq hm hE hv

end MtlxSpec.LobeError
