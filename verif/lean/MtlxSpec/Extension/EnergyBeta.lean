import Mathlib
import MtlxSpec.Extension.CertifiedAbsSplit
import MtlxSpec.Extension.FloatEnergy

/-!
EXT-SUPPORT: EXT-001 — the absolute-split energy theorem with a *parametric* sliver-mass bound.

`sampling_energy_alpha015_abs` fixes the unweighted bad mass at `capMassUnweighted = 1/5000`, a
conservative share of the `3/2000` reserve.  The inequality actually needed is
`u(1−3/2000) + (1+u)(1101/10⁶ + (1+u)β) ≤ 3/2000`, which holds for every `β ≤ 7/20000`
(`3.5·10⁻⁴`; the true limit is `3.98·10⁻⁴`).  `sampling_energy_wide_abs_beta` and
`sampling_energy_float_beta` carry that bound, used for the head-on (`μ = 1`) cells whose float-bad
strip is larger than `1/5000` but within `7/20000`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Real Binary32
open MtlxSpec.Certified

theorem sampling_budget_abs_beta {β : ℝ} (hβ : β ≤ 7 / 20000) :
    ((2 : ℝ)⁻¹ ^ 24) * (1 - 3 / 2000) +
        (1 + (2 : ℝ)⁻¹ ^ 24) * (1101 / 1000000 + (1 + (2 : ℝ)⁻¹ ^ 24) * β) ≤ 3 / 2000 := by
  have h1 : (0 : ℝ) ≤ 1 + (2 : ℝ)⁻¹ ^ 24 := by positivity
  have h2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 24 := by positivity
  have h3 : (2 : ℝ)⁻¹ ^ 24 ≤ 1 / 16777216 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left hβ (by positivity : (0:ℝ) ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * (1 + (2 : ℝ)⁻¹ ^ 24))]

theorem sampling_energy_abs_beta {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh : Ω → ℝ} {G : Set Ω} {v β : ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ (1101 / 1000000 : ℝ))
    (hβ0 : 0 ≤ β) (hβ : β ≤ 7 / 20000)
    (hm : (μ Gᶜ).toReal ≤ β)
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 := by
  have hbad : ∀ x ∉ G, |fh x - f x| ≤ (1 + (2 : ℝ)⁻¹ ^ 24) := by
    intro x hx
    exact abs_err_of_weight_range (hf0 x) (hf1 x) (hfh0 x) (hfh1 x) (by norm_num)
  have hmass : ∫ x in Gᶜ, (1 + (2 : ℝ)⁻¹ ^ 24) ∂μ ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * β :=
    bad_set_mass μ hG (by norm_num) hm
  have hMint : Integrable (fun _ : Ω => 1 + (2 : ℝ)⁻¹ ^ 24) μ := integrable_const _
  have hbeta0 : 0 ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * β := mul_nonneg (by norm_num) hβ0
  exact sampling_energy_of_split_abs μ hG (by norm_num) (by norm_num) hbeta0
    hf0 hf hfh hMint hgood hbad hmass hE (by norm_num)
    (by norm_num) hv (sampling_budget_abs_beta hβ)

theorem sampling_energy_wide_abs_beta
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f fh : Ω → ℝ} {G : Set Ω} {v β : ℝ}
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
    (hβ0 : 0 ≤ β) (hβ : β ≤ 7 / 20000)
    (hm : (μ Gᶜ).toReal ≤ β)
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 := by
  refine sampling_energy_abs_beta μ hG hf0 hf1 hfh0 hfh1 hf hfh ?_ hβ0 hβ hm hE hv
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

theorem sampling_energy_float_beta (D : FloatCellData) (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 7 / 20000)
    (hbound : (gridMeasure {p | ¬ floatGood D p}).toReal ≤ β)
    {f fh : GridΩ → ℝ} {v : ℝ}
    (a2 vb lb : GridΩ → Bits) {F Fh : GridΩ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f gridMeasure) (hfh : Integrable fh gridMeasure)
    (hrange : ∀ x ∈ {p | floatGood D p}, BitsRanged (a2 x) (vb x) (lb x))
    (hF : ∀ x ∈ {p | floatGood D p}, Fl u24 (F x) (Fh x))
    (hW : ∀ x ∈ {p | floatGood D p}, Fl u24 (Fh x * g2Rounded (a2 x) (vb x) (lb x)
      / g1Rounded (a2 x) (vb x)) (fh x))
    (hfeq : ∀ x ∈ {p | floatGood D p},
      f x = F x * g2Ideal (a2 x) (vb x) (lb x) / g1Ideal (a2 x) (vb x))
    (hE : ∫ x, f x ∂gridMeasure ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂gridMeasure) v) :
    v ≤ 1 := by
  have hm : (gridMeasure ({p | floatGood D p})ᶜ).toReal ≤ β := by
    have : ({p | floatGood D p})ᶜ = {p | ¬ floatGood D p} := by ext p; simp
    rw [this]; exact hbound
  exact sampling_energy_wide_abs_beta gridMeasure (G := {p | floatGood D p})
    (MeasurableSet.of_discrete) hf0 hf1 hfh0 hfh1 hf hfh
    (G2 := fun x => g2Ideal (a2 x) (vb x) (lb x))
    (G2h := fun x => g2Rounded (a2 x) (vb x) (lb x))
    (g1 := fun x => g1Ideal (a2 x) (vb x))
    (g1h := fun x => g1Rounded (a2 x) (vb x))
    hF (fun x hx => (hrange x hx).facts.1) (fun x hx => (hrange x hx).facts.2)
    (fun x hx => (hrange x hx).g1_ne_zero)
    (fun x hx => (hW x hx).mono (by unfold weightErr; norm_num [u24]))
    hfeq hβ0 hβ hm hE hv

end MtlxSpec.LobeError
