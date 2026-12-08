import MtlxSpec.OpenPBRIntegrated

/-!
# OpenPBR fuzz layer: discharging the sheen contract
SPEC: MaterialX.PBRSpec.md L787-791, L1972-2150
The OpenPBR graph layers `fuzz_bsdf` (a `sheen_bsdf`) over the base. The reference
`mx_sheen_bsdf` returns `weight · color · f` and throughput `1 - weight · E`, where `E` is its
directional-albedo table. `openPbrSurface` already applies `weight` through a mix with the
transparent BSDF, so the lobe here is the unweighted closure: response `color · f`,
transmittance `1 - E`.

`albedoScaledSheen_budget` discharges the `IntegratedBsdfBudget` hypothesis on the sheen
lobe of `openPbrSurface_integratedBudget` whenever the table covers the lobe (`∫ f ≤ E`)
and `E ≤ 1`. `albedoScaledSheen_not_budget` is the converse obstruction: an unnormalized
lobe with `∫ f > 1` (LEAN-701 measures 1.495 for Conty–Kulla) cannot satisfy the
contract for a white fuzz colour, whatever table is used.
-/
namespace MtlxSpec
open MeasureTheory

/-- SPEC: MaterialX.PBRSpec.md L787-791.
The unweighted reference sheen closure: response `color · f`, throughput `1 - E`. -/
noncomputable def albedoScaledSheenBsdf {S : Type} (f : S → ℝ) (color : Fin 3 → ℝ) (E : ℝ) :
    Bsdf S where
  response := fun q i => color i * f q
  transmittance := fun _ _ => 1 - E

theorem albedoScaledSheen_budget {S : Type} [MeasurableSpace S] (μ : Measure S)
    (f : S → ℝ) (color : Fin 3 → ℝ) (E : ℝ)
    (hf : Integrable f μ) (hf0 : ∀ q, 0 ≤ f q)
    (hc : ∀ i, 0 ≤ color i ∧ color i ≤ 1)
    (hcover : directionalEnergy μ f ≤ E) (hE1 : E ≤ 1) :
    IntegratedBsdfBudget μ (albedoScaledSheenBsdf f color E) := by
  refine ⟨fun i => hf.const_mul _, fun q i => mul_nonneg (hc i).1 (hf0 q), ?_⟩
  refine ⟨fun _ => 1 - E, fun _ _ => rfl, ?_⟩
  intro i
  have hI : 0 ≤ directionalEnergy μ f := integral_nonneg hf0
  refine ⟨sub_nonneg.mpr hE1, ?_⟩
  have hlin : directionalEnergy μ (fun q => (albedoScaledSheenBsdf f color E).response q i) =
      color i * directionalEnergy μ f := by
    simp [albedoScaledSheenBsdf, directionalEnergy, integral_const_mul]
  rw [hlin]
  have : color i * directionalEnergy μ f ≤ directionalEnergy μ f :=
    mul_le_of_le_one_left hI (hc i).2
  linarith

/-- SPEC-ISSUE: LEAN-701 — an unnormalized sheen lobe breaks the OpenPBR fuzz contract.
With a white fuzz channel and `∫ f > 1`, no albedo table `E` makes the closure budgeted. -/
theorem albedoScaledSheen_not_budget {S : Type} [MeasurableSpace S] (μ : Measure S)
    (f : S → ℝ) (color : Fin 3 → ℝ) (E : ℝ) (i : Fin 3) (hwhite : color i = 1)
    (hover : 1 < directionalEnergy μ f) :
    ¬ IntegratedBsdfBudget μ (albedoScaledSheenBsdf f color E) := by
  intro h
  have := h.energy_le_one i
  simp [albedoScaledSheenBsdf, hwhite] at this
  linarith

/-- The table must cover the lobe: if `E < ∫ f` on a white channel, the response plus the
reference throughput `1 - E` exceeds one, so the contract fails even when `E ≤ 1`. -/
theorem albedoScaledSheen_not_budget_of_undercover {S : Type} [MeasurableSpace S] [Nonempty S]
    (μ : Measure S) (f : S → ℝ) (color : Fin 3 → ℝ) (E : ℝ) (i : Fin 3)
    (hwhite : color i = 1) (hunder : E < directionalEnergy μ f) :
    ¬ IntegratedBsdfBudget μ (albedoScaledSheenBsdf f color E) := by
  rintro ⟨_, _, t, ht, hb⟩
  have h1 := (hb i).2
  have h2 : 1 - E = t i := ht (Classical.arbitrary S) i
  simp [albedoScaledSheenBsdf, hwhite] at h1
  linarith

/-- SPEC: MaterialX.PBRSpec.md L1972-2150.
The OpenPBR integrated budget with the fuzz contract discharged by the reference sheen
closure: only the table-coverage premise `∫ f ≤ E ≤ 1` remains. -/
theorem openPbrSurface_integratedBudget_fuzz {S : Type} [MeasurableSpace S] (μ : Measure S)
    (L : OpenPbrLobes S) (f : S → ℝ) (fuzzColor : Fin 3 → ℝ) (E : ℝ)
    (sub tr metal fuzz coat : ℝ)
    (hsub : 0 ≤ sub ∧ sub ≤ 1) (htr : 0 ≤ tr ∧ tr ≤ 1)
    (hmetal : 0 ≤ metal ∧ metal ≤ 1) (hfuzz : 0 ≤ fuzz ∧ fuzz ≤ 1)
    (hcoat : 0 ≤ coat ∧ coat ≤ 1)
    (hd : IntegratedBsdfBudget μ L.diffuse) (hss : IntegratedBsdfBudget μ L.subsurface)
    (ht : IntegratedBsdfBudget μ L.translucent) (hsp : IntegratedBsdfBudget μ L.specularDielectric)
    (hm : IntegratedBsdfBudget μ L.metalSpecular) (hc : IntegratedBsdfBudget μ L.coat)
    (hf : Integrable f μ) (hf0 : ∀ q, 0 ≤ f q)
    (hcol : ∀ i, 0 ≤ fuzzColor i ∧ fuzzColor i ≤ 1)
    (hcover : directionalEnergy μ f ≤ E) (hE1 : E ≤ 1) :
    IntegratedBsdfBudget μ (openPbrSurface { L with sheen := albedoScaledSheenBsdf f fuzzColor E }
      ⟨fun _ => sub, fun _ => tr, fun _ => metal, fun _ => fuzz, fun _ => coat⟩) :=
  openPbrSurface_integratedBudget μ _ sub tr metal fuzz coat hsub htr hmetal hfuzz hcoat
    hd hss ht hsp hm (albedoScaledSheen_budget μ f fuzzColor E hf hf0 hcol hcover hE1) hc

end MtlxSpec
