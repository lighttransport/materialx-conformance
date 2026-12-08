import MtlxSpec.OpenPBRFuzz
import MtlxSpec.ThinFilmAiry
import MtlxSpec.ThinFilmSubstrate

/-!
# OpenPBR: discharging the subsurface and thin-film lobe contracts
SPEC: MaterialX.PBRSpec.md L381, L383, L396, L741-760, L1972-2150

`openPbrSurface_integratedBudget` takes an `IntegratedBsdfBudget` for every lobe. This module
proves that budget for two more of them:

* `subsurface_bsdf` is an opaque BSDF (L381): it transmits nothing through the lobe itself,
  and its weight acts as coverage, which `openPbrSurface` already applies through a mix. The
  closure is `albedo · f` with a normalized scattering profile `∫ f ≤ 1`.
* A dielectric specular lobe with a thin film of positive thickness: the Fresnel term is
  replaced by the Airy reflectance `F_airy` (L396), which also sets the color-valued
  transmittance (L383). The closure is `F_airy,i · g` with throughput `1 - F_airy,i · E_g`,
  where `g` is the Fresnel-free microfacet lobe and `∫ g ≤ E_g ≤ 1`.

`openPbrSurface_integratedBudget_discharged` combines both with the fuzz closure of
`OpenPBRFuzz`. Only diffuse, translucent, metal and coat stay contracts, and those already
have pointwise budgets in `OpenPBRResponse`.
-/
namespace MtlxSpec
open MeasureTheory

/-- SPEC: MaterialX.PBRSpec.md L381, L741-760.
CLAIM: "transmitting none through the lobe itself" (L381)
Unweighted `subsurface_bsdf` closure: response `albedo · f`, no transmission through the lobe. -/
noncomputable def subsurfaceBsdf {S : Type} (f : S → ℝ) (albedo : Fin 3 → ℝ) : Bsdf S where
  response := fun q i => albedo i * f q
  transmittance := fun _ _ => 0

theorem subsurfaceBsdf_budget {S : Type} [MeasurableSpace S] (μ : Measure S)
    (f : S → ℝ) (albedo : Fin 3 → ℝ)
    (hf : Integrable f μ) (hf0 : ∀ q, 0 ≤ f q) (hE : directionalEnergy μ f ≤ 1)
    (ha : ∀ i, 0 ≤ albedo i ∧ albedo i ≤ 1) :
    IntegratedBsdfBudget μ (subsurfaceBsdf f albedo) := by
  refine ⟨fun i => hf.const_mul _, fun q i => mul_nonneg (ha i).1 (hf0 q), ?_⟩
  refine ⟨fun _ => 0, fun _ _ => rfl, fun i => ⟨le_rfl, ?_⟩⟩
  have hI : 0 ≤ directionalEnergy μ f := integral_nonneg hf0
  have hlin : directionalEnergy μ (fun q => (subsurfaceBsdf f albedo).response q i) =
      albedo i * directionalEnergy μ f := by
    simp [subsurfaceBsdf, directionalEnergy, integral_const_mul]
  rw [hlin]
  nlinarith [(ha i).1, (ha i).2]

/-- SPEC: MaterialX.PBRSpec.md L383, L396.
CLAIM: "the standard Fresnel reflectance $F$ defined by each node is replaced by the Airy reflectance $F_{\text{airy}}$" (L396)
Dielectric specular lobe under a thin film: response `F_airy,i · g`, color-valued throughput
`1 - F_airy,i · E_g`. -/
noncomputable def thinFilmSpecularBsdf {S : Type} (g : S → ℝ) (Fairy : Fin 3 → ℝ) (Eg : ℝ) :
    Bsdf S where
  response := fun q i => Fairy i * g q
  transmittance := fun _ i => 1 - Fairy i * Eg

theorem thinFilmSpecularBsdf_budget {S : Type} [MeasurableSpace S] (μ : Measure S)
    (g : S → ℝ) (Fairy : Fin 3 → ℝ) (Eg : ℝ)
    (hg : Integrable g μ) (hg0 : ∀ q, 0 ≤ g q)
    (hcover : directionalEnergy μ g ≤ Eg) (hE1 : Eg ≤ 1)
    (hF : ∀ i, 0 ≤ Fairy i ∧ Fairy i ≤ 1) :
    IntegratedBsdfBudget μ (thinFilmSpecularBsdf g Fairy Eg) := by
  refine ⟨fun i => hg.const_mul _, fun q i => mul_nonneg (hF i).1 (hg0 q), ?_⟩
  refine ⟨fun i => 1 - Fairy i * Eg, fun _ _ => rfl, fun i => ⟨?_, ?_⟩⟩
  · have hI : 0 ≤ directionalEnergy μ g := integral_nonneg hg0
    nlinarith [(hF i).1, (hF i).2]
  · have hlin : directionalEnergy μ (fun q => (thinFilmSpecularBsdf g Fairy Eg).response q i) =
        Fairy i * directionalEnergy μ g := by
      simp [thinFilmSpecularBsdf, directionalEnergy, integral_const_mul]
    rw [hlin]
    nlinarith [(hF i).1]

/-- The unpolarized Airy reflectance of the L396 formula lies in `[0, 1]` whenever each
polarization's Airy sum is evaluated on physical amplitudes (`|r₁₂|, |r₂₃| ≤ 1`, not both
one, `|cos φ| ≤ 1`). This is the `hF` premise of `thinFilmSpecularBsdf_budget`. -/
theorem unpolarizedAiry_range (as bs cs ap bp cp : ℝ)
    (has : as^2 ≤ 1) (hbs : bs^2 ≤ 1) (habs : (as*bs)^2 < 1) (hcs : cs^2 ≤ 1)
    (hap : ap^2 ≤ 1) (hbp : bp^2 ≤ 1) (habp : (ap*bp)^2 < 1) (hcp : cp^2 ≤ 1) :
    0 ≤ unpolarizedFilmPower (airyReflectance as bs cs) (airyReflectance ap bp cp) ∧
      unpolarizedFilmPower (airyReflectance as bs cs) (airyReflectance ap bp cp) ≤ 1 :=
  unpolarizedFilmPower_range _ _ (airyReflectance_range has hbs habs hcs)
    (airyReflectance_range hap hbp habp hcp)

/-- SPEC: MaterialX.PBRSpec.md L1972-2150.
The OpenPBR integrated budget with the subsurface, thin-film specular and fuzz contracts
discharged by their closures. The remaining premises are the coverage and normalization
facts of each closure (`∫ f ≤ 1`, `∫ g ≤ E_g ≤ 1`, `∫ h ≤ E ≤ 1`) and the ranges of their
colors. -/
theorem openPbrSurface_integratedBudget_discharged {S : Type} [MeasurableSpace S]
    (μ : Measure S) (L : OpenPbrLobes S)
    (fss : S → ℝ) (ssAlbedo : Fin 3 → ℝ)
    (g : S → ℝ) (Fairy : Fin 3 → ℝ) (Eg : ℝ)
    (h : S → ℝ) (fuzzColor : Fin 3 → ℝ) (E : ℝ)
    (sub tr metal fuzz coat : ℝ)
    (hsub : 0 ≤ sub ∧ sub ≤ 1) (htr : 0 ≤ tr ∧ tr ≤ 1)
    (hmetal : 0 ≤ metal ∧ metal ≤ 1) (hfuzz : 0 ≤ fuzz ∧ fuzz ≤ 1)
    (hcoat : 0 ≤ coat ∧ coat ≤ 1)
    (hd : IntegratedBsdfBudget μ L.diffuse) (ht : IntegratedBsdfBudget μ L.translucent)
    (hm : IntegratedBsdfBudget μ L.metalSpecular) (hc : IntegratedBsdfBudget μ L.coat)
    (hfss : Integrable fss μ) (hfss0 : ∀ q, 0 ≤ fss q) (hfssE : directionalEnergy μ fss ≤ 1)
    (hss : ∀ i, 0 ≤ ssAlbedo i ∧ ssAlbedo i ≤ 1)
    (hg : Integrable g μ) (hg0 : ∀ q, 0 ≤ g q) (hgcover : directionalEnergy μ g ≤ Eg)
    (hEg : Eg ≤ 1) (hF : ∀ i, 0 ≤ Fairy i ∧ Fairy i ≤ 1)
    (hh : Integrable h μ) (hh0 : ∀ q, 0 ≤ h q)
    (hcol : ∀ i, 0 ≤ fuzzColor i ∧ fuzzColor i ≤ 1)
    (hcover : directionalEnergy μ h ≤ E) (hE1 : E ≤ 1) :
    IntegratedBsdfBudget μ (openPbrSurface
      { L with subsurface := subsurfaceBsdf fss ssAlbedo,
               specularDielectric := thinFilmSpecularBsdf g Fairy Eg,
               sheen := albedoScaledSheenBsdf h fuzzColor E }
      ⟨fun _ => sub, fun _ => tr, fun _ => metal, fun _ => fuzz, fun _ => coat⟩) :=
  openPbrSurface_integratedBudget μ _ sub tr metal fuzz coat hsub htr hmetal hfuzz hcoat
    hd (subsurfaceBsdf_budget μ fss ssAlbedo hfss hfss0 hfssE hss) ht
    (thinFilmSpecularBsdf_budget μ g Fairy Eg hg hg0 hgcover hEg hF) hm
    (albedoScaledSheen_budget μ h fuzzColor E hh hh0 hcol hcover hE1) hc

end MtlxSpec
