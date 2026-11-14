import MtlxSpec.OpenPBR

/-!
# OpenPBR Surface lobe-response composition

SPEC: MaterialX.PBRSpec.md L1972-2150, L1111-1165
Composes abstract lobe responses with the OpenPBR mix/layer structure
(`open_pbr_surface.mtlx`: subsurface/diffuse mix, translucent mix, dielectric
specular layer, metal mix, sheen layer, coat layer). The lobe responses are
parameters constrained by `BsdfFractionBudget`; the theorems establish what
the *composition* guarantees. Hemispherical energy bounds of individual lobes
are not proved here (they are checked numerically by the white-furnace tests).
-/
namespace MtlxSpec

/-- The seven lobe responses the OpenPBR graph composes. -/
structure OpenPbrLobes (S : Type) where
  diffuse : Bsdf S
  subsurface : Bsdf S
  translucent : Bsdf S
  specularDielectric : Bsdf S
  metalSpecular : Bsdf S
  sheen : Bsdf S
  coat : Bsdf S

/-- Per-sample scalar weights of the OpenPBR composition. -/
structure OpenPbrCompositionWeights (S : Type) where
  subsurface : S → ℝ
  transmission : S → ℝ
  baseMetalness : S → ℝ
  sheen : S → ℝ
  coat : S → ℝ

/-- A lobe weighted by `w` over a transparent background (a lobe that
contributes only when its weight is non-zero). -/
def weightedLobe {S : Type} (lobe : Bsdf S) (w : S → ℝ) : Bsdf S :=
  mixBsdf (transparentBsdf S) lobe w

/-- Dielectric base: diffuse/subsurface mix, then the translucent mix. -/
def openPbrDielectricBase {S : Type} (L : OpenPbrLobes S) (W : OpenPbrCompositionWeights S) :
    Bsdf S :=
  mixBsdf (mixBsdf L.diffuse L.subsurface W.subsurface) L.translucent W.transmission

/-- Dielectric: specular layer over the dielectric base. -/
def openPbrDielectric {S : Type} (L : OpenPbrLobes S) (W : OpenPbrCompositionWeights S) :
    Bsdf S :=
  layerBsdf L.specularDielectric (openPbrDielectricBase L W)

/-- Opaque base: metal/dielectric mix by `base_metalness`. -/
def openPbrOpaqueBase {S : Type} (L : OpenPbrLobes S) (W : OpenPbrCompositionWeights S) :
    Bsdf S :=
  mixBsdf (openPbrDielectric L W) L.metalSpecular W.baseMetalness

/-- Full surface: coat layer over sheen layer over the opaque base. -/
def openPbrSurface {S : Type} (L : OpenPbrLobes S) (W : OpenPbrCompositionWeights S) :
    Bsdf S :=
  layerBsdf (weightedLobe L.coat W.coat)
    (layerBsdf (weightedLobe L.sheen W.sheen) (openPbrOpaqueBase L W))

/-- Every lobe satisfies the pointwise response/transmittance budget. -/
def OpenPbrLobesBudgeted {S : Type} (L : OpenPbrLobes S) : Prop :=
  BsdfFractionBudget L.diffuse ∧ BsdfFractionBudget L.subsurface ∧
  BsdfFractionBudget L.translucent ∧ BsdfFractionBudget L.specularDielectric ∧
  BsdfFractionBudget L.metalSpecular ∧ BsdfFractionBudget L.sheen ∧
  BsdfFractionBudget L.coat

/-- Every composition weight lies in the unit interval. -/
def OpenPbrWeightsUnit {S : Type} (W : OpenPbrCompositionWeights S) : Prop :=
  (∀ q, 0 ≤ W.subsurface q ∧ W.subsurface q ≤ 1) ∧
  (∀ q, 0 ≤ W.transmission q ∧ W.transmission q ≤ 1) ∧
  (∀ q, 0 ≤ W.baseMetalness q ∧ W.baseMetalness q ≤ 1) ∧
  (∀ q, 0 ≤ W.sheen q ∧ W.sheen q ≤ 1) ∧
  (∀ q, 0 ≤ W.coat q ∧ W.coat q ≤ 1)

theorem transparentBsdf_fractionBudget (S : Type) :
    BsdfFractionBudget (transparentBsdf S) := by
  intro q i
  simp [transparentBsdf]

theorem weightedLobe_fractionBudget {S : Type} (lobe : Bsdf S) (w : S → ℝ)
    (h : BsdfFractionBudget lobe) (hlo : ∀ q, 0 ≤ w q) (hhi : ∀ q, w q ≤ 1) :
    BsdfFractionBudget (weightedLobe lobe w) :=
  mixBsdf_fractionBudget _ _ w (transparentBsdf_fractionBudget S) h hlo hhi

/-- The composed OpenPBR surface keeps the pointwise response+transmittance
budget whenever every lobe does and all weights are in [0, 1]. -/
theorem openPbrSurface_fractionBudget {S : Type} (L : OpenPbrLobes S)
    (W : OpenPbrCompositionWeights S) (hL : OpenPbrLobesBudgeted L) (hW : OpenPbrWeightsUnit W) :
    BsdfFractionBudget (openPbrSurface L W) := by
  obtain ⟨hd, hs, ht, hsp, hm, hsh, hc⟩ := hL
  obtain ⟨wsub, wtr, wmet, wsheen, wcoat⟩ := hW
  have hdielBase : BsdfFractionBudget (openPbrDielectricBase L W) :=
    mixBsdf_fractionBudget _ _ _
      (mixBsdf_fractionBudget _ _ _ hd hs (fun q => (wsub q).1) (fun q => (wsub q).2))
      ht (fun q => (wtr q).1) (fun q => (wtr q).2)
  have hdiel : BsdfFractionBudget (openPbrDielectric L W) :=
    layerBsdf_fractionBudget _ _ hsp hdielBase
  have hopaque : BsdfFractionBudget (openPbrOpaqueBase L W) :=
    mixBsdf_fractionBudget _ _ _ hdiel hm (fun q => (wmet q).1) (fun q => (wmet q).2)
  exact layerBsdf_fractionBudget _ _
    (weightedLobe_fractionBudget _ _ hc (fun q => (wcoat q).1) (fun q => (wcoat q).2))
    (layerBsdf_fractionBudget _ _
      (weightedLobe_fractionBudget _ _ hsh (fun q => (wsheen q).1) (fun q => (wsheen q).2))
      hopaque)

theorem openPbrSurface_response_nonneg {S : Type} (L : OpenPbrLobes S)
    (W : OpenPbrCompositionWeights S) (hL : OpenPbrLobesBudgeted L) (hW : OpenPbrWeightsUnit W) :
    ∀ q i, 0 ≤ (openPbrSurface L W).response q i := fun q i =>
  (openPbrSurface_fractionBudget L W hL hW q i).1

theorem weightedLobe_zero {S : Type} (lobe : Bsdf S) :
    weightedLobe lobe (fun _ => 0) = transparentBsdf S :=
  mixBsdf_zero _ _

theorem weightedLobe_one {S : Type} (lobe : Bsdf S) :
    weightedLobe lobe (fun _ => 1) = lobe :=
  mixBsdf_one _ _

/-- With no coat and no sheen the surface is exactly the opaque base. -/
theorem openPbrSurface_no_coat_no_sheen {S : Type} (L : OpenPbrLobes S)
    (W : OpenPbrCompositionWeights S) (hc : W.coat = fun _ => 0) (hs : W.sheen = fun _ => 0) :
    openPbrSurface L W = openPbrOpaqueBase L W := by
  unfold openPbrSurface
  rw [hc, hs, weightedLobe_zero, weightedLobe_zero, layerBsdf_transparent_left,
    layerBsdf_transparent_left]

/-- Full metalness selects the metal lobe as the opaque base. -/
theorem openPbrOpaqueBase_metal {S : Type} (L : OpenPbrLobes S)
    (W : OpenPbrCompositionWeights S) (h : W.baseMetalness = fun _ => 1) :
    openPbrOpaqueBase L W = L.metalSpecular := by
  unfold openPbrOpaqueBase
  rw [h]
  exact mixBsdf_one _ _

/-- Zero metalness selects the dielectric stack. -/
theorem openPbrOpaqueBase_dielectric {S : Type} (L : OpenPbrLobes S)
    (W : OpenPbrCompositionWeights S) (h : W.baseMetalness = fun _ => 0) :
    openPbrOpaqueBase L W = openPbrDielectric L W := by
  unfold openPbrOpaqueBase
  rw [h]
  exact mixBsdf_zero _ _

/-- With zero subsurface and transmission the dielectric base is pure diffuse. -/
theorem openPbrDielectricBase_diffuse {S : Type} (L : OpenPbrLobes S)
    (W : OpenPbrCompositionWeights S) (hs : W.subsurface = fun _ => 0)
    (ht : W.transmission = fun _ => 0) :
    openPbrDielectricBase L W = L.diffuse := by
  unfold openPbrDielectricBase
  rw [hs, ht, mixBsdf_zero, mixBsdf_zero]

/-- Surface transmittance is the product of the coat, sheen and opaque-base
transmittances (layer transmittance multiplies). -/
theorem openPbrSurface_transmittance {S : Type} (L : OpenPbrLobes S)
    (W : OpenPbrCompositionWeights S) (q : S) (i : Fin 3) :
    (openPbrSurface L W).transmittance q i =
      (weightedLobe L.coat W.coat).transmittance q i *
        ((weightedLobe L.sheen W.sheen).transmittance q i *
          (openPbrOpaqueBase L W).transmittance q i) := by
  simp [openPbrSurface, layerBsdf, spectrumMul]

end MtlxSpec
