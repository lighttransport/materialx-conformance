import MtlxSpec.OpenPBRResponse

namespace MtlxSpec
open Real
noncomputable section

/-- SPEC: MaterialX.PBRSpec.md L1916-1969.
OpenPBR 1.1.2 inputs. Directions are resolved in the local shading frame. -/
structure OpenPbrParams where
  baseWeight : ℝ
  baseColor : Fin 3 → ℝ
  baseDiffuseRoughness : ℝ
  baseMetalness : ℝ
  specularWeight : ℝ
  specularColor : Fin 3 → ℝ
  specularRoughness : ℝ
  specularIor : ℝ
  specularRoughnessAnisotropy : ℝ
  transmissionWeight : ℝ
  transmissionColor : Fin 3 → ℝ
  transmissionDepth : ℝ
  transmissionScatter : Fin 3 → ℝ
  transmissionScatterAnisotropy : ℝ
  transmissionDispersionScale : ℝ
  transmissionDispersionAbbeNumber : ℝ
  subsurfaceWeight : ℝ
  subsurfaceColor : Fin 3 → ℝ
  subsurfaceRadius : ℝ
  subsurfaceRadiusScale : Fin 3 → ℝ
  subsurfaceScatterAnisotropy : ℝ
  fuzzWeight : ℝ
  fuzzColor : Fin 3 → ℝ
  fuzzRoughness : ℝ
  coatWeight : ℝ
  coatColor : Fin 3 → ℝ
  coatRoughness : ℝ
  coatRoughnessAnisotropy : ℝ
  coatIor : ℝ
  coatDarkening : ℝ
  thinFilmWeight : ℝ
  thinFilmThickness : ℝ
  thinFilmIor : ℝ
  emissionLuminance : ℝ
  emissionColor : Fin 3 → ℝ
  geometryOpacity : ℝ
  geometryThinWalled : Bool
  geometryNormal : Fin 3 → ℝ
  geometryCoatNormal : Fin 3 → ℝ
  geometryTangent : Fin 3 → ℝ
  geometryCoatTangent : Fin 3 → ℝ

namespace OpenPbrParams

/-- SPEC: MaterialX.PBRSpec.md L1916-1969.
Passive authoring domain. In particular the metal node requires unit specular
weight even though the surface UI only gives a soft upper limit. -/
structure Valid (p : OpenPbrParams) : Prop where
  baseWeight : 0 ≤ p.baseWeight ∧ p.baseWeight ≤ 1
  baseColor : ∀ i, 0 ≤ p.baseColor i ∧ p.baseColor i ≤ 1
  baseDiffuseRoughness : 0 ≤ p.baseDiffuseRoughness ∧ p.baseDiffuseRoughness ≤ 1
  baseMetalness : 0 ≤ p.baseMetalness ∧ p.baseMetalness ≤ 1
  specularWeight : 0 ≤ p.specularWeight ∧ p.specularWeight ≤ 1
  specularColor : ∀ i, 0 ≤ p.specularColor i ∧ p.specularColor i ≤ 1
  specularRoughness : 0 ≤ p.specularRoughness ∧ p.specularRoughness ≤ 1
  specularIor : 1 ≤ p.specularIor
  specularRoughnessAnisotropy : 0 ≤ p.specularRoughnessAnisotropy ∧ p.specularRoughnessAnisotropy ≤ 1
  transmissionWeight : 0 ≤ p.transmissionWeight ∧ p.transmissionWeight ≤ 1
  transmissionColor : ∀ i, 0 ≤ p.transmissionColor i ∧ p.transmissionColor i ≤ 1
  transmissionDepth : 0 ≤ p.transmissionDepth
  transmissionScatter : ∀ i, 0 ≤ p.transmissionScatter i ∧ p.transmissionScatter i ≤ 1
  transmissionScatterAnisotropy : -1 ≤ p.transmissionScatterAnisotropy ∧ p.transmissionScatterAnisotropy ≤ 1
  transmissionDispersionScale : 0 ≤ p.transmissionDispersionScale ∧ p.transmissionDispersionScale ≤ 1
  transmissionDispersionAbbeNumber : 0 ≤ p.transmissionDispersionAbbeNumber
  subsurfaceWeight : 0 ≤ p.subsurfaceWeight ∧ p.subsurfaceWeight ≤ 1
  subsurfaceColor : ∀ i, 0 ≤ p.subsurfaceColor i ∧ p.subsurfaceColor i ≤ 1
  subsurfaceRadius : 0 ≤ p.subsurfaceRadius
  subsurfaceRadiusScale : ∀ i, 0 ≤ p.subsurfaceRadiusScale i ∧ p.subsurfaceRadiusScale i ≤ 1
  subsurfaceScatterAnisotropy : -1 ≤ p.subsurfaceScatterAnisotropy ∧ p.subsurfaceScatterAnisotropy ≤ 1
  fuzzWeight : 0 ≤ p.fuzzWeight ∧ p.fuzzWeight ≤ 1
  fuzzColor : ∀ i, 0 ≤ p.fuzzColor i ∧ p.fuzzColor i ≤ 1
  fuzzRoughness : 0 ≤ p.fuzzRoughness ∧ p.fuzzRoughness ≤ 1
  coatWeight : 0 ≤ p.coatWeight ∧ p.coatWeight ≤ 1
  coatColor : ∀ i, 0 ≤ p.coatColor i ∧ p.coatColor i ≤ 1
  coatRoughness : 0 ≤ p.coatRoughness ∧ p.coatRoughness ≤ 1
  coatRoughnessAnisotropy : 0 ≤ p.coatRoughnessAnisotropy ∧ p.coatRoughnessAnisotropy ≤ 1
  coatIor : 1 ≤ p.coatIor
  coatDarkening : 0 ≤ p.coatDarkening ∧ p.coatDarkening ≤ 1
  thinFilmWeight : 0 ≤ p.thinFilmWeight ∧ p.thinFilmWeight ≤ 1
  thinFilmThickness : 0 ≤ p.thinFilmThickness
  thinFilmIor : 1 ≤ p.thinFilmIor
  geometryOpacity : 0 ≤ p.geometryOpacity ∧ p.geometryOpacity ≤ 1

/-- SPEC: MaterialX.PBRSpec.md L2020-2123.
Base and specular weights act within the lobes, independently of these graph mixes. -/
def weights (p : OpenPbrParams) (S : Type) : OpenPbrCompositionWeights S :=
  ⟨fun _ => p.subsurfaceWeight, fun _ => p.transmissionWeight, fun _ => p.baseMetalness,
   fun _ => p.fuzzWeight, fun _ => p.coatWeight⟩

theorem weights_unit {p : OpenPbrParams} (hp : p.Valid) (S : Type) :
    OpenPbrWeightsUnit (p.weights S) :=
  ⟨fun _ => hp.subsurfaceWeight, fun _ => hp.transmissionWeight, fun _ => hp.baseMetalness,
   fun _ => hp.fuzzWeight, fun _ => hp.coatWeight⟩

/-- SPEC: MaterialX.PBRSpec.md L2044-2058.
Coat-relative index after scaling the facing reflectance. -/
def index (p : OpenPbrParams) : ℝ :=
  let n := openPbrCoatedSpecularIor p.specularIor p.coatIor p.coatWeight
  let f := p.specularWeight * ((n-1)/(n+1))^2
  let e := (if n > 1 then (1:ℝ) else if n < 1 then -1 else 0) * √(max 0 (min 0.99999 f))
  (1+e)/(1-e)

theorem index_pos (p : OpenPbrParams) : 0 < p.index := by
  unfold index
  dsimp only
  generalize p.specularWeight * _ = f
  have h : √(max 0 (min 0.99999 f)) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have h0 := Real.sqrt_nonneg (max 0 (min 0.99999 f))
  split_ifs <;> apply div_pos <;> linarith

/-- SPEC: MaterialX.PBRSpec.md L2138-2150. Microfacet widths in the tangent frame. -/
def axes (r a : ℝ) : ℝ × ℝ :=
  let x := r^2 * √(2 / (1 + (1-a)^2))
  (x, (1-a)*x)

theorem axes_nonneg (r a : ℝ) (ha : a ≤ 1) :
    0 ≤ (axes r a).1 ∧ 0 ≤ (axes r a).2 := by
  have := sub_nonneg.mpr ha
  unfold axes
  dsimp only
  constructor <;> positivity

end OpenPbrParams
end
end MtlxSpec
