import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Selected MaterialX PBS equations

SPEC: MaterialX.PBRSpec.md L319-330 (anisotropic GGX), L478-497 (qualitative
Oren–Nayar), L572-590 (dielectric Fresnel), L781-790 (Conty–Kulla sheen),
L1111-1134 (mix), L1141-1165 (layer)

The analytic equations below model the explicitly stated scalar formulas. A BSDF
sample pairs an RGB response and RGB vertical-layering transmittance at one sample
(the sample index represents the directional arguments). This does not model the
full hemispherical integration, energy compensation, or the renderer-specific
sampling algorithms.
-/
namespace MtlxSpec

open Real

abbrev Spectrum := Fin 3 → ℝ

def spectrumAdd (a b : Spectrum) : Spectrum := fun i => a i + b i
def spectrumMul (a b : Spectrum) : Spectrum := fun i => a i * b i
def spectrumScale (s : ℝ) (a : Spectrum) : Spectrum := fun i => s * a i

/-- SPEC: MaterialX.PBRSpec.md L319-330. -/
noncomputable def ggxD (alphaX alphaY hx hy hz : ℝ) : ℝ :=
  1 / (π * alphaX * alphaY *
    ((hx / alphaX) ^ 2 + (hy / alphaY) ^ 2 + hz ^ 2) ^ 2)

/-- For positive roughness axes, the GGX distribution cannot be negative. -/
theorem ggxD_nonneg (alphaX alphaY hx hy hz : ℝ)
    (hX : 0 < alphaX) (hY : 0 < alphaY) :
    0 ≤ ggxD alphaX alphaY hx hy hz := by
  unfold ggxD
  apply div_nonneg
  · norm_num
  · positivity

/-- SPEC: MaterialX.PBRSpec.md L572-590. Total internal reflection is handled explicitly. -/
noncomputable def dielectricFresnel (eta cosine : ℝ) : ℝ :=
  if eta ^ 2 + cosine ^ 2 < 1 then 1 else
    let g := sqrt (eta ^ 2 + cosine ^ 2 - 1)
    (1 / 2) * ((g - cosine) ^ 2 / (g + cosine) ^ 2) *
      (1 + (cosine * (g + cosine) - 1) ^ 2 /
        (cosine * (g - cosine) + 1) ^ 2)

/-- The undipped generalized Schlick curve. `r0`/`r90` are endpoint reflectances. -/
noncomputable def schlickBaseR (r0 r90 exponent cosine : ℝ) : ℝ :=
  r0 + (r90 - r0) * (1 - cosine) ^ exponent

/-- The normal-incidence Schlick endpoint is `r0`. -/
theorem schlickBaseR_at_one (r0 r90 exponent : ℝ)
    (hExponent : 0 < exponent) :
    schlickBaseR r0 r90 exponent 1 = r0 := by
  simp [schlickBaseR, (ne_of_gt hExponent)]

/-- At grazing incidence the Schlick endpoint is `r90`. -/
theorem schlickBaseR_at_zero (r0 r90 exponent : ℝ) :
    schlickBaseR r0 r90 exponent 0 = r90 := by
  simp [schlickBaseR]

/-- SPEC: MaterialX.PBRSpec.md L697-706. -/
noncomputable def generalizedSchlickAmplitudeR
    (r0 r90 tint exponent : ℝ) : ℝ :=
  let cmax : ℝ := 1 / 7
  schlickBaseR r0 r90 exponent cmax * (1 - tint) /
    (cmax * (1 - cmax) ^ 6)

/-- SPEC: MaterialX.PBRSpec.md L709-710. -/
noncomputable def generalizedSchlickR
    (r0 r90 tint exponent cosine : ℝ) : ℝ :=
  schlickBaseR r0 r90 exponent cosine -
    generalizedSchlickAmplitudeR r0 r90 tint exponent *
      cosine * (1 - cosine) ^ 6

/-- At the configured dip angle, the generalized curve equals the untinted curve
scaled by `color82`. -/
theorem generalizedSchlickR_at_dip
    (r0 r90 tint exponent : ℝ) :
    generalizedSchlickR r0 r90 tint exponent (1 / 7) =
      tint * schlickBaseR r0 r90 exponent (1 / 7) := by
  unfold generalizedSchlickR generalizedSchlickAmplitudeR
  norm_num [schlickBaseR]
  ring

/-- SPEC: MaterialX.PBRSpec.md L478-497. -/
noncomputable def orenNayarA (sigma : ℝ) : ℝ :=
  1 - (1 / 2) * (sigma ^ 2 / (sigma ^ 2 + 0.33))

/-- SPEC: MaterialX.PBRSpec.md L478-497. -/
noncomputable def orenNayarB (sigma : ℝ) : ℝ :=
  0.45 * (sigma ^ 2 / (sigma ^ 2 + 0.09))

/-- SPEC: MaterialX.PBRSpec.md L490-497. -/
noncomputable def orenNayarGeometry (phiI phiO alpha beta : ℝ) : ℝ :=
  max 0 (cos (phiI - phiO)) * sin alpha * tan beta

/-- SPEC: MaterialX.PBRSpec.md L490-497. -/
noncomputable def orenNayarBRDF (rho sigma phiI phiO alpha beta : ℝ) : ℝ :=
  rho / π * (orenNayarA sigma + orenNayarB sigma *
    orenNayarGeometry phiI phiO alpha beta)

/-- SPEC: MaterialX.PBRSpec.md L781-790. Defined for positive roughness. -/
noncomputable def sheenD (roughness cosHalf : ℝ) : ℝ :=
  (2 + 1 / roughness) * (1 - cosHalf ^ 2) ^ (1 / (2 * roughness)) /
    (2 * π)

/-- SPEC: MaterialX.PBRSpec.md L788-790. -/
noncomputable def sheenBRDF (tint roughness cosHalf cosI cosO : ℝ) : ℝ :=
  tint * sheenD roughness cosHalf /
    (4 * (cosI + cosO - cosI * cosO))

/-- A pointwise sample of a BSDF's RGB response and vertical transmittance. -/
structure Bsdf (Sample : Type) where
  response : Sample → Spectrum
  transmittance : Sample → Spectrum

@[ext] theorem Bsdf.ext {Sample : Type} {a b : Bsdf Sample}
    (hResponse : a.response = b.response)
    (hTransmittance : a.transmittance = b.transmittance) : a = b := by
  cases a
  cases b
  simp_all

/-- SPEC: MaterialX.PBRSpec.md L1111-1134. -/
def mixBsdf {Sample : Type} (bg fg : Bsdf Sample) (weight : Sample → ℝ) : Bsdf Sample :=
  { response := fun q =>
      spectrumAdd (spectrumScale (1 - weight q) (bg.response q))
                  (spectrumScale (weight q) (fg.response q))
    transmittance := fun q =>
      spectrumAdd (spectrumScale (1 - weight q) (bg.transmittance q))
                  (spectrumScale (weight q) (fg.transmittance q)) }

/-- SPEC: MaterialX.PBRSpec.md L1141-1165. -/
def layerBsdf {Sample : Type} (top base : Bsdf Sample) : Bsdf Sample :=
  { response := fun q =>
      spectrumAdd (top.response q)
        (spectrumMul (top.transmittance q) (base.response q))
    transmittance := fun q =>
      spectrumMul (top.transmittance q) (base.transmittance q) }

theorem mixBsdf_zero {Sample : Type} (bg fg : Bsdf Sample) :
    mixBsdf bg fg (fun _ => 0) = bg := by
  cases bg with
  | mk bgResponse bgTrans =>
    cases fg with
    | mk fgResponse fgTrans =>
      ext q i <;> simp [mixBsdf, spectrumAdd, spectrumScale]

theorem mixBsdf_one {Sample : Type} (bg fg : Bsdf Sample) :
    mixBsdf bg fg (fun _ => 1) = fg := by
  cases bg with
  | mk bgResponse bgTrans =>
    cases fg with
    | mk fgResponse fgTrans =>
      ext q i <;> simp [mixBsdf, spectrumAdd, spectrumScale]

/-- Swapping the two layers and complementing the mix weight preserves the BSDF. -/
theorem mixBsdf_complement {Sample : Type} (bg fg : Bsdf Sample)
    (weight : Sample → ℝ) :
    mixBsdf bg fg weight = mixBsdf fg bg (fun q => 1 - weight q) := by
  ext q i <;> simp [mixBsdf, spectrumAdd, spectrumScale] <;> ring

theorem layerBsdf_associative {Sample : Type} (a b c : Bsdf Sample) :
    layerBsdf (layerBsdf a b) c = layerBsdf a (layerBsdf b c) := by
  ext q i <;> simp [layerBsdf, spectrumAdd, spectrumMul] <;> ring

theorem dielectricFresnel_totalInternalReflection (eta cosine : ℝ)
    (h : eta ^ 2 + cosine ^ 2 < 1) : dielectricFresnel eta cosine = 1 := by
  simp [dielectricFresnel, h]

end MtlxSpec
