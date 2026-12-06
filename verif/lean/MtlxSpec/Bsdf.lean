import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Selected MaterialX PBS equations

SPEC: MaterialX.PBRSpec.md L150-153 (VDF normalization and coefficient units),
L319-347 (anisotropic GGX and height-correlated Smith masking-shadowing), L478-502 (Oren–Nayar), L572-590
(dielectric Fresnel), L628-647 (conductor Fresnel), L697-710 (generalized Schlick dip), L781-790 (Conty–Kulla
sheen), L840-861 (uniform EDF and emission), L430-431 (volume source),
L952-1040 (absorption, albedo and Henyey–Greenstein VDF), L1095-1100 (light emission), L1111-1134 (mix), and
L1141-1165 (layer), and L2186-2238 (EON)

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

/-- One coefficient-wise interpretation of the distribution multiply equation
(PBRSpec.md L1219-1236), applied to absorption or scattering. The specification
separately describes a normalized phase function and its coefficients, so this
is an explicit interpretation rather than a claimed unique VDF semantics. -/
def scaleVdfCoefficient (weight coefficient : Spectrum) : Spectrum :=
  spectrumMul weight coefficient

/-- Absorption-coefficient expression in the MaterialX MDL target's
`mx_multiply_vdf_color3` and `mx_multiply_vdf_float` implementations. -/
def mdlWeightedVdfAbsorption (weight absorption : Spectrum) : Spectrum :=
  fun i => 1 - weight i * (1 - absorption i)

/-- The two interpretations differ by `1 - weight` in each channel. -/
theorem mdlWeightedVdfAbsorption_sub_scaled (weight absorption : Spectrum)
    (i : Fin 3) :
    mdlWeightedVdfAbsorption weight absorption i -
      scaleVdfCoefficient weight absorption i = 1 - weight i := by
  unfold mdlWeightedVdfAbsorption scaleVdfCoefficient spectrumMul
  ring

/-- In particular, the MDL expression retains unit absorption at zero weight,
while coefficient-wise scaling gives zero. -/
theorem mdlWeightedVdfAbsorption_zero_weight (absorption : Spectrum)
    (i : Fin 3) :
    mdlWeightedVdfAbsorption (fun _ => 0) absorption i = 1 ∧
      scaleVdfCoefficient (fun _ => 0) absorption i = 0 := by
  simp [mdlWeightedVdfAbsorption, scaleVdfCoefficient, spectrumMul]

/-- SPEC: PBRSpec.md L840-850. A uniform EDF emits its color in every direction. -/
def uniformEdf (color : Spectrum) : Spectrum := color

/-- SPEC: PBRSpec.md L952-970. Beer-Lambert transmittance for absorption. -/
noncomputable def beerLambertAbsorption (sigmaA : Spectrum) (distance : ℝ) :
    Spectrum := fun i => exp (-(sigmaA i) * distance)

/-- SPEC: PBRSpec.md L991-1003. Extinction is absorption plus scattering. -/
def extinctionCoefficient (sigmaA sigmaS : Spectrum) : Spectrum :=
  spectrumAdd sigmaA sigmaS

/-- SPEC: PBRSpec.md L991-1003. The fraction of extinction due to scattering. -/
noncomputable def singleScatteringAlbedo (sigmaA sigmaS : Spectrum) : Spectrum :=
  fun i => sigmaS i / extinctionCoefficient sigmaA sigmaS i

/-- SPEC: PBRSpec.md L423-431. The MaterialX EDF already supplies the volume
emission source per unit distance; it is not multiplied by absorption again. -/
def volumeEmissionSource (edfEmission : Spectrum) : Spectrum := edfEmission

/-- PBRSpec.md L430 describes the equivalent source in the alternate Pharr
convention, where emitted radiance is multiplied by absorption. The input here
is that convention's radiance, not the MaterialX EDF's emission source. -/
def pharrVolumeEmissionSource (sigmaA emittedRadiance : Spectrum) : Spectrum :=
  spectrumMul sigmaA emittedRadiance

/-- MaterialX emission survives even when the medium has zero absorption. -/
theorem volumeEmissionSource_identity (edfEmission : Spectrum) (i : Fin 3) :
    volumeEmissionSource edfEmission i = edfEmission i := rfl

/-- The two input conventions differ at zero absorption: MaterialX's
unit emission is still a unit source, while Pharr radiance has zero source. -/
theorem volumeEmissionSource_zero_absorption_witness :
    volumeEmissionSource (fun _ => 1) 0 = 1 ∧
      pharrVolumeEmissionSource (fun _ => 0) (fun _ => 1) 0 = 0 := by
  norm_num [volumeEmissionSource, pharrVolumeEmissionSource, spectrumMul]

theorem singleScatteringAlbedo_bounds (sigmaA sigmaS : Spectrum) (i : Fin 3)
    (hAbsorption : 0 ≤ sigmaA i) (hScattering : 0 ≤ sigmaS i)
    (hExtinction : 0 < extinctionCoefficient sigmaA sigmaS i) :
    0 ≤ singleScatteringAlbedo sigmaA sigmaS i ∧
      singleScatteringAlbedo sigmaA sigmaS i ≤ 1 := by
  constructor
  · unfold singleScatteringAlbedo
    exact div_nonneg hScattering (le_of_lt hExtinction)
  · unfold singleScatteringAlbedo
    apply (div_le_iff₀ hExtinction).2
    unfold extinctionCoefficient spectrumAdd
    nlinarith

theorem volumeEmissionSource_nonneg (edfEmission : Spectrum) (i : Fin 3)
    (hEmission : 0 ≤ edfEmission i) :
    0 ≤ volumeEmissionSource edfEmission i := hEmission

theorem pharrVolumeEmissionSource_nonneg (sigmaA emittedRadiance : Spectrum)
    (i : Fin 3) (hAbsorption : 0 ≤ sigmaA i)
    (hRadiance : 0 ≤ emittedRadiance i) :
    0 ≤ pharrVolumeEmissionSource sigmaA emittedRadiance i := by
  exact mul_nonneg hAbsorption hRadiance

/-- SPEC: PBRSpec.md L1018-1027. Henyey-Greenstein phase function. -/
noncomputable def henyeyGreensteinPhase (g cosine : ℝ) : ℝ :=
  (1 / (4 * π)) * (1 - g ^ 2) /
    (1 + g ^ 2 - 2 * g * cosine) ^ (3 / 2 : ℝ)

/-- SPEC: PBRSpec.md L1095-1100. Light intensity and exposure scale an EDF. -/
noncomputable def lightEmission (edf : Spectrum) (intensity exposure : ℝ) :
    Spectrum := fun i => intensity * 2 ^ exposure * edf i

theorem uniformEdf_identity (color : Spectrum) : uniformEdf color = color := rfl

theorem beerLambertAbsorption_at_zero (sigmaA : Spectrum) :
    beerLambertAbsorption sigmaA 0 = fun _ => 1 := by
  funext i
  simp [beerLambertAbsorption]

theorem beerLambertAbsorption_nonneg (sigmaA : Spectrum) (distance : ℝ)
    (i : Fin 3) :
    0 ≤ beerLambertAbsorption sigmaA distance i := by
  unfold beerLambertAbsorption
  positivity

theorem henyeyGreensteinPhase_isotropic (cosine : ℝ) :
    henyeyGreensteinPhase 0 cosine = 1 / (4 * π) := by
  unfold henyeyGreensteinPhase
  simp

/-- The Henyey-Greenstein phase function is nonnegative for a physical
anisotropy and a nonsingular direction pair. -/
theorem henyeyGreensteinPhase_nonneg (g cosine : ℝ)
    (hGLo : -1 ≤ g) (hGHi : g ≤ 1)
    (hDenom : 0 < 1 + g ^ 2 - 2 * g * cosine) :
    0 ≤ henyeyGreensteinPhase g cosine := by
  have hNumerator : 0 ≤ 1 - g ^ 2 := by nlinarith
  have hScale : 0 ≤ 1 / (4 * π) := by positivity
  have hPower : 0 < (1 + g ^ 2 - 2 * g * cosine) ^ (3 / 2 : ℝ) := by
    positivity
  unfold henyeyGreensteinPhase
  apply div_nonneg
  · exact mul_nonneg hScale hNumerator
  · exact le_of_lt hPower

theorem lightEmission_nonneg (edf : Spectrum) (intensity exposure : ℝ)
    (hIntensity : 0 ≤ intensity) (hEdf : ∀ i, 0 ≤ edf i) (i : Fin 3) :
    0 ≤ lightEmission edf intensity exposure i := by
  unfold lightEmission
  exact mul_nonneg (mul_nonneg hIntensity (by positivity)) (hEdf i)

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

/-- The isotropic microfacet distribution is even in its first tangent slope. -/
theorem ggxD_evenHx (alphaX alphaY hx hy hz : ℝ) :
    ggxD alphaX alphaY (-hx) hy hz = ggxD alphaX alphaY hx hy hz := by
  simp [ggxD, neg_div]

/-- The isotropic microfacet distribution is even in its second tangent slope. -/
theorem ggxD_evenHy (alphaX alphaY hx hy hz : ℝ) :
    ggxD alphaX alphaY hx (-hy) hz = ggxD alphaX alphaY hx hy hz := by
  simp [ggxD, neg_div]

/-- SPEC: PBRSpec.md L330-347. Direction length after anisotropic roughness stretch. -/
noncomputable def ggxStretchedLength (alphaX alphaY wx wy wz : ℝ) : ℝ :=
  sqrt (alphaX ^ 2 * wx ^ 2 + alphaY ^ 2 * wy ^ 2 + wz ^ 2)

/-- Height-correlated Smith masking-shadowing for anisotropic GGX. -/
noncomputable def ggxG2
    (alphaX alphaY ix iy iz ox oy oz : ℝ) : ℝ :=
  let li := ggxStretchedLength alphaX alphaY ix iy iz
  let lo := ggxStretchedLength alphaX alphaY ox oy oz
  2 * |iz| * |oz| / (|iz| * lo + |oz| * li)

theorem ggxG2_symmetric (alphaX alphaY ix iy iz ox oy oz : ℝ) :
    ggxG2 alphaX alphaY ix iy iz ox oy oz =
      ggxG2 alphaX alphaY ox oy oz ix iy iz := by
  unfold ggxG2
  ring

theorem ggxG2_nonneg (alphaX alphaY ix iy iz ox oy oz : ℝ)
    (hDenom :
      0 < |iz| * ggxStretchedLength alphaX alphaY ox oy oz +
        |oz| * ggxStretchedLength alphaX alphaY ix iy iz) :
    0 ≤ ggxG2 alphaX alphaY ix iy iz ox oy oz := by
  unfold ggxG2
  apply div_nonneg
  · positivity
  · exact le_of_lt hDenom

/-- LightRT isotropic height-correlated Smith visibility; it agrees with the
PBRSpec G2 for unit directions in the upper hemisphere. -/
noncomputable def lightRtGgxSmithG2 (alpha nDotV nDotL : ℝ) : ℝ :=
  if nDotV ≤ 0 ∨ nDotL ≤ 0 then 0 else
    let lv := sqrt (alpha ^ 2 + (1 - alpha ^ 2) * nDotV ^ 2)
    let ll := sqrt (alpha ^ 2 + (1 - alpha ^ 2) * nDotL ^ 2)
    2 * nDotV * nDotL / (nDotV * ll + nDotL * lv)

theorem lightRtGgxSmithG2_eq_ggxG2 (alpha ix iy iz ox oy oz : ℝ)
    (hi : ix ^ 2 + iy ^ 2 + iz ^ 2 = 1)
    (ho : ox ^ 2 + oy ^ 2 + oz ^ 2 = 1)
    (hiz : 0 < iz) (hoz : 0 < oz) :
    lightRtGgxSmithG2 alpha iz oz = ggxG2 alpha alpha ix iy iz ox oy oz := by
  have hli : alpha ^ 2 + (1 - alpha ^ 2) * iz ^ 2 =
      alpha ^ 2 * ix ^ 2 + alpha ^ 2 * iy ^ 2 + iz ^ 2 := by nlinarith [hi]
  have hlo : alpha ^ 2 + (1 - alpha ^ 2) * oz ^ 2 =
      alpha ^ 2 * ox ^ 2 + alpha ^ 2 * oy ^ 2 + oz ^ 2 := by nlinarith [ho]
  simp [lightRtGgxSmithG2, ggxG2, ggxStretchedLength, not_le_of_gt hiz, not_le_of_gt hoz,
    abs_of_pos hiz, abs_of_pos hoz, hli, hlo]

/-- LightRT's Schlick approximation used by its isotropic dielectric GGX lobe. -/
noncomputable def lightRtSchlick (f0 f90 cosine : ℝ) : ℝ :=
  let m := max 0 (min 1 (1 - cosine))
  f0 + (f90 - f0) * m ^ 5

/-- LightRT's isotropic GGX distribution in the N·H form used by `bsdf.c`.
`alpha` is the squared authored roughness after the renderer's clamp. -/
noncomputable def lightRtGgxD (alpha nDotH : ℝ) : ℝ :=
  if nDotH ≤ 0 then 0 else
    let alpha2 := alpha ^ 2
    alpha2 / (π * (nDotH ^ 2 * (alpha2 - 1) + 1) ^ 2)

/-- Pointwise LightRT specular response before material-layer attenuation.
Its visibility term is height-correlated Smith. -/
noncomputable def lightRtGgxSpecular
    (alpha nDotH nDotV nDotL vDotH f0 f90 : ℝ) : ℝ :=
  if nDotV ≤ 0 ∨ nDotL ≤ 0 then 0 else
    lightRtSchlick f0 f90 vDotH * lightRtGgxD alpha nDotH *
      lightRtGgxSmithG2 alpha nDotV nDotL /
        (4 * nDotV * nDotL)

/-- SPEC: MaterialX.PBRSpec.md L572-590. Total internal reflection is handled explicitly. -/
noncomputable def dielectricFresnel (eta cosine : ℝ) : ℝ :=
  if eta ^ 2 + cosine ^ 2 < 1 then 1 else
    let g := sqrt (eta ^ 2 + cosine ^ 2 - 1)
    (1 / 2) * ((g - cosine) ^ 2 / (g + cosine) ^ 2) *
      (1 + (cosine * (g + cosine) - 1) ^ 2 /
        (cosine * (g - cosine) + 1) ^ 2)

/-- Conductor Fresnel intermediate magnitude. SPEC: PBRSpec.md L628-640. -/
noncomputable def conductorA2B2 (eta kappa sin2Theta : ℝ) : ℝ :=
  sqrt ((eta ^ 2 - kappa ^ 2 - sin2Theta) ^ 2 +
    4 * eta ^ 2 * kappa ^ 2)

/-- Positive real part of the complex transmitted-angle cosine term. -/
noncomputable def conductorA (eta kappa sin2Theta : ℝ) : ℝ :=
  sqrt (max 0 ((conductorA2B2 eta kappa sin2Theta + eta ^ 2 -
    kappa ^ 2 - sin2Theta) / 2))

/-- s-polarized conductor Fresnel reflectance. -/
noncomputable def conductorRs (eta kappa cosine : ℝ) : ℝ :=
  let sin2Theta := 1 - cosine ^ 2
  let a := conductorA eta kappa sin2Theta
  let a2b2 := conductorA2B2 eta kappa sin2Theta
  (a2b2 - 2 * a * cosine + cosine ^ 2) /
    (a2b2 + 2 * a * cosine + cosine ^ 2)

/-- p-polarized conductor Fresnel reflectance. -/
noncomputable def conductorRp (eta kappa cosine : ℝ) : ℝ :=
  let sin2Theta := 1 - cosine ^ 2
  let a := conductorA eta kappa sin2Theta
  let a2b2 := conductorA2B2 eta kappa sin2Theta
  conductorRs eta kappa cosine *
    (cosine ^ 2 * a2b2 - 2 * a * cosine * sin2Theta + sin2Theta ^ 2) /
    (cosine ^ 2 * a2b2 + 2 * a * cosine * sin2Theta + sin2Theta ^ 2)

/-- Unpolarized conductor Fresnel reflectance. -/
noncomputable def conductorFresnel (eta kappa cosine : ℝ) : ℝ :=
  (conductorRs eta kappa cosine + conductorRp eta kappa cosine) / 2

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

/-- For a unit-range cosine and nonnegative exponent, Schlick stays between
its endpoint reflectances when `r0 ≤ r90`. -/
theorem schlickBaseR_bounds (r0 r90 exponent cosine : ℝ)
    (hR : r0 ≤ r90) (hCosLo : 0 ≤ cosine) (hCosHi : cosine ≤ 1)
    (hExponent : 0 ≤ exponent) :
    r0 ≤ schlickBaseR r0 r90 exponent cosine ∧
      schlickBaseR r0 r90 exponent cosine ≤ r90 := by
  have hBase : 0 ≤ 1 - cosine := by linarith
  have hWeight : 0 ≤ (1 - cosine) ^ exponent := Real.rpow_nonneg hBase _
  have hWeightOne : (1 - cosine) ^ exponent ≤ 1 :=
    Real.rpow_le_one hBase (by linarith) hExponent
  constructor
  · unfold schlickBaseR
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) hWeight]
  · unfold schlickBaseR
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hWeightOne)]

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

/-- For nonnegative roughness, the qualitative Oren–Nayar coefficients stay
within the ranges implied by their rational formulas. -/
theorem orenNayarAB_bounds (sigma : ℝ) :
    (1 / 2 : ℝ) ≤ orenNayarA sigma ∧ orenNayarA sigma ≤ 1 ∧
      0 ≤ orenNayarB sigma ∧ orenNayarB sigma ≤ 0.45 := by
  have hSigmaSq : 0 ≤ sigma ^ 2 := sq_nonneg sigma
  have hDenA : 0 < sigma ^ 2 + 0.33 := by positivity
  have hDenB : 0 < sigma ^ 2 + 0.09 := by positivity
  have hRatioA : 0 ≤ sigma ^ 2 / (sigma ^ 2 + 0.33) :=
    div_nonneg hSigmaSq (le_of_lt hDenA)
  have hRatioAOne : sigma ^ 2 / (sigma ^ 2 + 0.33) ≤ 1 := by
    apply (div_le_iff₀ hDenA).2
    nlinarith
  have hRatioB : 0 ≤ sigma ^ 2 / (sigma ^ 2 + 0.09) :=
    div_nonneg hSigmaSq (le_of_lt hDenB)
  have hRatioBOne : sigma ^ 2 / (sigma ^ 2 + 0.09) ≤ 1 := by
    apply (div_le_iff₀ hDenB).2
    nlinarith
  constructor
  · unfold orenNayarA
    nlinarith
  constructor
  · unfold orenNayarA
    nlinarith
  constructor
  · unfold orenNayarB
    positivity
  · unfold orenNayarB
    nlinarith

/-- SPEC: MaterialX.PBRSpec.md L490-497. -/
noncomputable def orenNayarGeometry (phiI phiO alpha beta : ℝ) : ℝ :=
  max 0 (cos (phiI - phiO)) * sin alpha * tan beta

/-- SPEC: MaterialX.PBRSpec.md L490-497. -/
noncomputable def orenNayarBRDF (rho sigma phiI phiO alpha beta : ℝ) : ℝ :=
  rho / π * (orenNayarA sigma + orenNayarB sigma *
    orenNayarGeometry phiI phiO alpha beta)

/-- SPEC: MaterialX.PBRSpec.md L521-523. Burley diffuse's grazing Fresnel value. -/
noncomputable def burleyDiffuseFd90 (roughness dotWiHalf : ℝ) : ℝ :=
  1 / 2 + 2 * roughness * dotWiHalf ^ 2

/-- SPEC: MaterialX.PBRSpec.md L525-527. Modified Schlick diffuse factor. -/
noncomputable def burleyDiffuseFactor
    (roughness dotWiHalf cosine : ℝ) : ℝ :=
  1 + (burleyDiffuseFd90 roughness dotWiHalf - 1) * (1 - cosine) ^ 5

theorem burleyDiffuseFd90_bounds (roughness dotWiHalf : ℝ)
    (hRoughLo : 0 ≤ roughness) (hRoughHi : roughness ≤ 1)
    (hDotLo : 0 ≤ dotWiHalf) (hDotHi : dotWiHalf ≤ 1) :
    1 / 2 ≤ burleyDiffuseFd90 roughness dotWiHalf ∧
      burleyDiffuseFd90 roughness dotWiHalf ≤ 5 / 2 := by
  have hDotSq : 0 ≤ dotWiHalf ^ 2 := sq_nonneg _
  have hDotSqHi : dotWiHalf ^ 2 ≤ 1 := by nlinarith
  have hProductLo : 0 ≤ roughness * dotWiHalf ^ 2 := mul_nonneg hRoughLo hDotSq
  have hProductHi : roughness * dotWiHalf ^ 2 ≤ 1 := by
    calc
      roughness * dotWiHalf ^ 2 ≤ 1 * dotWiHalf ^ 2 :=
        mul_le_mul_of_nonneg_right hRoughHi hDotSq
      _ ≤ 1 := by nlinarith
  unfold burleyDiffuseFd90
  constructor <;> nlinarith

/-- An affine response with coefficient in `[-1/2, 3/2]` stays in
`[1/2, 5/2]` when its weight is in the unit interval. -/
theorem unitWeightAffineBounds (coefficient weight : ℝ)
    (hCoefficientLo : -(1 / 2 : ℝ) ≤ coefficient)
    (hCoefficientHi : coefficient ≤ 3 / 2)
    (hWeightLo : 0 ≤ weight) (hWeightHi : weight ≤ 1) :
    1 / 2 ≤ 1 + coefficient * weight ∧ 1 + coefficient * weight ≤ 5 / 2 := by
  constructor
  · by_cases hCoefficient : 0 ≤ coefficient
    · nlinarith [mul_nonneg hCoefficient hWeightLo]
    · have hProduct : 0 ≤ (-coefficient) * (1 - weight) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  · by_cases hCoefficient : 0 ≤ coefficient
    · have hProduct : 0 ≤ coefficient * (1 - weight) :=
        mul_nonneg hCoefficient (by linarith)
      nlinarith
    · have hProduct : 0 ≤ (-coefficient) * weight :=
        mul_nonneg (by linarith) hWeightLo
      nlinarith

theorem burleyDiffuseFactor_bounds (roughness dotWiHalf cosine : ℝ)
    (hRoughLo : 0 ≤ roughness) (hRoughHi : roughness ≤ 1)
    (hDotLo : 0 ≤ dotWiHalf) (hDotHi : dotWiHalf ≤ 1)
    (hCosLo : 0 ≤ cosine) (hCosHi : cosine ≤ 1) :
    1 / 2 ≤ burleyDiffuseFactor roughness dotWiHalf cosine ∧
      burleyDiffuseFactor roughness dotWiHalf cosine ≤ 5 / 2 := by
  have hFd := burleyDiffuseFd90_bounds roughness dotWiHalf
    hRoughLo hRoughHi hDotLo hDotHi
  have hCoefficientLo :
      -(1 / 2 : ℝ) ≤ burleyDiffuseFd90 roughness dotWiHalf - 1 := by linarith
  have hCoefficientHi :
      burleyDiffuseFd90 roughness dotWiHalf - 1 ≤ 3 / 2 := by linarith
  have hBaseLo : 0 ≤ 1 - cosine := by linarith
  have hBaseHi : 1 - cosine ≤ 1 := by linarith
  have hWeightLo : 0 ≤ (1 - cosine) ^ 5 := pow_nonneg hBaseLo _
  have hWeightHi : (1 - cosine) ^ 5 ≤ 1 := pow_le_one₀ hBaseLo hBaseHi
  simpa [burleyDiffuseFactor] using
    unitWeightAffineBounds (burleyDiffuseFd90 roughness dotWiHalf - 1)
      ((1 - cosine) ^ 5) hCoefficientLo hCoefficientHi hWeightLo hWeightHi

/-- SPEC: MaterialX.PBRSpec.md L529-532. Burley diffuse BRDF for a fixed
half-vector dot product and incident/exitant cosines. -/
noncomputable def burleyDiffuseBrdf
    (albedo roughness dotWiHalf cosI cosO : ℝ) : ℝ :=
  albedo / π * burleyDiffuseFactor roughness dotWiHalf cosI *
    burleyDiffuseFactor roughness dotWiHalf cosO

theorem burleyDiffuseBrdf_nonneg (albedo roughness dotWiHalf cosI cosO : ℝ)
    (hAlbedo : 0 ≤ albedo)
    (hRoughLo : 0 ≤ roughness) (hRoughHi : roughness ≤ 1)
    (hDotLo : 0 ≤ dotWiHalf) (hDotHi : dotWiHalf ≤ 1)
    (hCosILo : 0 ≤ cosI) (hCosIHi : cosI ≤ 1)
    (hCosOLo : 0 ≤ cosO) (hCosOHi : cosO ≤ 1) :
    0 ≤ burleyDiffuseBrdf albedo roughness dotWiHalf cosI cosO := by
  have hFactorI := burleyDiffuseFactor_bounds roughness dotWiHalf cosI
    hRoughLo hRoughHi hDotLo hDotHi hCosILo hCosIHi
  have hFactorO := burleyDiffuseFactor_bounds roughness dotWiHalf cosO
    hRoughLo hRoughHi hDotLo hDotHi hCosOLo hCosOHi
  unfold burleyDiffuseBrdf
  exact mul_nonneg
    (mul_nonneg
      (div_nonneg hAlbedo (le_of_lt Real.pi_pos))
      (by linarith [hFactorI.1]))
    (by linarith [hFactorO.1])


theorem burleyDiffuseBrdf_reciprocal (albedo roughness dotWiHalf cosI cosO : ℝ) :
    burleyDiffuseBrdf albedo roughness dotWiHalf cosI cosO =
      burleyDiffuseBrdf albedo roughness dotWiHalf cosO cosI := by
  unfold burleyDiffuseBrdf
  ring

theorem burleyDiffuseBrdf_at_normal (albedo roughness : ℝ) :
    burleyDiffuseBrdf albedo roughness 1 1 1 = albedo / π := by
  simp [burleyDiffuseBrdf, burleyDiffuseFactor, burleyDiffuseFd90]

/-- Shared EON constants from the MaterialX PBRSpec appendix. -/
noncomputable def eonC1 : ℝ := 1 / 2 - 2 / (3 * π)
noncomputable def eonC2 : ℝ := 2 / 3 - 28 / (15 * π)

/-- EON single-scatter normalization. SPEC: PBRSpec.md L2186-2197. -/
noncomputable def eonA (sigma : ℝ) : ℝ := 1 / (1 + eonC1 * sigma)

/-- Fujii's directional function G. SPEC: PBRSpec.md L2207-2210. -/
noncomputable def eonG (theta : ℝ) : ℝ :=
  sin theta * (theta - sin theta * cos theta) +
    (2 / 3) * (sin theta * (1 - sin theta ^ 3) / cos theta - sin theta)

/-- Directional single-scatter albedo for unit albedo. SPEC: PBRSpec.md L2212-2215. -/
noncomputable def eonDirectionalAlbedo (theta sigma : ℝ) : ℝ :=
  eonA sigma + sigma * eonA sigma / π * eonG theta

/-- Cosine-weighted average single-scatter albedo. SPEC: PBRSpec.md L2217-2220. -/
noncomputable def eonAverageAlbedo (sigma : ℝ) : ℝ :=
  (1 + eonC2 * sigma) / (1 + eonC1 * sigma)

/-- EON's effective multi-scatter albedo. SPEC: PBRSpec.md L2225-2230. -/
noncomputable def eonMultiScatterAlbedo (rho sigma : ℝ) : ℝ :=
  rho ^ 2 * eonAverageAlbedo sigma /
    (1 - rho * (1 - eonAverageAlbedo sigma))

/-- EON single-scatter BRDF. `sOverT` follows the conditional in the PBRSpec. -/
noncomputable def eonSingleScatter (rho sigma dot wiCos woCos : ℝ) : ℝ :=
  let s := dot - wiCos * woCos
  let sOverT := if 0 < s then s / max wiCos woCos else s
  rho / π * eonA sigma * (1 + sigma * sOverT)

/-- EON multi-scatter BRDF. Defined where its average-albedo denominator is nonzero. -/
noncomputable def eonMultiScatter (rho sigma eI eO : ℝ) : ℝ :=
  eonMultiScatterAlbedo rho sigma / π *
    ((1 - eO) * (1 - eI)) / (1 - eonAverageAlbedo sigma)

/-- Combined Energy-Preserving Oren-Nayar BRDF. -/
noncomputable def eonBrdf (rho sigma dot wiCos woCos eI eO : ℝ) : ℝ :=
  eonSingleScatter rho sigma dot wiCos woCos + eonMultiScatter rho sigma eI eO


theorem eonSingleScatter_reciprocal (rho sigma dot wiCos woCos : ℝ) :
    eonSingleScatter rho sigma dot wiCos woCos =
      eonSingleScatter rho sigma dot woCos wiCos := by
  unfold eonSingleScatter
  rw [mul_comm woCos wiCos, max_comm woCos wiCos]

theorem eonMultiScatter_reciprocal (rho sigma eI eO : ℝ) :
    eonMultiScatter rho sigma eI eO = eonMultiScatter rho sigma eO eI := by
  unfold eonMultiScatter
  rw [mul_comm (1 - eI) (1 - eO)]

theorem eonBrdf_reciprocal (rho sigma dot wiCos woCos eI eO : ℝ) :
    eonBrdf rho sigma dot wiCos woCos eI eO =
      eonBrdf rho sigma dot woCos wiCos eO eI := by
  simp [eonBrdf, eonSingleScatter_reciprocal, eonMultiScatter_reciprocal]

theorem eonA_at_zero : eonA 0 = 1 := by
  simp [eonA]

theorem eonAverageAlbedo_at_zero : eonAverageAlbedo 0 = 1 := by
  simp [eonAverageAlbedo]

/-- SPEC: MaterialX.PBRSpec.md L781-790. Defined for positive roughness. -/
noncomputable def sheenD (roughness cosHalf : ℝ) : ℝ :=
  (2 + 1 / roughness) * (1 - cosHalf ^ 2) ^ (1 / (2 * roughness)) /
    (2 * π)

/-- The sheen distribution is nonnegative for positive roughness and a valid
half-angle cosine. SPEC: PBRSpec.md L781-790. -/
theorem sheenD_nonneg (roughness cosHalf : ℝ) (hRoughness : 0 < roughness)
    (hCosLo : -1 ≤ cosHalf) (hCosHi : cosHalf ≤ 1) :
    0 ≤ sheenD roughness cosHalf := by
  have hBase : 0 ≤ 1 - cosHalf ^ 2 := by nlinarith
  have hPower : 0 ≤ (1 - cosHalf ^ 2) ^ (1 / (2 * roughness)) :=
    Real.rpow_nonneg hBase _
  have hScale : 0 ≤ 2 + 1 / roughness := by positivity
  have hDenominator : 0 < 2 * π := by positivity
  unfold sheenD
  exact div_nonneg (mul_nonneg hScale hPower) (le_of_lt hDenominator)

/-- SPEC: MaterialX.PBRSpec.md L788-790.
SPEC-ISSUE: LEAN-701 — no energy normalization: the directional albedo can exceed 1. -/
noncomputable def sheenBRDF (tint roughness cosHalf cosI cosO : ℝ) : ℝ :=
  tint * sheenD roughness cosHalf /
    (4 * (cosI + cosO - cosI * cosO))


theorem sheenBRDF_reciprocal (tint roughness cosHalf cosI cosO : ℝ) :
    sheenBRDF tint roughness cosHalf cosI cosO =
      sheenBRDF tint roughness cosHalf cosO cosI := by
  unfold sheenBRDF
  congr 1
  ring

theorem sheenBRDF_nonneg (tint roughness cosHalf cosI cosO : ℝ)
    (ht : 0 ≤ tint) (hr : 0 < roughness) (hlo : -1 ≤ cosHalf) (hhi : cosHalf ≤ 1)
    (hden : 0 ≤ cosI + cosO - cosI * cosO) :
    0 ≤ sheenBRDF tint roughness cosHalf cosI cosO := by
  unfold sheenBRDF
  exact div_nonneg (mul_nonneg ht (sheenD_nonneg roughness cosHalf hr hlo hhi)) (mul_nonneg (by norm_num) hden)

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

/-- A convex BSDF mix preserves pointwise nonnegative response. -/
theorem mixBsdf_response_nonneg {Sample : Type} (bg fg : Bsdf Sample)
    (weight : Sample → ℝ)
    (hBg : ∀ q i, 0 ≤ bg.response q i)
    (hFg : ∀ q i, 0 ≤ fg.response q i)
    (hWeightLo : ∀ q, 0 ≤ weight q)
    (hWeightHi : ∀ q, weight q ≤ 1) :
    ∀ q i, 0 ≤ (mixBsdf bg fg weight).response q i := by
  intro q i
  simp only [mixBsdf, spectrumAdd, spectrumScale]
  exact add_nonneg
    (mul_nonneg (by linarith [hWeightHi q]) (hBg q i))
    (mul_nonneg (hWeightLo q) (hFg q i))

/-- A vertical layer of pointwise nonnegative responses and transmittances stays nonnegative. -/
theorem layerBsdf_nonneg {Sample : Type} (top base : Bsdf Sample)
    (hTopResponse : ∀ q i, 0 ≤ top.response q i)
    (hTopTrans : ∀ q i, 0 ≤ top.transmittance q i)
    (hBaseResponse : ∀ q i, 0 ≤ base.response q i)
    (hBaseTrans : ∀ q i, 0 ≤ base.transmittance q i) :
    (∀ q i, 0 ≤ (layerBsdf top base).response q i) ∧
      (∀ q i, 0 ≤ (layerBsdf top base).transmittance q i) := by
  constructor
  · intro q i
    simp only [layerBsdf, spectrumAdd, spectrumMul]
    exact add_nonneg (hTopResponse q i)
      (mul_nonneg (hTopTrans q i) (hBaseResponse q i))
  · intro q i
    simp only [layerBsdf, spectrumMul]
    exact mul_nonneg (hTopTrans q i) (hBaseTrans q i)

theorem layerBsdf_associative {Sample : Type} (a b c : Bsdf Sample) :
    layerBsdf (layerBsdf a b) c = layerBsdf a (layerBsdf b c) := by
  ext q i <;> simp [layerBsdf, spectrumAdd, spectrumMul] <;> ring

/-- Pointwise algebraic budget for a response interpreted as a normalized
    reflected fraction. This is an assumption on the model, not a claim that
    an arbitrary BRDF sample is a hemispherically integrated reflectance. -/
def BsdfFractionBudget {Sample : Type} (b : Bsdf Sample) : Prop :=
  ∀ q i, 0 ≤ b.response q i ∧ 0 ≤ b.transmittance q i ∧
    b.response q i + b.transmittance q i ≤ 1

/-- Convex horizontal composition preserves an assumed pointwise budget. -/
theorem mixBsdf_fractionBudget {Sample : Type} (bg fg : Bsdf Sample)
    (weight : Sample → ℝ) (hbg : BsdfFractionBudget bg) (hfg : BsdfFractionBudget fg)
    (hlo : ∀ q, 0 ≤ weight q) (hhi : ∀ q, weight q ≤ 1) :
    BsdfFractionBudget (mixBsdf bg fg weight) := by
  intro q i
  obtain ⟨hbr, hbt, hb⟩ := hbg q i
  obtain ⟨hfr, hft, hf⟩ := hfg q i
  have hw0 := hlo q
  have hw1 : 0 ≤ 1 - weight q := sub_nonneg.mpr (hhi q)
  simp only [mixBsdf, spectrumAdd, spectrumScale]
  constructor
  · exact add_nonneg (mul_nonneg hw1 hbr) (mul_nonneg hw0 hfr)
  constructor
  · exact add_nonneg (mul_nonneg hw1 hbt) (mul_nonneg hw0 hft)
  · have h₁ := mul_nonneg hw1 (sub_nonneg.mpr hb)
    have h₂ := mul_nonneg hw0 (sub_nonneg.mpr hf)
    nlinarith

/-- Vertical composition preserves an assumed pointwise response/transmittance
    budget. It does not establish a hemispherical energy bound for a BRDF. -/
theorem layerBsdf_fractionBudget {Sample : Type} (top base : Bsdf Sample)
    (htop : BsdfFractionBudget top) (hbase : BsdfFractionBudget base) :
    BsdfFractionBudget (layerBsdf top base) := by
  intro q i
  obtain ⟨htr, htt, ht⟩ := htop q i
  obtain ⟨hbr, hbt, hb⟩ := hbase q i
  simp only [layerBsdf, spectrumAdd, spectrumMul]
  constructor
  · exact add_nonneg htr (mul_nonneg htt hbr)
  constructor
  · exact mul_nonneg htt hbt
  · have h := mul_nonneg htt (sub_nonneg.mpr hb)
    nlinarith

/-- Transparent empty stack: no response and unit transmittance. -/
def transparentBsdf (Sample : Type) : Bsdf Sample :=
  { response := fun _ _ => 0, transmittance := fun _ _ => 1 }

/-- A list ordered from top to bottom represents a vertically layered stack. -/
def layerBsdfStack {Sample : Type} (layers : List (Bsdf Sample)) : Bsdf Sample :=
  layers.foldr layerBsdf (transparentBsdf Sample)

theorem layerBsdf_transparent_left {Sample : Type} (b : Bsdf Sample) :
    layerBsdf (transparentBsdf Sample) b = b := by
  ext q i <;> simp [layerBsdf, transparentBsdf, spectrumAdd, spectrumMul]

theorem layerBsdf_transparent_right {Sample : Type} (b : Bsdf Sample) :
    layerBsdf b (transparentBsdf Sample) = b := by
  ext q i <;> simp [layerBsdf, transparentBsdf, spectrumAdd, spectrumMul]

/-- Stack transmittance is the product of individual layer transmittances. -/
theorem layerBsdfStack_transmittance {Sample : Type} (layers : List (Bsdf Sample))
    (q : Sample) (i : Fin 3) :
    (layerBsdfStack layers).transmittance q i =
      (layers.map (fun b => b.transmittance q i)).prod := by
  induction layers with
  | nil => simp [layerBsdfStack, transparentBsdf]
  | cons top rest ih =>
    simp only [layerBsdfStack, List.foldr_cons, layerBsdf, spectrumMul,
      List.map_cons, List.prod_cons]
    rw [← ih]
    rfl

/-- Any finite stack of inputs satisfying the fraction budget preserves it. -/
theorem layerBsdfStack_fractionBudget {Sample : Type} (layers : List (Bsdf Sample))
    (h : ∀ b ∈ layers, BsdfFractionBudget b) :
    BsdfFractionBudget (layerBsdfStack layers) := by
  induction layers with
  | nil =>
    intro q i
    simp [layerBsdfStack, transparentBsdf]
  | cons top rest ih =>
    simp only [layerBsdfStack, List.foldr_cons]
    apply layerBsdf_fractionBudget
    · exact h top (by simp)
    · apply ih
      intro b hb
      exact h b (by simp [hb])

/-- Layering a mixed top agrees with mixing the two layered alternatives. -/
theorem layerBsdf_mix_top {Sample : Type} (a b base : Bsdf Sample)
    (weight : Sample → ℝ) :
    layerBsdf (mixBsdf a b weight) base =
      mixBsdf (layerBsdf a base) (layerBsdf b base) weight := by
  ext q i <;> simp [layerBsdf, mixBsdf, spectrumAdd, spectrumMul, spectrumScale] <;> ring

/-- Layering over a mixed base agrees with mixing the two layered alternatives. -/
theorem layerBsdf_mix_base {Sample : Type} (top a b : Bsdf Sample)
    (weight : Sample → ℝ) :
    layerBsdf top (mixBsdf a b weight) =
      mixBsdf (layerBsdf top a) (layerBsdf top b) weight := by
  ext q i <;> simp [layerBsdf, mixBsdf, spectrumAdd, spectrumMul, spectrumScale] <;> ring

theorem dielectricFresnel_totalInternalReflection (eta cosine : ℝ)
    (h : eta ^ 2 + cosine ^ 2 < 1) : dielectricFresnel eta cosine = 1 := by
  simp [dielectricFresnel, h]

end MtlxSpec
