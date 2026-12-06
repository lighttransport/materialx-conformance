import HairSpec.Basic

/-!
# Fresnel/absorption attenuation A_p (MaterialX Chiang hair)

SPEC: PBRSpec L2448-2477.  The dielectric Fresnel and Beer-Lambert pieces are
reused from `MtlxSpec.Bsdf`; this module adds only the four per-bounce
attenuation factors and their energy identity.  No axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MtlxSpec

/-- Fresnel reflectance at the azimuthal incidence angle. SPEC: PBRSpec L2450. -/
noncomputable def hairFresnel (eta cosThetaO cosGammaO : ℝ) : ℝ :=
  dielectricFresnel eta (cosThetaO * cosGammaO)

theorem hairFresnel_totalInternalReflection (eta cosThetaO cosGammaO : ℝ)
    (h : eta ^ 2 + (cosThetaO * cosGammaO) ^ 2 < 1) :
    hairFresnel eta cosThetaO cosGammaO = 1 := by
  unfold hairFresnel
  exact dielectricFresnel_totalInternalReflection eta (cosThetaO * cosGammaO) h

/-- Beer-Lambert transmittance for a single transverse crossing of the fiber.
SPEC: PBRSpec L2452-2457.  Reuses `MtlxSpec.beerLambertAbsorption`. -/
noncomputable def hairTransmittance (sigma : Spectrum)
    (cosGammaT cosThetaT : ℝ) (i : Fin 3) : ℝ :=
  beerLambertAbsorption sigma (2 * cosGammaT / cosThetaT) i

theorem hairTransmittance_nonneg (sigma : Spectrum) (cosGammaT cosThetaT : ℝ)
    (i : Fin 3) : 0 ≤ hairTransmittance sigma cosGammaT cosThetaT i := by
  unfold hairTransmittance
  exact beerLambertAbsorption_nonneg sigma (2 * cosGammaT / cosThetaT) i

theorem hairTransmittance_le_one (sigma : Spectrum) (cosGammaT cosThetaT : ℝ)
    (i : Fin 3) (hSigma : 0 ≤ sigma i) (hGamma : 0 ≤ cosGammaT) (hTheta : 0 < cosThetaT) :
    hairTransmittance sigma cosGammaT cosThetaT i ≤ 1 := by
  unfold hairTransmittance beerLambertAbsorption
  have hDist : 0 ≤ 2 * cosGammaT / cosThetaT := by positivity
  rw [Real.exp_le_one_iff]
  nlinarith

/-- The four per-bounce attenuation factors. SPEC: PBRSpec L2459-2477. -/
noncomputable def hairAttenuation (p : Lobe) (F T : ℝ) : ℝ :=
  match p with
  | .R => F
  | .TT => (1 - F) ^ 2 * T
  | .TRT => (1 - F) ^ 2 * F * T ^ 2
  | .TRRT => (1 - F) ^ 2 * F ^ 2 * T ^ 3 / (1 - F * T)

theorem hairAttenuation_R (F T : ℝ) : hairAttenuation .R F T = F := rfl

theorem hairAttenuation_TT (F T : ℝ) : hairAttenuation .TT F T = (1 - F) ^ 2 * T := rfl

theorem hairAttenuation_TRT (F T : ℝ) : hairAttenuation .TRT F T = (1 - F) ^ 2 * F * T ^ 2 := rfl

theorem hairAttenuation_TRRT (F T : ℝ) :
    hairAttenuation .TRRT F T = (1 - F) ^ 2 * F ^ 2 * T ^ 3 / (1 - F * T) := rfl

theorem hairAttenuation_nonneg (p : Lobe) (F T : ℝ)
    (hF0 : 0 ≤ F) (_hF1 : F ≤ 1) (hT0 : 0 ≤ T) (hDen : 0 < 1 - F * T) :
    0 ≤ hairAttenuation p F T := by
  cases p <;> simp [hairAttenuation]
  · exact hF0
  · positivity
  · positivity
  · positivity

/-- Telescoping of the higher-order bounce series. -/
theorem hairAttenuation_sum (F T : ℝ) (hDen : 1 - F * T ≠ 0) :
    (lobes.map (fun p => hairAttenuation p F T)).sum =
      F + (1 - F) ^ 2 * T / (1 - F * T) := by
  norm_num [lobes, hairAttenuation]
  field_simp [hDen]
  ring

/-- Monotonicity of the TT factor in the crossing transmittance. -/
theorem hairAttenuation_TT_mono_T (F T₁ T₂ : ℝ)
    (_hF0 : 0 ≤ F) (_hF1 : F ≤ 1) (_hT₁0 : 0 ≤ T₁) (hle : T₁ ≤ T₂) :
    hairAttenuation .TT F T₁ ≤ hairAttenuation .TT F T₂ := by
  unfold hairAttenuation
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg (1 - F))

/-- Monotonicity of the TRT factor in the crossing transmittance. -/
theorem hairAttenuation_TRT_mono_T (F T₁ T₂ : ℝ)
    (hF0 : 0 ≤ F) (_hF1 : F ≤ 1) (hT₁0 : 0 ≤ T₁) (hle : T₁ ≤ T₂) :
    hairAttenuation .TRT F T₁ ≤ hairAttenuation .TRT F T₂ := by
  change (1 - F) ^ 2 * F * T₁ ^ 2 ≤ (1 - F) ^ 2 * F * T₂ ^ 2
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hT₁0 hle 2)
    (mul_nonneg (sq_nonneg (1 - F)) hF0)

/-- With unit coverage and a nonzero absorption crossing, the four factors
cannot scatter more than all of the incident energy. -/
theorem hairAttenuation_sum_le_one (F T : ℝ)
    (_hF0 : 0 ≤ F) (hF1 : F ≤ 1) (_hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hDen : 0 < 1 - F * T) :
    (lobes.map (fun p => hairAttenuation p F T)).sum ≤ 1 := by
  rw [hairAttenuation_sum F T (ne_of_gt hDen)]
  have hOneF : 0 ≤ 1 - F := by linarith
  have hEq : F + (1 - F) ^ 2 * T / (1 - F * T) =
      F + (1 - F) * ((1 - F) * T / (1 - F * T)) := by ring
  rw [hEq]
  have hFracLe : (1 - F) * T / (1 - F * T) ≤ 1 := by
    rw [div_le_one hDen]
    nlinarith
  have hTermLe : (1 - F) * ((1 - F) * T / (1 - F * T)) ≤ 1 - F := by
    calc
      (1 - F) * ((1 - F) * T / (1 - F * T)) ≤ (1 - F) * 1 :=
        mul_le_mul_of_nonneg_left hFracLe hOneF
      _ = 1 - F := by ring
  linarith

/-- Monotonicity of the TRRT+ factor in the crossing transmittance, away from
the geometric-series singularity `F*T = 1`. -/
theorem hairAttenuation_TRRT_mono_T (F T₁ T₂ : ℝ)
    (_hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hT₁0 : 0 ≤ T₁) (hle : T₁ ≤ T₂) (hT₂1 : T₂ ≤ 1)
    (hDen₁ : 0 < 1 - F * T₁) (hDen₂ : 0 < 1 - F * T₂) :
    hairAttenuation .TRRT F T₁ ≤ hairAttenuation .TRRT F T₂ := by
  change (1 - F) ^ 2 * F ^ 2 * T₁ ^ 3 / (1 - F * T₁) ≤
    (1 - F) ^ 2 * F ^ 2 * T₂ ^ 3 / (1 - F * T₂)
  have hcoef : 0 ≤ (1 - F) ^ 2 * F ^ 2 := by positivity
  by_cases hcoefZero : (1 - F) ^ 2 * F ^ 2 = 0
  · simp [hcoefZero]
  · apply (div_le_div_iff₀ hDen₁ hDen₂).2
    have hT₂0 : 0 ≤ T₂ := le_trans hT₁0 hle
    have hOneT₂ : 0 ≤ 1 - T₂ := by linarith
    have hsq : 0 ≤ T₂ ^ 2 - T₁ ^ 2 := by nlinarith
    have hbasic : 0 ≤ T₂ ^ 3 - T₁ ^ 3 - T₁ * T₂ * (T₂ ^ 2 - T₁ ^ 2) := by
      rw [show T₂ ^ 3 - T₁ ^ 3 - T₁ * T₂ * (T₂ ^ 2 - T₁ ^ 2) =
        (T₂ - T₁) * ((T₁ ^ 2 + T₁ * T₂) * (1 - T₂) + T₂ ^ 2) by ring]
      positivity
    have hprod : 0 ≤ T₁ * T₂ * (T₂ ^ 2 - T₁ ^ 2) := by positivity
    have hFterm : 0 ≤ (1 - F) * (T₁ * T₂ * (T₂ ^ 2 - T₁ ^ 2)) := by positivity
    have hcore : T₁ ^ 3 * (1 - F * T₂) ≤ T₂ ^ 3 * (1 - F * T₁) := by
      nlinarith
    calc
      (1 - F) ^ 2 * F ^ 2 * T₁ ^ 3 * (1 - F * T₂) =
          ((1 - F) ^ 2 * F ^ 2) * (T₁ ^ 3 * (1 - F * T₂)) := by ring
      _ ≤ ((1 - F) ^ 2 * F ^ 2) * (T₂ ^ 3 * (1 - F * T₁)) :=
        mul_le_mul_of_nonneg_left hcore hcoef
      _ = (1 - F) ^ 2 * F ^ 2 * T₂ ^ 3 * (1 - F * T₁) := by ring

/-- Surface reflection increases with Fresnel reflectance. -/
theorem hairAttenuation_R_mono_F (F₁ F₂ T : ℝ) (hle : F₁ ≤ F₂) :
    hairAttenuation .R F₁ T ≤ hairAttenuation .R F₂ T := by
  simpa [hairAttenuation] using hle

/-- Double transmission decreases with Fresnel reflectance. -/
theorem hairAttenuation_TT_antitone_F (F₁ F₂ T : ℝ)
    (hF₁0 : 0 ≤ F₁) (hF₂1 : F₂ ≤ 1) (hT0 : 0 ≤ T) (hle : F₁ ≤ F₂) :
    hairAttenuation .TT F₂ T ≤ hairAttenuation .TT F₁ T := by
  change (1 - F₂) ^ 2 * T ≤ (1 - F₁) ^ 2 * T
  have hA : 0 ≤ 1 - F₂ := by linarith
  have hB : 1 - F₂ ≤ 1 - F₁ := by linarith
  have hsq : (1 - F₂) ^ 2 ≤ (1 - F₁) ^ 2 := by
    simpa [pow_two] using mul_self_le_mul_self hA hB
  exact mul_le_mul_of_nonneg_right hsq hT0

/-- Each individual attenuation factor is at most one. -/
theorem hairAttenuation_le_one (p : Lobe) (F T : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hDen : 0 < 1 - F * T) :
    hairAttenuation p F T ≤ 1 := by
  have hsum := hairAttenuation_sum_le_one F T hF0 hF1 hT0 hT1 hDen
  have hR := hairAttenuation_nonneg .R F T hF0 hF1 hT0 hDen
  have hTT := hairAttenuation_nonneg .TT F T hF0 hF1 hT0 hDen
  have hTRT := hairAttenuation_nonneg .TRT F T hF0 hF1 hT0 hDen
  have hTRRT := hairAttenuation_nonneg .TRRT F T hF0 hF1 hT0 hDen
  norm_num [lobes] at hsum
  cases p <;> linarith

end HairSpec
