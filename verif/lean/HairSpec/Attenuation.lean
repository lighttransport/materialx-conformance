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

end HairSpec
