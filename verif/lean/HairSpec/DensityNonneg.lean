import HairSpec.PhysicalEnergyNoDen

/-!
# Nonnegativity of the concrete hair energy densities

The physical energy variants in `PhysicalEnergyNoDen.lean` still take the
pointwise nonnegativity of `hairEnergyDensity` as a hypothesis. This additive
module proves it from physical inputs (positive lobe variances, IOR, absorption
and crossing cosines), so that hypothesis is also discharged. No axioms, no
`sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

/-- The normalized longitudinal density (with the solid-angle Jacobian) is
nonnegative everywhere, for any exitant angle. -/
theorem hairLongitudinalDensity_nonneg (q : HairSample) (p : Lobe) (theta : ℝ)
    (hv : 0 < hairSampleV q p) : 0 ≤ hairLongitudinalDensity q p theta := by
  unfold hairLongitudinalDensity
  exact mul_nonneg (hairMp_nonneg _ _ _ _ _ hv) (le_max_left 0 (cos theta))

/-- The trimmed logistic azimuth factor is nonnegative. -/
theorem hairAzimuthFactor_nonneg (x s : ℝ) (hs : 0 < s) :
    0 ≤ hairLogistic x (hairLogisticScale s) / hairLogisticTrim s := by
  exact div_nonneg (hairLogistic_nonneg x (hairLogisticScale s) (hairLogisticScale_pos s hs))
    (le_of_lt (hairLogisticTrim_pos s hs))

/-- The summand of the concrete energy density is nonnegative at every
direction under physical inputs. -/
theorem hairEnergyDensity_nonneg (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) :
    ∀ z, 0 ≤ hairEnergyDensity q i z := by
  intro z
  unfold hairEnergyDensity
  apply List.sum_nonneg
  intro val hval
  rcases List.mem_map.mp hval with ⟨p, hp, rfl⟩
  have hF0 : 0 ≤ hairSampleF q := hairSampleF_nonneg q hCos
  have hF1 : hairSampleF q ≤ 1 := hairSampleF_le_one q hEta hCos
  have hT0 : 0 ≤ hairSampleT q i := hairSampleT_nonneg q i
  have hDen : 0 < 1 - hairSampleF q * hairSampleT q i :=
    hairSample_den_pos q i hEta hCos hSigma hGamma hTheta
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (hTint0 p) (hairAttenuation_nonneg p _ _ hF0 hF1 hT0 hDen))
      (hairLongitudinalDensity_nonneg q p z.1 (hv p)))
    (hairAzimuthFactor_nonneg z.2 q.s hs)

/-- Weighted energy bound with pointwise nonnegativity discharged too. -/
theorem hairConcreteWeightedEnergy_le_one_of_physical_nonneg (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1)
    (hf : Integrable (hairEnergyDensity q i) (longitudinalMeasure.prod azimuthMeasure))
    (hfw : Integrable (fun z => cos z.1 * hairEnergyDensity q i z)
      (longitudinalMeasure.prod azimuthMeasure)) :
    (∫ z : ℝ × ℝ, cos z.1 * hairEnergyDensity q i z
      ∂(longitudinalMeasure.prod azimuthMeasure)) ≤ 1 := by
  exact hairConcreteWeightedEnergy_le_one_of_physical q i hv hs hEta hCos
    hSigma hGamma hTheta hTint0 hTint1 hf
    (hairEnergyDensity_nonneg q i hv hs hEta hCos hSigma hGamma hTheta hTint0) hfw

end HairSpec
