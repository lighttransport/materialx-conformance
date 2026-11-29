import HairSpec.PhysicalMeasure
import HairSpec.RendererDomain

/-!
# Physical energy bounds without a standalone denominator hypothesis

Additive variants of the weighted and physical (cosθ-Jacobian) four-lobe
energy bounds that discharge `1 − F·T > 0` from physical inputs via
`HairSpec/RendererDomain.lean`.  No existing declaration is modified; no
axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

/-- Cos-weighted product energy from physical inputs alone. -/
theorem hairConcreteWeightedEnergy_le_one_of_physical (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1)
    (hf : Integrable (hairEnergyDensity q i) (longitudinalMeasure.prod azimuthMeasure))
    (hf0 : ∀ z, 0 ≤ hairEnergyDensity q i z)
    (hfw : Integrable (fun z => cos z.1 * hairEnergyDensity q i z)
      (longitudinalMeasure.prod azimuthMeasure)) :
    (∫ z : ℝ × ℝ, cos z.1 * hairEnergyDensity q i z
      ∂(longitudinalMeasure.prod azimuthMeasure)) ≤ 1 := by
  apply hairWeightedEnergy_le_one longitudinalMeasure azimuthMeasure
    (hairEnergyDensity q i) hf hf0 hfw
  simpa [hairEnergyDensity] using
    hairConcreteEnergy_le_one_of_physical q i hv hs hEta hCos hSigma hGamma
      hTheta hTint0 hTint1

/-- Energy bound on the physical `hairBCSDFMeasure` from physical inputs alone. -/
theorem hairConcreteBCSDFEnergy_le_one_of_physical (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1)
    (hf : Integrable (hairEnergyDensity q i) (longitudinalMeasure.prod azimuthMeasure))
    (hf0 : ∀ z, 0 ≤ hairEnergyDensity q i z)
    (hfw : Integrable (fun z => (max 0 (cos z.1)) * hairEnergyDensity q i z)
      (longitudinalMeasure.prod azimuthMeasure)) :
    (∫ z, hairEnergyDensity q i z ∂hairBCSDFMeasure) ≤ 1 := by
  apply integral_hairBCSDFMeasure_le_of_bound (hairEnergyDensity q i) hf hf0 hfw
  simpa [hairEnergyDensity] using
    hairConcreteEnergy_le_one_of_physical q i hv hs hEta hCos hSigma hGamma
      hTheta hTint0 hTint1

end HairSpec
