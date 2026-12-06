import HairSpec.ConcreteEnergy

/-!
# Physical-domain conditions used by the standalone renderer

The CUDA/HIP and Vulkan hair kernels divide by `1 − F·T` for the TRRT+ lobe.
This module discharges that denominator condition from physical inputs
(`η ≥ 1`, positive absorption, positive crossing cosines), so it is no longer
an independent hypothesis.  All proofs reuse the existing `Fresnel` and
`Attenuation` theorems; no new axioms, no `sorry`.
-/


namespace HairSpec

open Real
open MtlxSpec

/-- Beer-Lambert transmittance is strictly below one when the absorption and
both crossing cosines are strictly positive. -/
theorem hairTransmittance_lt_one (sigma : MtlxSpec.Spectrum) (cosGammaT cosThetaT : ℝ)
    (i : Fin 3) (hSigma : 0 < sigma i) (hGamma : 0 < cosGammaT)
    (hTheta : 0 < cosThetaT) :
    hairTransmittance sigma cosGammaT cosThetaT i < 1 := by
  unfold hairTransmittance beerLambertAbsorption
  rw [Real.exp_lt_one_iff]
  have hdist : 0 < 2 * cosGammaT / cosThetaT := by positivity
  nlinarith

/-- The Fresnel/transmittance product is strictly below one under the same
physical conditions, even at total internal reflection where `F = 1`. -/
theorem hairFresnel_mul_transmittance_lt_one (eta : ℝ) (sigma : MtlxSpec.Spectrum)
    (cosThetaO cosGammaO cosGammaT cosThetaT : ℝ) (i : Fin 3)
    (hEta : 1 ≤ eta) (hCos : 0 ≤ cosThetaO * cosGammaO)
    (hSigma : 0 < sigma i) (hGamma : 0 < cosGammaT)
    (hTheta : 0 < cosThetaT) :
    hairFresnel eta cosThetaO cosGammaO *
        hairTransmittance sigma cosGammaT cosThetaT i < 1 := by
  have hF0 : 0 ≤ hairFresnel eta cosThetaO cosGammaO :=
    hairFresnel_nonneg eta cosThetaO cosGammaO hCos
  have hF1 : hairFresnel eta cosThetaO cosGammaO ≤ 1 :=
    hairFresnel_le_one eta cosThetaO cosGammaO hEta hCos
  have hT0 : 0 ≤ hairTransmittance sigma cosGammaT cosThetaT i :=
    hairTransmittance_nonneg sigma cosGammaT cosThetaT i
  have hT1 : hairTransmittance sigma cosGammaT cosThetaT i < 1 :=
    hairTransmittance_lt_one sigma cosGammaT cosThetaT i hSigma hGamma hTheta
  have hmul : hairFresnel eta cosThetaO cosGammaO *
        hairTransmittance sigma cosGammaT cosThetaT i ≤
      hairTransmittance sigma cosGammaT cosThetaT i := by
    nlinarith [mul_le_mul_of_nonneg_right hF1 hT0]
  linarith

/-- The TRRT+ denominator is positive at the sample's fiber geometry. -/
theorem hairSample_den_pos (q : HairSample) (i : Fin 3)
    (hEta : 1 ≤ q.eta) (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT) :
    0 < 1 - hairSampleF q * hairSampleT q i := by
  unfold hairSampleF hairSampleT
  have h := hairFresnel_mul_transmittance_lt_one q.eta q.absorption
    (cos q.thetaO) (cos q.gammaO) (cos q.gammaT) (cos q.thetaT) i
    hEta hCos hSigma hGamma hTheta
  linarith

/-- The four-lobe energy bound without a separate denominator hypothesis:
physically positive absorption/cosines discharge it. -/
theorem hairConcreteEnergy_le_one_of_physical (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1) :
    (∫ z : ℝ × ℝ,
      (lobes.map (fun p => q.tint p i * hairAttenuation p (hairSampleF q) (hairSampleT q i) *
        (hairLongitudinalDensity q p) z.1 *
        (hairLogistic z.2 (hairLogisticScale q.s) / hairLogisticTrim q.s))).sum
        ∂(longitudinalMeasure.prod azimuthMeasure)) ≤ 1 := by
  exact hairConcreteEnergy_le_one q i hv hs hEta hCos hSigma.le hGamma.le hTheta
    (hairSample_den_pos q i hEta hCos hSigma hGamma hTheta) hTint0 hTint1

end HairSpec
