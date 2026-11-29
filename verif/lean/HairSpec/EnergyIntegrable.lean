import HairSpec.IntegrableWeight

/-!
# Integrability of the concrete four-lobe energy density

The physical energy variants now only need `Integrable hairEnergyDensity …`.
This additive module proves it from the continuity of each factor on its
restricted angular interval and Fubini (`Integrable.mul_prod`), so the last
analytic hypothesis is discharged. No axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

theorem hairEnergyDensity_integrable (q : HairSample) (i : Fin 3)
    (_hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (_hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (_hTint1 : ∀ p : Lobe, q.tint p i ≤ 1) :
    Integrable (hairEnergyDensity q i) (longitudinalMeasure.prod azimuthMeasure) := by
  have hF0 : 0 ≤ hairSampleF q := hairSampleF_nonneg q hCos
  have hF1 : hairSampleF q ≤ 1 := hairSampleF_le_one q hEta hCos
  have hT0 : 0 ≤ hairSampleT q i := hairSampleT_nonneg q i
  have hDen : 0 < 1 - hairSampleF q * hairSampleT q i :=
    hairSample_den_pos q i hEta hCos hSigma hGamma hTheta
  have hAz : Integrable
      (fun x : ℝ => hairLogistic x (hairLogisticScale q.s) / hairLogisticTrim q.s)
      azimuthMeasure := by
    unfold azimuthMeasure
    exact (continuous_hairLogisticNormalized q.s hs).integrableOn_Ioc
  have hOneLobe : ∀ p : Lobe, Integrable
      (fun z : ℝ × ℝ =>
        (q.tint p i * hairAttenuation p (hairSampleF q) (hairSampleT q i)) *
          hairLongitudinalDensity q p z.1 *
          (hairLogistic z.2 (hairLogisticScale q.s) / hairLogisticTrim q.s))
      (longitudinalMeasure.prod azimuthMeasure) := by
    intro p
    have hLong : Integrable (hairLongitudinalDensity q p) longitudinalMeasure := by
      unfold longitudinalMeasure
      exact (continuous_hairLongitudinalDensity q p).integrableOn_Ioc
    have hLongC : Integrable
        (fun θ : ℝ => (q.tint p i * hairAttenuation p (hairSampleF q) (hairSampleT q i)) *
          hairLongitudinalDensity q p θ) longitudinalMeasure :=
      hLong.const_mul _
    exact hLongC.mul_prod hAz
  unfold hairEnergyDensity
  simp only [lobes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h0 : Integrable (fun _ : ℝ × ℝ => (0 : ℝ))
      (longitudinalMeasure.prod azimuthMeasure) := integrable_zero (ℝ × ℝ) ℝ (longitudinalMeasure.prod azimuthMeasure)
  exact (hOneLobe .R).add ((hOneLobe .TT).add
    ((hOneLobe .TRT).add ((hOneLobe .TRRT).add h0)))

/-- Weighted energy bound with no analytic hypotheses beyond physical inputs. -/
theorem hairConcreteWeightedEnergy_le_one_physical (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1) :
    (∫ z : ℝ × ℝ, cos z.1 * hairEnergyDensity q i z
      ∂(longitudinalMeasure.prod azimuthMeasure)) ≤ 1 := by
  exact hairConcreteWeightedEnergy_le_one_of_physical_integrable q i hv hs hEta hCos
    hSigma hGamma hTheta hTint0 hTint1
    (hairEnergyDensity_integrable q i hv hs hEta hCos hSigma hGamma hTheta hTint0 hTint1)

/-- Physical-measure energy bound with no analytic hypotheses beyond physical inputs. -/
theorem hairConcreteBCSDFEnergy_le_one_physical (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1) :
    (∫ z, hairEnergyDensity q i z ∂hairBCSDFMeasure) ≤ 1 := by
  exact hairConcreteBCSDFEnergy_le_one_of_physical_integrable q i hv hs hEta hCos
    hSigma hGamma hTheta hTint0 hTint1
    (hairEnergyDensity_integrable q i hv hs hEta hCos hSigma hGamma hTheta hTint0 hTint1)

end HairSpec
