import HairSpec.DensityNonneg

/-!
# Cosine weights preserve integrability

`|cos θ| ≤ 1` and `0 ≤ max 0 (cos θ) ≤ 1`, so multiplying an integrable
product-domain density by either solid-angle factor preserves integrability.
This discharges the `hfw` hypotheses of the physical energy variants.
Additive module; no axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

/-- Multiplying by `cos θ` preserves integrability on the product domain. -/
theorem integrable_cos_mul_of_integrable {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (longitudinalMeasure.prod azimuthMeasure)) :
    Integrable (fun z => cos z.1 * f z) (longitudinalMeasure.prod azimuthMeasure) := by
  refine (hf.norm).mono' ?_ ?_
  · have hc : AEStronglyMeasurable (fun z : ℝ × ℝ => cos z.1)
        (longitudinalMeasure.prod azimuthMeasure) :=
      (Real.continuous_cos.comp continuous_fst).aestronglyMeasurable
    exact hc.mul hf.aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one z.1)

/-- Multiplying by `max 0 (cos θ)` preserves integrability on the product domain. -/
theorem integrable_max_cos_mul_of_integrable {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (longitudinalMeasure.prod azimuthMeasure)) :
    Integrable (fun z => max 0 (cos z.1) * f z)
      (longitudinalMeasure.prod azimuthMeasure) := by
  refine (hf.norm).mono' ?_ ?_
  · have hc : AEStronglyMeasurable (fun z : ℝ × ℝ => max 0 (cos z.1))
        (longitudinalMeasure.prod azimuthMeasure) :=
      ((continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ)).max
        (Real.continuous_cos.comp continuous_fst)).aestronglyMeasurable
    exact hc.mul hf.aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs]
    have h0 : 0 ≤ max 0 (cos z.1) := le_max_left _ _
    have h1 : max 0 (cos z.1) ≤ 1 := max_le (by norm_num) (cos_le_one z.1)
    rw [abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- Weighted energy bound needing only the integrability of the density. -/
theorem hairConcreteWeightedEnergy_le_one_of_physical_integrable
    (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1)
    (hf : Integrable (hairEnergyDensity q i) (longitudinalMeasure.prod azimuthMeasure)) :
    (∫ z : ℝ × ℝ, cos z.1 * hairEnergyDensity q i z
      ∂(longitudinalMeasure.prod azimuthMeasure)) ≤ 1 := by
  exact hairConcreteWeightedEnergy_le_one_of_physical_nonneg q i hv hs hEta hCos
    hSigma hGamma hTheta hTint0 hTint1 hf
    (integrable_cos_mul_of_integrable hf)

/-- Physical-measure energy bound needing only the integrability of the density. -/
theorem hairConcreteBCSDFEnergy_le_one_of_physical_integrable
    (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1)
    (hf : Integrable (hairEnergyDensity q i) (longitudinalMeasure.prod azimuthMeasure)) :
    (∫ z, hairEnergyDensity q i z ∂hairBCSDFMeasure) ≤ 1 := by
  exact hairConcreteBCSDFEnergy_le_one_of_physical q i hv hs hEta hCos
    hSigma hGamma hTheta hTint0 hTint1 hf
    (hairEnergyDensity_nonneg q i hv hs hEta hCos hSigma hGamma hTheta hTint0)
    (integrable_max_cos_mul_of_integrable hf)

end HairSpec
