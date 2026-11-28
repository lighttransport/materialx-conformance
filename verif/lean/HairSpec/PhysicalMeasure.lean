import HairSpec.MeasureConnection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Exact BCSDF measure with the cosθ Jacobian

`MeasureConnection.lean` bounds the cos-weighted product integral directly.
This module defines the corresponding physical measure

    hairBCSDFMeasure = (longitudinalMeasure × azimuthMeasure).withDensity
                         (ENNReal.ofReal (max 0 (cos θ)))

and proves that integrating against it is exactly the `max 0 (cos θ)`-weighted
product integral. On the longitudinal support `cos θ ≥ 0`, so this is the
textbook `cos θ` Jacobian. No axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

/-- The physical hair direction measure: product angular measure weighted by
the nonnegative longitudinal cosine. -/
noncomputable def hairBCSDFMeasure : Measure (ℝ × ℝ) :=
  (longitudinalMeasure.prod azimuthMeasure).withDensity
    (fun z => Real.toNNReal (max 0 (cos z.1)))

theorem measurable_hairBCSDFDensity :
    Measurable (fun z : ℝ × ℝ => Real.toNNReal (max 0 (cos z.1))) := by
  exact (measurable_const.max (Real.measurable_cos.comp measurable_fst)).real_toNNReal

/-- Integration against the physical measure is the `max 0 (cos θ)`-weighted
product integral. -/
theorem integral_hairBCSDFMeasure (g : ℝ × ℝ → ℝ) :
    (∫ z, g z ∂hairBCSDFMeasure) =
      ∫ z, (max 0 (cos z.1)) • g z
        ∂(longitudinalMeasure.prod azimuthMeasure) := by
  unfold hairBCSDFMeasure
  rw [integral_withDensity_eq_integral_smul
    (μ := longitudinalMeasure.prod azimuthMeasure)
    (f := fun z : ℝ × ℝ => Real.toNNReal (max 0 (cos z.1)))
    (g := g) measurable_hairBCSDFDensity]
  congr 1 with x
  change ((max 0 (cos x.1)).toNNReal : ℝ) * g x = (max 0 (cos x.1)) * g x
  rw [Real.coe_toNNReal']
  have hmax : max (max 0 (cos x.1)) 0 = max 0 (cos x.1) :=
    max_eq_left (le_max_left 0 (cos x.1))
  rw [hmax]

/-- On the longitudinal support `(-π/2, π/2]` the cosine is nonnegative. -/
theorem ae_cos_nonneg_longitudinal : ∀ᵐ θ ∂longitudinalMeasure, 0 ≤ cos θ := by
  unfold longitudinalMeasure
  exact ae_restrict_of_forall_mem measurableSet_Ioc
    (fun θ hθ => cos_nonneg_of_mem_Icc ⟨le_of_lt hθ.1, hθ.2⟩)

/-- Almost everywhere the `max 0` truncation in the physical density is
redundant: on the longitudinal support the cosine is already nonnegative. -/
theorem ae_max_zero_cos_eq :
    (fun z : ℝ × ℝ => max 0 (cos z.1)) =ᵐ[longitudinalMeasure.prod azimuthMeasure]
      fun z => cos z.1 := by
  rw [Filter.EventuallyEq, MeasureTheory.Measure.ae_prod_iff_ae_ae]
  · filter_upwards [ae_cos_nonneg_longitudinal] with θ hθ
    exact Filter.Eventually.of_forall (fun _ => max_eq_right hθ)
  · exact measurableSet_eq_fun
      (measurable_const.max (Real.measurable_cos.comp measurable_fst))
      (Real.measurable_cos.comp measurable_fst)

/-- With the redundant truncation removed, integration against the physical
measure is exactly the `cos θ`-weighted product integral. -/
theorem integral_hairBCSDFMeasure_cos (g : ℝ × ℝ → ℝ) :
    (∫ z, g z ∂hairBCSDFMeasure) =
      ∫ z, cos z.1 • g z ∂(longitudinalMeasure.prod azimuthMeasure) := by
  rw [integral_hairBCSDFMeasure]
  refine integral_congr_ae ?_
  filter_upwards [ae_max_zero_cos_eq] with z hz
  rw [hz]

/-- A product-domain energy bound transfers to the physical measure because the
`cos θ` density lies in `[0, 1]`. -/
theorem integral_hairBCSDFMeasure_le_of_bound (f : ℝ × ℝ → ℝ)
    (hf : Integrable f (longitudinalMeasure.prod azimuthMeasure))
    (hf0 : ∀ z, 0 ≤ f z)
    (hfw : Integrable (fun z => (max 0 (cos z.1)) * f z)
      (longitudinalMeasure.prod azimuthMeasure))
    (hBound : (∫ z, f z ∂(longitudinalMeasure.prod azimuthMeasure)) ≤ 1) :
    (∫ z, f z ∂hairBCSDFMeasure) ≤ 1 := by
  rw [integral_hairBCSDFMeasure]
  have hmono :
      (∫ z, (max 0 (cos z.1)) • f z ∂(longitudinalMeasure.prod azimuthMeasure)) ≤
        ∫ z, f z ∂(longitudinalMeasure.prod azimuthMeasure) := by
    apply integral_mono hfw hf
    intro z
    have hmax : max 0 (cos z.1) ≤ 1 :=
      max_le (by norm_num) (Real.cos_le_one _)
    simpa [smul_eq_mul] using mul_le_mul_of_nonneg_right hmax (hf0 z)
  exact hmono.trans hBound

/-- The concrete four-lobe energy is at most one under the physical measure. -/
theorem hairConcreteBCSDFEnergy_le_one (q : HairSample) (i : Fin 3)
    (hLong : ∀ p : Lobe, HairLongitudinalNormalized q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 ≤ q.absorption i) (hGamma : 0 ≤ cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hDen : 0 < 1 - hairSampleF q * hairSampleT q i)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1)
    (hf : Integrable (hairEnergyDensity q i)
      (longitudinalMeasure.prod azimuthMeasure))
    (hf0 : ∀ z, 0 ≤ hairEnergyDensity q i z)
    (hfw : Integrable (fun z => (max 0 (cos z.1)) * hairEnergyDensity q i z)
      (longitudinalMeasure.prod azimuthMeasure)) :
    (∫ z, hairEnergyDensity q i z ∂hairBCSDFMeasure) ≤ 1 := by
  apply integral_hairBCSDFMeasure_le_of_bound (hairEnergyDensity q i) hf hf0 hfw
  simpa [hairEnergyDensity] using
    hairConcreteEnergy_le_one q i hLong hs hEta hCos hSigma hGamma hTheta
      hDen hTint0 hTint1

/-- A product-domain energy bound transfers to the physical measure using only
`cos θ ≤ 1`, with the `max` eliminated by `ae_max_zero_cos_eq`. -/
theorem integral_hairBCSDFMeasure_le_of_cos_bound (f : ℝ × ℝ → ℝ)
    (hf : Integrable f (longitudinalMeasure.prod azimuthMeasure))
    (hf0 : ∀ z, 0 ≤ f z)
    (hfw : Integrable (fun z => cos z.1 * f z)
      (longitudinalMeasure.prod azimuthMeasure))
    (hBound : (∫ z, f z ∂(longitudinalMeasure.prod azimuthMeasure)) ≤ 1) :
    (∫ z, f z ∂hairBCSDFMeasure) ≤ 1 := by
  rw [integral_hairBCSDFMeasure_cos]
  have hmono :
      (∫ z, cos z.1 • f z ∂(longitudinalMeasure.prod azimuthMeasure)) ≤
        ∫ z, f z ∂(longitudinalMeasure.prod azimuthMeasure) := by
    apply integral_mono hfw hf
    intro z
    simpa [smul_eq_mul] using
      mul_le_of_le_one_left (hf0 z) (Real.cos_le_one z.1)
  exact hmono.trans hBound

/-- The concrete four-lobe energy bound with the `max`-free physical measure. -/
theorem hairConcreteBCSDFEnergy_le_one_cos (q : HairSample) (i : Fin 3)
    (hLong : ∀ p : Lobe, HairLongitudinalNormalized q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 ≤ q.absorption i) (hGamma : 0 ≤ cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hDen : 0 < 1 - hairSampleF q * hairSampleT q i)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1)
    (hf : Integrable (hairEnergyDensity q i)
      (longitudinalMeasure.prod azimuthMeasure))
    (hf0 : ∀ z, 0 ≤ hairEnergyDensity q i z)
    (hfw : Integrable (fun z => cos z.1 * hairEnergyDensity q i z)
      (longitudinalMeasure.prod azimuthMeasure)) :
    (∫ z, hairEnergyDensity q i z ∂hairBCSDFMeasure) ≤ 1 := by
  apply integral_hairBCSDFMeasure_le_of_cos_bound (hairEnergyDensity q i) hf hf0 hfw
  simpa [hairEnergyDensity] using
    hairConcreteEnergy_le_one q i hLong hs hEta hCos hSigma hGamma hTheta
      hDen hTint0 hTint1

end HairSpec
