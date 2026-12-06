import HairSpec.MeasureConnection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact BCSDF measure with the cosθ Jacobian

`MeasureConnection.lean` bounds the cos-weighted product integral directly.
This module defines the corresponding physical measure

    hairBCSDFMeasure = (longitudinalMeasure × azimuthMeasure).withDensity
                         (ENNReal.ofReal (max 0 (cos θ)))

and proves that integrating against it is exactly the `max 0 (cos θ)`-weighted
product integral. On the longitudinal support `cos θ ≥ 0`, so this is the
textbook `cos θ` Jacobian; the `max` can be dropped a.e., and the resulting
measure has total mass `4π`, the area of the unit sphere. No axioms, no
`sorry`.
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

/-- On the support the physical density is exactly `cos θ`; this rewrites the
measure as an ordinary `cos θ` density. -/
theorem hairBCSDFMeasure_eq_withDensity_cos :
    hairBCSDFMeasure = (longitudinalMeasure.prod azimuthMeasure).withDensity
      (fun z : ℝ × ℝ => ENNReal.ofReal (cos z.1)) := by
  unfold hairBCSDFMeasure
  apply withDensity_congr_ae
  filter_upwards [ae_max_zero_cos_eq] with z hz
  rw [hz]
  rfl

/-- The physical hair measure has total mass `4π`, the area of the unit sphere:
`2` from `∫ cos θ` over the longitudinal range times `2π` from the azimuth
range. This is a geometric check on the `cos θ` Jacobian. -/
theorem hairBCSDFMeasure_univ :
    hairBCSDFMeasure Set.univ = ENNReal.ofReal (4 * π) := by
  conv_lhs => rw [hairBCSDFMeasure_eq_withDensity_cos]
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  have hcos_int : Integrable (fun θ : ℝ => cos θ) longitudinalMeasure := by
    unfold longitudinalMeasure
    exact Real.continuous_cos.integrableOn_Ioc
  have hone_int : Integrable (fun _ : ℝ => (1 : ℝ)) azimuthMeasure := by
    unfold azimuthMeasure
    exact continuous_const.integrableOn_Ioc
  have hInt : Integrable (fun z : ℝ × ℝ => cos z.1)
      (longitudinalMeasure.prod azimuthMeasure) := by
    have h := Integrable.mul_prod (μ := longitudinalMeasure) (ν := azimuthMeasure)
      (f := fun θ : ℝ => cos θ) (g := fun _ : ℝ => (1 : ℝ)) hcos_int hone_int
    simpa only [mul_one] using h
  have hnn : ∀ᵐ z ∂(longitudinalMeasure.prod azimuthMeasure), 0 ≤ cos z.1 := by
    rw [Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => 0 ≤ cos z.1)
      (measurableSet_le measurable_const (Real.measurable_cos.comp measurable_fst))]
    filter_upwards [ae_cos_nonneg_longitudinal] with x hx
    exact Filter.Eventually.of_forall (fun _ => hx)
  have hconv := ofReal_integral_eq_lintegral_ofReal
    (μ := longitudinalMeasure.prod azimuthMeasure)
    (f := fun z : ℝ × ℝ => cos z.1) hInt hnn
  rw [← hconv]
  congr 1
  have hprod : (∫ z, cos z.1 ∂(longitudinalMeasure.prod azimuthMeasure)) =
      (∫ θ, cos θ ∂longitudinalMeasure) * (∫ _ : ℝ, (1 : ℝ) ∂azimuthMeasure) := by
    simpa using integral_prod_mul (μ := longitudinalMeasure) (ν := azimuthMeasure)
      (fun θ : ℝ => cos θ) (fun _ : ℝ => (1 : ℝ))
  rw [hprod]
  have hcos : (∫ θ, cos θ ∂longitudinalMeasure) = 2 := by
    unfold longitudinalMeasure
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2)]
    rw [integral_cos, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have haz : (∫ _ : ℝ, (1 : ℝ) ∂azimuthMeasure) = 2 * π := by
    unfold azimuthMeasure
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
    rw [intervalIntegral.integral_const]
    simp
    ring
  rw [hcos, haz]
  ring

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
    hairConcreteEnergy_le_one q i (fun p => (hLong p).vpos) hs hEta hCos hSigma hGamma hTheta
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
    hairConcreteEnergy_le_one q i (fun p => (hLong p).vpos) hs hEta hCos hSigma hGamma hTheta
      hDen hTint0 hTint1

end HairSpec
