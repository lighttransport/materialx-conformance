import HairSpec.Energy
import HairSpec.Wrap
import HairSpec.I0AdditionTheta

/-!
# Concrete product measures for the hair energy theorem

This module instantiates the abstract `UnitLobe` factors with the actual
azimuthal and longitudinal hair densities.  The wrapped azimuthal factor is
normalized by `hairNpWrapped_integral`; the longitudinal factor is normalized
by the Bessel addition identity (`HairSpec/I0Addition.lean`,
`HairSpec/I0AdditionTheta.lean`): `hairLongitudinalDensity` carries the
`max 0 (cos θ)` solid-angle Jacobian, and `hairLongitudinalDensity_integral_one`
proves it integrates to one, closing `HAIR-GAP-001`.  No `MtlxSpec` edits, no
axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

/-- Longitudinal angles live on `(-π/2, π/2]`; azimuth on `(-π, π]`. -/
noncomputable def longitudinalMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (-(π / 2)) (π / 2))

noncomputable def azimuthMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (-π) π)

instance : SFinite longitudinalMeasure := by
  unfold longitudinalMeasure
  infer_instance

instance : SFinite azimuthMeasure := by
  unfold azimuthMeasure
  infer_instance

/-- Continuity of the normalized logistic on the real line. -/
theorem continuous_hairLogisticNormalized (s : ℝ) (hs : 0 < s) :
    Continuous (fun x : ℝ => hairLogistic x (hairLogisticScale s) / hairLogisticTrim s) := by
  have hnum : Continuous (fun x : ℝ => exp (-x / hairLogisticScale s)) := by fun_prop
  have hden : Continuous (fun x : ℝ =>
      hairLogisticScale s * (1 + exp (-x / hairLogisticScale s)) ^ 2) := by fun_prop
  have hlog : Continuous (fun x : ℝ => hairLogistic x (hairLogisticScale s)) := by
    unfold hairLogistic
    exact hnum.div hden (by
      intro x
      have hsp : 0 < hairLogisticScale s := hairLogisticScale_pos s hs
      positivity)
  exact hlog.div_const _

/-- The wrapped azimuthal lobe as a unit-density factor. -/
noncomputable def hairAzimuthUnit (s : ℝ) (hs : 0 < s) : UnitLobe azimuthMeasure where
  f := fun x => hairLogistic x (hairLogisticScale s) / hairLogisticTrim s
  integrable := by
    exact (continuous_hairLogisticNormalized s hs).integrableOn_Ioc
  nonneg := by
    intro x
    exact div_nonneg (hairLogistic_nonneg _ _ (hairLogisticScale_pos s hs))
      (le_of_lt (hairLogisticTrim_pos s hs))
  integral_one := by
    change (∫ x in Set.Ioc (-π) π,
      hairLogistic x (hairLogisticScale s) / hairLogisticTrim s ∂volume) = 1
    rw [← intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos])]
    rw [intervalIntegral.integral_div]
    rw [hairLogistic_integral π (hairLogisticScale s) (hairLogisticScale_pos s hs)]
    have hne : hairLogisticTrim s ≠ 0 := ne_of_gt (hairLogisticTrim_pos s hs)
    field_simp [hne]
    rfl

/-- The longitudinal density of one lobe as a function of the exitant
inclination, including the `max 0 (cos θ)` solid-angle Jacobian so that it is a
unit density on `longitudinalMeasure`.  On `(-π/2, π/2]` the `max` is exactly
`cos θ`. -/
noncomputable def hairLongitudinalDensity (q : HairSample) (p : Lobe) (thetaO : ℝ) : ℝ :=
  hairMp (hairSampleV q p)
    (sin (hairSampleThetaI q p)) (cos (hairSampleThetaI q p))
    (sin thetaO) (cos thetaO) * max 0 (cos thetaO)

theorem continuous_hairLongitudinalDensity (q : HairSample) (p : Lobe) :
    Continuous (hairLongitudinalDensity q p) := by
  unfold hairLongitudinalDensity hairMp
  apply Continuous.mul
  · apply Continuous.div_const
    apply Continuous.mul
    · fun_prop
    · exact continuous_hairBesselI0.comp (by fun_prop)
  · exact continuous_const.max Real.continuous_cos

set_option maxHeartbeats 2000000 in
theorem hairLongitudinalDensity_integral_one (q : HairSample) (p : Lobe)
    (hv : 0 < hairSampleV q p) :
    ∫ theta, hairLongitudinalDensity q p theta ∂longitudinalMeasure = 1 := by
  set v := hairSampleV q p with hvdef
  set si := sin (hairSampleThetaI q p) with hsidef
  set ci := cos (hairSampleThetaI q p) with hcidef
  have hsq : si ^ 2 + ci ^ 2 = 1 := by
    rw [hsidef, hcidef, Real.sin_sq_add_cos_sq]
  have hvne : v ≠ 0 := hv.ne'
  have hden : 2 * v * sinh (1 / v) ≠ 0 := by
    have h1 : 0 < sinh (1 / v) := Real.sinh_pos_iff.mpr (by positivity)
    positivity
  have hmeasure : (∫ theta, hairLongitudinalDensity q p theta ∂longitudinalMeasure) =
      ∫ theta in (-(π / 2))..(π / 2), hairLongitudinalDensity q p theta := by
    unfold longitudinalMeasure
    rw [← intervalIntegral.integral_of_le
      (show -(π / 2) ≤ π / 2 by linarith [Real.pi_pos])]
  rw [hmeasure]
  have hstep : (∫ theta in (-(π / 2))..(π / 2), hairLongitudinalDensity q p theta) =
      (1 / (2 * v * sinh (1 / v))) *
        ∫ theta in (-(π / 2))..(π / 2),
          cos theta * exp (-(si * sin theta) / v) * hairBesselI0 (ci * cos theta / v) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro theta htheta
    have hmem : theta ∈ Set.Icc (-(π / 2)) (π / 2) := by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2)] at htheta
      exact htheta
    have hcos : 0 ≤ cos theta := Real.cos_nonneg_of_mem_Icc hmem
    unfold hairLongitudinalDensity hairMp
    rw [max_eq_right hcos, ← hvdef, ← hsidef, ← hcidef]
    field_simp
  rw [hstep, integral_cos_exp_sin_hairBesselI0 v si ci hv hsq]
  field_simp [hvne]

/-- A proved normalization of a longitudinal lobe, i.e. a unit-density sector
under `longitudinalMeasure`.  It is now produced by `hairLongitudinalNormalized`
from `0 < hairSampleV q p`. -/
structure HairLongitudinalNormalized (q : HairSample) (p : Lobe) where
  vpos : 0 < hairSampleV q p
  integrable : Integrable (hairLongitudinalDensity q p) longitudinalMeasure
  integral_one : ∫ theta, hairLongitudinalDensity q p theta ∂longitudinalMeasure = 1

/-- The longitudinal normalization is now a theorem, not a hypothesis. -/
noncomputable def hairLongitudinalNormalized (q : HairSample) (p : Lobe)
    (hv : 0 < hairSampleV q p) : HairLongitudinalNormalized q p where
  vpos := hv
  integrable := by
    unfold longitudinalMeasure
    exact (continuous_hairLongitudinalDensity q p).integrableOn_Ioc
  integral_one := hairLongitudinalDensity_integral_one q p hv

/-- Turn a proved longitudinal normalization into an abstract unit lobe. -/
noncomputable def hairLongitudinalUnit (q : HairSample) (p : Lobe)
    (h : HairLongitudinalNormalized q p) : UnitLobe longitudinalMeasure where
  f := hairLongitudinalDensity q p
  integrable := h.integrable
  nonneg := by
    intro theta
    unfold hairLongitudinalDensity
    exact mul_nonneg (hairMp_nonneg _ _ _ _ _ h.vpos) (le_max_left 0 _)
  integral_one := h.integral_one

/-- Concrete four-lobe energy bound on `longitudinalMeasure.prod azimuthMeasure`. -/
theorem hairConcreteEnergy_le_one (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 ≤ q.absorption i) (hGamma : 0 ≤ cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hDen : 0 < 1 - hairSampleF q * hairSampleT q i)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1) :
    (∫ z : ℝ × ℝ,
      (lobes.map (fun p => q.tint p i * hairAttenuation p (hairSampleF q) (hairSampleT q i) *
        (hairLongitudinalDensity q p) z.1 *
        (hairLogistic z.2 (hairLogisticScale q.s) / hairLogisticTrim q.s))).sum
        ∂(longitudinalMeasure.prod azimuthMeasure)) ≤ 1 := by
  let m : Lobe → UnitLobe longitudinalMeasure :=
    fun p => hairLongitudinalUnit q p (hairLongitudinalNormalized q p (hv p))
  let n : Lobe → UnitLobe azimuthMeasure := fun _ => hairAzimuthUnit q.s hs
  have hHyp := hairSampleEnergyHypotheses q i hEta hCos hSigma hGamma hTheta
  rcases hHyp with ⟨hF0, hF1, hT0, hT1⟩
  have hEnergy := hairProductEnergy_attenuation longitudinalMeasure azimuthMeasure m n
    (hairSampleF q) (hairSampleT q i) (fun p => q.tint p i)
    hF0 hF1 hT0 hT1 hDen hTint0 hTint1
  simpa [m, n, hairLongitudinalUnit, hairAzimuthUnit, hairLongitudinalDensity] using hEnergy

end HairSpec
