import HairSpec.Energy
import HairSpec.Wrap

/-!
# Concrete product measures for the hair energy theorem

This module instantiates the abstract `UnitLobe` factors with the actual
azimuthal and longitudinal hair densities.  The wrapped azimuthal factor is
normalized by `hairNpWrapped_integral`; the longitudinal factor needs the
`I₀` integral identity, which the spec does not state, so it remains a proved
hypothesis rather than an axiom (`HAIR-GAP-001`).  No `MtlxSpec` edits, no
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
inclination. -/
noncomputable def hairLongitudinalDensity (q : HairSample) (p : Lobe) (thetaO : ℝ) : ℝ :=
  hairMp (hairSampleV q p)
    (sin (hairSampleThetaI q p)) (cos (hairSampleThetaI q p))
    (sin thetaO) (cos thetaO)

/-- A proved normalization hypothesis for a longitudinal lobe.  It replaces the
missing Bessel integral identity in the specification. -/
structure HairLongitudinalNormalized (q : HairSample) (p : Lobe) where
  vpos : 0 < hairSampleV q p
  integrable : Integrable (hairLongitudinalDensity q p) longitudinalMeasure
  integral_one : ∫ theta, hairLongitudinalDensity q p theta ∂longitudinalMeasure = 1

/-- Turn a proved longitudinal normalization into an abstract unit lobe. -/
noncomputable def hairLongitudinalUnit (q : HairSample) (p : Lobe)
    (h : HairLongitudinalNormalized q p) : UnitLobe longitudinalMeasure where
  f := hairLongitudinalDensity q p
  integrable := h.integrable
  nonneg := by
    intro theta
    unfold hairLongitudinalDensity
    exact hairMp_nonneg _ _ _ _ _ h.vpos
  integral_one := h.integral_one

/-- Concrete four-lobe energy bound on `longitudinalMeasure.prod azimuthMeasure`. -/
theorem hairConcreteEnergy_le_one (q : HairSample) (i : Fin 3)
    (hLong : ∀ p : Lobe, HairLongitudinalNormalized q p)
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
  let m : Lobe → UnitLobe longitudinalMeasure := fun p => hairLongitudinalUnit q p (hLong p)
  let n : Lobe → UnitLobe azimuthMeasure := fun _ => hairAzimuthUnit q.s hs
  have hHyp := hairSampleEnergyHypotheses q i hEta hCos hSigma hGamma hTheta
  rcases hHyp with ⟨hF0, hF1, hT0, hT1⟩
  have hEnergy := hairProductEnergy_attenuation longitudinalMeasure azimuthMeasure m n
    (hairSampleF q) (hairSampleT q i) (fun p => q.tint p i)
    hF0 hF1 hT0 hT1 hDen hTint0 hTint1
  simpa [m, n, hairLongitudinalUnit, hairAzimuthUnit, hairLongitudinalDensity] using hEnergy

end HairSpec
