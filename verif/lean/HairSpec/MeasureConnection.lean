import HairSpec.ConcreteEnergy

/-!
# Connecting product energy to the BCSDF measure

The physical hair BCSDF integrates directions with a longitudinal cosine
Jacobian and a wrapped relative azimuth.  This module records that connection:
for a nonnegative energy density, inserting `cos θ ≤ 1` can only *lower* the
product-measure integral, so the energy bound from `ConcreteEnergy.lean`
carries over to the weighted (physical) measure.  No `MtlxSpec` edits, no
axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

/-- Energy density on the concrete longitudinal × azimuthal product domain. -/
noncomputable def hairEnergyDensity (q : HairSample) (i : Fin 3) (z : ℝ × ℝ) : ℝ :=
  (lobes.map (fun p => q.tint p i * hairAttenuation p (hairSampleF q) (hairSampleT q i) *
    (hairLongitudinalDensity q p) z.1 *
    (hairLogistic z.2 (hairLogisticScale q.s) / hairLogisticTrim q.s))).sum

/-- Generic weighted-energy inequality: the cosθ Jacobian cannot create
energy when the density is nonnegative. -/
theorem hairWeightedEnergy_le_one (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (f : ℝ × ℝ → ℝ)
    (hf : Integrable f (μ.prod ν))
    (hf0 : ∀ z, 0 ≤ f z)
    (hfw : Integrable (fun z => cos z.1 * f z) (μ.prod ν))
    (hBound : (∫ z, f z ∂(μ.prod ν)) ≤ 1) :
    (∫ z, cos z.1 * f z ∂(μ.prod ν)) ≤ 1 := by
  exact (integral_mono hfw hf (by
    intro z
    exact mul_le_of_le_one_left (hf0 z) (cos_le_one z.1))).trans hBound

/-- Concrete version: the product-measure bound from `ConcreteEnergy.lean`
implies the bound for the physically weighted integral. -/
theorem hairConcreteWeightedEnergy_le_one (q : HairSample) (i : Fin 3)
    (hLong : ∀ p : Lobe, HairLongitudinalNormalized q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 ≤ q.absorption i) (hGamma : 0 ≤ cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hDen : 0 < 1 - hairSampleF q * hairSampleT q i)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1)
    (hf : Integrable (hairEnergyDensity q i) (longitudinalMeasure.prod azimuthMeasure))
    (hf0 : ∀ z, 0 ≤ hairEnergyDensity q i z)
    (hfw : Integrable (fun z => cos z.1 * hairEnergyDensity q i z)
      (longitudinalMeasure.prod azimuthMeasure)) :
    (∫ z, cos z.1 * hairEnergyDensity q i z
      ∂(longitudinalMeasure.prod azimuthMeasure)) ≤ 1 := by
  apply hairWeightedEnergy_le_one longitudinalMeasure azimuthMeasure
    (hairEnergyDensity q i) hf hf0 hfw
  simpa [hairEnergyDensity] using
    hairConcreteEnergy_le_one q i (fun p => (hLong p).vpos) hs hEta hCos hSigma hGamma hTheta
      hDen hTint0 hTint1

end HairSpec
