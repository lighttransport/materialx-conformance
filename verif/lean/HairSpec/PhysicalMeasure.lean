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

end HairSpec
