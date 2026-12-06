import HairSpec.RendererResponse

/-!
# Wrapped azimuth representative on the fundamental domain

Toward the remaining integration item (§2: connect the energy theorem to the
wrapped-azimuth representative), this additive module records two exact facts:
on the fundamental azimuth window the wrapped trimmed logistic equals the
plain `hairNp`, and the wrapped lobe integrates to one with respect to the
`azimuthMeasure` used by the energy theorem. No axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

/-- On the fundamental window `[-π, π)` the wrapped lobe equals the plain one. -/
theorem hairNpWrapped_eq_hairNp_of_mem (p : ℕ) (phi s gammaO gammaT : ℝ)
    (h : phi - hairLobePhi p gammaO gammaT ∈ Set.Ico (-(π)) π) :
    hairNpWrapped p phi s gammaO gammaT =
      hairNp p phi s gammaO gammaT := by
  unfold hairNpWrapped hairNp hairRelativeAzimuth
  rw [hairWrapAngle_eq_self h.1 h.2]

/-- The wrapped lobe is a unit density on `azimuthMeasure = volume.restrict (Ioc (-π) π)`. -/
theorem hairNpWrapped_integral_measure (p : ℕ) (s gammaO gammaT : ℝ) (hs : 0 < s) :
    (∫ phi, hairNpWrapped p phi s gammaO gammaT ∂azimuthMeasure) = 1 := by
  unfold azimuthMeasure
  rw [← intervalIntegral.integral_of_le (show -(π) ≤ π by linarith [Real.pi_pos])]
  exact hairNpWrapped_integral p s gammaO gammaT hs

end HairSpec
