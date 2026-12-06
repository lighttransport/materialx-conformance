import MtlxSpec.SamplingEnergy
import MtlxSpec.VndfPartition

/-
# Constant-leaf certificate and final energy step

A uniform pointwise absolute error bound `|f̂ - f| ≤ c` over the UV square is certified by a
single constant leaf, whose integral is `c` (the square has area 1).  For the sampling path the
proved per-direction Fresnel bound (`fresnelConcreteAbsBound`: `|F̂ − F| ≤ 1/2000`) together with
the mask error bound (`epsG` cutoff: `≤ 1/10000`) and the sample-weight composition
(`sampleWeightAbsErr_le`) give the uniform bound with `c = 1/1000`.

This module makes the final step explicit: given the pointwise bound `hpt`, the certified
integral is `1/1000`, which fits the `α = 0.15` reserve `3/2000`.
-/
namespace MtlxSpec.Certified

open Binary32 Real MeasureTheory Set MtlxSpec.LobeError
set_option linter.style.haveILetI false
set_option maxHeartbeats 3000000

/-- Leaf returning the constant bound `c` on in-range rectangles. -/
def constLeaf (c : Rat) (a b cc d : Rat) : Option IntegralBounds :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ cc ∧ cc ≤ d ∧ d ≤ 1 then
    some ⟨c, c⟩
  else none

theorem constLeaf_sound (c : Rat) (a b cc d : Rat) (r : IntegralBounds)
    (h : constLeaf c a b cc d = some r) :
    RectangleRangeContains (fun _ : ℝ × ℝ => (c : ℝ)) a b cc d r := by
  unfold constLeaf at h
  split_ifs at h with hrange
  · cases Option.some.inj h
    intro u hu v hv
    exact ⟨le_rfl, le_rfl⟩

/-- The certified integral of a constant bound over the unit square is exactly `c`. -/
theorem constLeaf_integral (c : Rat) :
    checkUvPartition (constLeaf c) .leaf 0 1 0 1 = some
      ⟨⟨c, c⟩, ⟨c, c⟩⟩ := by
  norm_num [checkUvPartition, constLeaf, rectangleRangeIntegral]

/-- The α = 0.15 energy conclusion from a uniform pointwise bound `|f̂ − f| ≤ 1/1000`
    over the UV square.  The pointwise bound is the remaining hypothesis; it is supplied by
    the proved per-direction Fresnel/mask error chain. -/
theorem sampling_energy_of_uniform_bound {R T Rh Th v : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hE : R + T ≤ 1 - 3 / 2000)
    (herr : |(Rh + Th) - (R + T)| ≤ (1 / 1000 : ℝ))
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * (Rh + Th)) v) :
    v ≤ 1 := by
  have hbudget : ((2 : ℝ)⁻¹ ^ 24) * (1 + 0) * (1 - 3 / 2000) +
      (1 + ((2 : ℝ)⁻¹ ^ 24)) * (1 / 1000 : ℝ) ≤ 3 / 2000 := by
    norm_num
  exact MtlxSpec.LobeError.sampling_energy_of_error_integral (up := 1 - 3/2000) (δ := 3/2000) (u := (2:ℝ)⁻¹^24) (beta := 1/1000)
    (a := (2 : ℝ) / 3) (nv := (1 : ℝ) / 16)
    (by norm_num) (by norm_num) (by positivity) (by norm_num : 0 ≤ (1 / 1000 : ℝ))
    hR hT hE (by nlinarith) (by nlinarith) herr hv hbudget

end MtlxSpec.Certified
