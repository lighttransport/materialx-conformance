import MtlxSpec.MicrofacetTransport

/-!
EXT-SUPPORT: EXT-001 — index-matched Snell endpoint.

At `eta = 1` (matched refractive indices) the Snell root reduces to the
incident cosine and the Snell scale vanishes: refraction is the identity
direction. This complements the existing Snell/TIR adapter lemmas.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

open MtlxSpec.Transport

/-- At matched indices the Snell root is the incident cosine. -/
theorem snellRoot_one (c : ℝ) (hc : 0 ≤ c) : snellRoot 1 c = c := by
  unfold snellRoot
  rw [show 1 - (1 : ℝ) ^ 2 * (1 - c ^ 2) = c ^ 2 by ring]
  exact Real.sqrt_sq hc

/-- At matched indices the Snell scale vanishes. -/
theorem snellScale_one (c : ℝ) (hc : 0 ≤ c) : snellScale 1 c = 0 := by
  unfold snellScale
  rw [snellRoot_one c hc]
  ring

/-- At the critical angle `eta^2(1-c^2) = 1` the Snell root vanishes (TIR onset). -/
theorem snellRoot_eq_zero_of_sq (eta c : ℝ) (h : eta ^ 2 * (1 - c ^ 2) = 1) :
    snellRoot eta c = 0 := by
  unfold snellRoot
  rw [show 1 - eta ^ 2 * (1 - c ^ 2) = 0 by linarith]
  simp

/-- At the critical angle the Snell scale is `eta*c`. -/
theorem snellScale_eq_mul_of_sq (eta c : ℝ) (h : eta ^ 2 * (1 - c ^ 2) = 1) :
    snellScale eta c = eta * c := by
  unfold snellScale
  rw [snellRoot_eq_zero_of_sq eta c h]
  ring

theorem snellRoot_zero (c : ℝ) : snellRoot 0 c = 1 := by
  unfold snellRoot
  norm_num

theorem snellScale_zero (c : ℝ) : snellScale 0 c = -1 := by
  unfold snellScale
  rw [snellRoot_zero]
  norm_num

end MtlxSpec
