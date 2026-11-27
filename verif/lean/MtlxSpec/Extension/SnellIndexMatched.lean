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

end MtlxSpec
