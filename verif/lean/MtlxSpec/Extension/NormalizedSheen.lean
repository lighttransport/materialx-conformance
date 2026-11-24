import Mathlib

/-!
EXT-SUPPORT: EXT-001 / LEAN-701 — normalized sheen lobe.

The specified Conty-Kulla sheen BRDF has no normalization; its measured directional
albedo reaches 1.495 at roughness 0.05, so the claim that a sheen lobe is energy
conserving is false.  A drop-in *normalized* variant divides the lobe by an upper
bound A on its directional albedo (from the quadrature script).  This module proves
the pointwise passivity of that normalization.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Extension

/-- Upper bound on the measured Conty-Kulla sheen albedo (1.495, rounded up). -/
def sheenAlbedoUpper : Rat := 3 / 2

/-- Normalizing a lobe in [0,1] by an albedo bound that dominates it is passive. -/
theorem normalized_lobe_le_one {c A : ℝ} (hA0 : 0 < A) (hAc : c ≤ A) : c / A ≤ 1 := by
  exact (div_le_one hA0).mpr hAc

/-- Concrete instance with the measured sheen albedo bound. -/
theorem normalized_sheen_le_one {c : ℝ} (hc0 : 0 ≤ c) (hAc : c ≤ (sheenAlbedoUpper : ℝ)) :
    c / (sheenAlbedoUpper : ℝ) ≤ 1 := by
  apply normalized_lobe_le_one (by norm_num [sheenAlbedoUpper]) hAc

end MtlxSpec.Extension
