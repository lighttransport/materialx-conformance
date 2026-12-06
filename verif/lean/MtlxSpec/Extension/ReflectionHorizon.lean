import Mathlib
import MtlxSpec.MicrofacetTransport
import MtlxSpec.VndfSphericalCap

/-!
EXT-SUPPORT: EXT-001 — geometry of the grazing sliver.

For a visible half vector `h` with incidence `c = view·h` below `rho`, the reflected
direction `2 c h - view` lies below the surface whenever `2 rho <= view_z`.  At the
herr cell `view_z = 1/16` this holds for every `rho <= 1/32`, so the grazing sliver
carries no reflection lobe at all; its lobe power is bounded by the transmission
factor `1 - F`.  This is a structural step toward the lobe-weighted sliver mass.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Extension

open MtlxSpec MtlxSpec.Transport Real

/-- A unit vector's third component is at most one. -/
lemma vec_third_le_one {v : Vec} (hv : dot v v = 1) : v 2 ≤ 1 := by
  unfold dot at hv
  have hnonneg : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
  nlinarith [sq_nonneg (v 2)]

/-- The reflected direction is below the horizon on a sufficiently grazing sliver. -/
theorem reflected_below_horizon {view half : Vec} {mu rho : ℝ}
    (hview : view 2 = mu) (hhalf_unit : dot half half = 1)
    (hcpos : 0 < dot view half) (hc : dot view half < rho)
    (hrho : 2 * rho ≤ mu) :
    (reflected view half) 2 < 0 := by
  have hhalf2 : half 2 ≤ 1 := vec_third_le_one hhalf_unit
  have hmul : 2 * dot view half * half 2 ≤ 2 * dot view half * 1 :=
    mul_le_mul_of_nonneg_left hhalf2 (by positivity)
  dsimp [reflected]
  rw [hview]
  nlinarith

/-- Concrete herr-cell instance: view cosine 1/16, cutoff 1/100. -/
theorem reflected_below_horizon_herr {view half : Vec}
    (hview : view 2 = (1 : ℝ) / 16) (hhalf_unit : dot half half = 1)
    (hcpos : 0 < dot view half) (hc : dot view half < (1 : ℝ) / 100) :
    (reflected view half) 2 < 0 := by
  exact reflected_below_horizon hview hhalf_unit hcpos hc (by norm_num)

end MtlxSpec.Extension
