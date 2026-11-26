import Mathlib
import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — the deterministic rounding convention chosen for LEAN-201.

The MaterialX standard says only "round to the nearest integer"; halfway cases
are left undefined (GLSL `round` is implementation-defined). `roundQ` chooses
halves away from zero, as C `round` and OSL do. This module records that choice
as theorems: the two branches, oddness, and the two halfway values. Nothing here
depends on the cap-sliver replay.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- On the nonnegative branch `roundQ` is `floor (q + 1/2)`. -/
theorem roundQ_of_nonneg {q : ℚ} (hq : 0 ≤ q) : roundQ q = floorQ (q + 1 / 2) := by
  simp [roundQ, hq]

/-- On the negative branch `roundQ` is `-floor (-q + 1/2)`. -/
theorem roundQ_of_neg {q : ℚ} (hq : q < 0) : roundQ q = -floorQ (-q + 1 / 2) := by
  simp [roundQ, not_le.mpr hq]

/-- `roundQ` is odd, including at zero. -/
theorem roundQ_odd (q : ℚ) : roundQ (-q) = -roundQ q := by
  by_cases hq0 : q = 0
  · subst q
    norm_num [roundQ, floorQ]
  · by_cases hq : 0 < q
    · rw [roundQ_of_neg (by linarith : -q < 0), roundQ_of_nonneg (le_of_lt hq)]
      simp only [neg_neg]
    · have hqneg : q < 0 := lt_of_le_of_ne (le_of_not_gt hq) hq0
      rw [roundQ_of_nonneg (by linarith : 0 ≤ -q), roundQ_of_neg hqneg]
      simp only [neg_neg]

/-- The positive halfway case rounds up. -/
theorem roundQ_half_pos : roundQ (1 / 2 : ℚ) = 1 := by
  norm_num [roundQ, floorQ]

/-- The negative halfway case rounds down (away from zero). -/
theorem roundQ_half_neg : roundQ (-1 / 2 : ℚ) = -1 := by
  norm_num [roundQ, floorQ]

end MtlxSpec
