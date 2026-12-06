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

/-- Local integer fixed point for floor (kept here to avoid an import cycle). -/
private theorem floorQ_of_int (z : ℤ) : floorQ (z : ℚ) = (z : ℚ) := by
  unfold floorQ
  exact_mod_cast (Int.floor_intCast (R := ℚ) z)

/-- A non-negative integer plus a half rounds up. -/
theorem roundQ_half_add_nonneg_int (z : ℤ) (hz : 0 ≤ z) :
    roundQ ((z : ℚ) + 1 / 2) = (z : ℚ) + 1 := by
  have hzc : (0 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz
  have hnonneg : 0 ≤ (z : ℚ) + 1 / 2 := by linarith
  rw [roundQ_of_nonneg hnonneg]
  have harg : (z : ℚ) + 1 / 2 + 1 / 2 = ((z + 1 : ℤ) : ℚ) := by norm_num; ring
  rw [harg, floorQ_of_int]
  norm_num

/-- A negative integer plus a half rounds towards that integer (away from zero). -/
theorem roundQ_half_add_neg_int (z : ℤ) (hz : z < 0) :
    roundQ ((z : ℚ) + 1 / 2) = (z : ℚ) := by
  let a : ℚ := ((-z : ℤ) : ℚ) - 1 / 2
  have harg : -a = (z : ℚ) + 1 / 2 := by
    dsimp [a]
    ring
  rw [← harg, roundQ_odd]
  have ha : 0 ≤ a := by
    dsimp [a]
    have hw : (1 : ℤ) ≤ -z := by omega
    have hwc : (1 : ℚ) ≤ ((-z : ℤ) : ℚ) := by exact_mod_cast hw
    norm_num at hwc
    linarith
  rw [roundQ_of_nonneg ha]
  have hfloor : a + 1 / 2 = ((-z : ℤ) : ℚ) := by
    dsimp [a]
    ring
  rw [hfloor, floorQ_of_int]
  norm_num

/-- On nonnegative inputs, rounding is within one half of the input. -/
theorem roundQ_bounds_of_nonneg (x : ℚ) (hx : 0 ≤ x) :
    x - 1 / 2 < roundQ x ∧ roundQ x ≤ x + 1 / 2 := by
  rw [roundQ_of_nonneg hx]
  unfold floorQ
  constructor
  · have h := Int.lt_floor_add_one ((x : ℚ) + 1 / 2)
    push_cast at h
    linarith
  · have h := Int.floor_le ((x : ℚ) + 1 / 2)
    push_cast at h
    linarith

theorem roundQ_zero : roundQ 0 = 0 := by norm_num [roundQ, floorQ]
theorem roundQ_one : roundQ 1 = 1 := by norm_num [roundQ, floorQ]
theorem roundQ_neg_one : roundQ (-1) = -1 := by norm_num [roundQ, floorQ]

end MtlxSpec
