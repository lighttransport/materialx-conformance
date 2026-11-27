import Mathlib
import MtlxSpec.Ops
import MtlxSpec.Extension.RoundHalfAway

/-!
EXT-SUPPORT: EXT-001 — small integer-shift identities for the modeled standard
nodes (`floor`, `round`, `modulo`, checkerboard/grid phases).

These are pure rational-arithmetic lemmas with no noncomputable imports. They
close the remaining bookkeeping gaps around LEAN-201/202/207 without assuming
anything about material responses or external oracles.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- A rational floor shifts by an integer exactly. -/
theorem floorQ_add_int (q : ℚ) (z : ℤ) : floorQ (q + z) = floorQ q + z := by
  unfold floorQ
  rw [add_comm q (z : ℚ), Int.floor_intCast_add]
  norm_num
  ring

/-- The floor of an integer plus one half is that integer. -/
theorem floorQ_int_add_half (z : ℤ) : floorQ ((z : ℚ) + 1 / 2) = (z : ℚ) := by
  unfold floorQ
  have hf : ⌊(z : ℚ) + 1 / 2⌋ = z := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  exact_mod_cast hf

/-- `roundQ` fixes every integer, including the negative half-open case. -/
theorem roundQ_int (z : ℤ) : roundQ (z : ℚ) = (z : ℚ) := by
  by_cases hz : 0 ≤ (z : ℚ)
  · rw [roundQ_of_nonneg hz, floorQ_int_add_half]
  · have hzneg : (z : ℚ) < 0 := lt_of_not_ge hz
    rw [roundQ_of_neg hzneg]
    have hneg : -(z : ℚ) = ((-z : ℤ) : ℚ) := by norm_num
    rw [hneg, floorQ_int_add_half]
    norm_num

/-- `moduloQ` is invariant under adding an integer multiple of a positive divisor. -/
theorem moduloQ_add_int_multiple (x y : ℚ) (n : ℤ) (hy : 0 < y) :
    moduloQ (x + (n : ℚ) * y) y = moduloQ x y := by
  have hyne : y ≠ 0 := ne_of_gt hy
  have harg : (x + (n : ℚ) * y) / y = x / y + (n : ℚ) := by
    field_simp [hyne]
  unfold moduloQ
  rw [harg, floorQ_add_int]
  ring

/-- Floor and ceiling fix every integer. -/
theorem floorQ_int (z : ℤ) : floorQ (z : ℚ) = (z : ℚ) := by
  unfold floorQ
  exact_mod_cast (Int.floor_intCast (R := ℚ) z)

theorem ceilQ_int (z : ℤ) : ceilQ (z : ℚ) = (z : ℚ) := by
  unfold ceilQ
  have hc : ⌈(z : ℚ)⌉ = z := by
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  exact_mod_cast hc

/-- Floor is within `(x - 1, x]`. -/
theorem floorQ_bounds (x : ℚ) : x - 1 < floorQ x ∧ floorQ x ≤ x := by
  unfold floorQ
  exact ⟨Int.sub_one_lt_floor _, Int.floor_le _⟩

end MtlxSpec
