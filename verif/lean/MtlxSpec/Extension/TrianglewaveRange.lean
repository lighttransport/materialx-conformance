import Mathlib
import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — range contract of the modeled `trianglewave` node.

The MaterialX library describes `trianglewave` as a triangle wave in the unit
interval. The model computes `1/2 - |moduloQ |x| 1 - 1/2|`; this module proves
the resulting range directly from the floor-modulo bounds.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- The modeled triangle wave stays between zero and one half. -/
theorem trianglewaveQ_range (x : ℚ) :
    0 ≤ trianglewaveQ x ∧ trianglewaveQ x ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := moduloQ_nonneg |x| 1 (by norm_num)
  unfold trianglewaveQ
  have habs : |moduloQ |x| 1 - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hnn : 0 ≤ |moduloQ |x| 1 - 1 / 2| := abs_nonneg _
  constructor <;> linarith

/-- The triangle wave is nonnegative. -/
theorem trianglewaveQ_nonneg (x : ℚ) : 0 ≤ trianglewaveQ x :=
  (trianglewaveQ_range x).1

/-- The triangle wave is at most one half. -/
theorem trianglewaveQ_le_half (x : ℚ) : trianglewaveQ x ≤ 1 / 2 :=
  (trianglewaveQ_range x).2

theorem trianglewaveQ_zero : trianglewaveQ 0 = 0 := by
  norm_num [trianglewaveQ, moduloQ, floorQ]
theorem trianglewaveQ_one : trianglewaveQ 1 = 0 := by
  norm_num [trianglewaveQ, moduloQ, floorQ]
theorem trianglewaveQ_half : trianglewaveQ (1 / 2 : ℚ) = 1 / 2 := by
  norm_num [trianglewaveQ, moduloQ, floorQ]

end MtlxSpec
