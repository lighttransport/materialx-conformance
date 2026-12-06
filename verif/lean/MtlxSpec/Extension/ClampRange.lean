import Mathlib
import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — range contract of the modeled `clamp` node.

`clampQ x lo hi = max lo (min x hi)` returns a value inside `[lo,hi]` whenever
`lo ≤ hi`. This module records that unit-range property.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- `clampQ` maps any value into `[lo,hi]` when the bounds are ordered. -/
theorem clampQ_range (x lo hi : ℚ) (h : lo ≤ hi) :
    lo ≤ clampQ x lo hi ∧ clampQ x lo hi ≤ hi := by
  unfold clampQ
  exact ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

/-- Clamping leaves in-range values unchanged. -/
theorem clampQ_of_mem (x lo hi : ℚ) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    clampQ x lo hi = x := by
  unfold clampQ
  rw [min_eq_left hhi, max_eq_right hlo]

/-- Clamping is idempotent. -/
theorem clampQ_idempotent (x lo hi : ℚ) (h : lo ≤ hi) :
    clampQ (clampQ x lo hi) lo hi = clampQ x lo hi := by
  exact clampQ_of_mem _ _ _ (clampQ_range x lo hi h).1 (clampQ_range x lo hi h).2

theorem clampQ_left (x lo hi : ℚ) (h : x ≤ lo) : clampQ x lo hi = lo := by
  unfold clampQ
  exact max_eq_left ((min_le_left x hi).trans h)

theorem clampQ_right (x lo hi : ℚ) (h : hi ≤ x) (hlh : lo ≤ hi) : clampQ x lo hi = hi := by
  unfold clampQ
  rw [min_eq_right h]
  exact max_eq_right hlh

/-- Clamping is monotone in the clamped value. -/
theorem clampQ_mono (x y lo hi : ℚ) (hxy : x ≤ y) :
    clampQ x lo hi ≤ clampQ y lo hi := by
  unfold clampQ
  exact max_le_max le_rfl (min_le_min hxy le_rfl)

/-- A degenerate clamp range returns its single bound. -/
theorem clampQ_const (x lo : ℚ) : clampQ x lo lo = lo := by
  unfold clampQ
  simp

end MtlxSpec
