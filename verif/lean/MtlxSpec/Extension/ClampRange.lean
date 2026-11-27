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

end MtlxSpec
