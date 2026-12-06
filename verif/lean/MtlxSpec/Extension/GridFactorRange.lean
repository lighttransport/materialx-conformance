import Mathlib
import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — the modeled `grid` node is an indicator.

`gridFactorQ` uses floor-modulo and inclusive `ifgreater` boundaries; despite
the branch complexity its result is always exactly 0 or 1. This module proves
that range property, complementing the existing concrete grid witnesses.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- The grid factor is always zero or one. -/
theorem gridFactorQ_range (texcoord tiling offset : ℚ × ℚ) (thickness : ℚ)
    (staggered : Bool) :
    gridFactorQ texcoord tiling offset thickness staggered = 0 ∨
      gridFactorQ texcoord tiling offset thickness staggered = 1 := by
  unfold gridFactorQ
  dsimp
  split_ifs <;> norm_num

theorem gridFactorQ_center_white (th : ℚ) (hth : 0 < th) :
    gridFactorQ (0, 0) (1, 1) (0, 0) th false = 1 := by
  norm_num [gridFactorQ, moduloQ, floorQ]
  linarith

end MtlxSpec
