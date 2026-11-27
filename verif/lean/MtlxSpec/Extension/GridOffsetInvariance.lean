import Mathlib
import MtlxSpec.Ops
import MtlxSpec.Extension.NodeArithmeticIdentities

/-!
EXT-SUPPORT: EXT-001 — integer-offset invariance of the modeled grid node.

The grid graph subtracts `uvoffset` before floor-modulo. When both offset axes
are shifted by integers the shifted coordinates differ by integers, and the
1-periodic floor-modulo removes them, so the non-staggered grid factor is
unchanged. This records the convention the reference graph relies on.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- Floor-modulo with divisor one is invariant under an integer offset shift. -/
theorem moduloQ_sub_offset_int (a o : ℚ) (k : ℤ) :
    moduloQ (a - (o + (k : ℚ))) 1 = moduloQ (a - o) 1 := by
  have h : a - (o + (k : ℚ)) = (a - o) + ((-k : ℤ) : ℚ) * 1 := by
    push_cast
    ring
  rw [h, moduloQ_add_int_multiple (a - o) 1 (-k) (by norm_num)]

/-- Integer shifts of both uvoffset axes leave the non-staggered grid factor
unchanged. -/
theorem gridFactorQ_offset_int (texcoord tiling offset : ℚ × ℚ) (thickness : ℚ)
    (k l : ℤ) :
    gridFactorQ texcoord tiling (offset.1 + (k : ℚ), offset.2 + (l : ℚ)) thickness false =
      gridFactorQ texcoord tiling offset thickness false := by
  unfold gridFactorQ
  dsimp
  simp only [add_zero]
  rw [moduloQ_sub_offset_int (texcoord.1 * tiling.1) offset.1 k,
    moduloQ_sub_offset_int (texcoord.2 * tiling.2) offset.2 l]

end MtlxSpec
