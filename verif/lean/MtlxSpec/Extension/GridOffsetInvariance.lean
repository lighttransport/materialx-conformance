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

/-- Floor-modulo with divisor one is invariant under an integer offset shift,
even when a common addend is present. -/
theorem moduloQ_sub_offset_int_add (a o s : ℚ) (k : ℤ) :
    moduloQ (a - (o + (k : ℚ)) + s) 1 = moduloQ (a - o + s) 1 := by
  have h : a - (o + (k : ℚ)) + s = (a - o + s) + ((-k : ℤ) : ℚ) * 1 := by
    push_cast
    ring
  rw [h, moduloQ_add_int_multiple _ _ (-k) (by norm_num)]

/-- Even integer shifts of both uvoffset axes leave the staggered grid factor
unchanged: the row index is 2-periodic and the 1-periodic mx argument cancels. -/
theorem gridFactorQ_offset_int_staggered_even (texcoord tiling offset : ℚ × ℚ)
    (thickness : ℚ) (k l : ℤ) (hk : k % 2 = 0) (hl : l % 2 = 0) :
    gridFactorQ texcoord tiling (offset.1 + (k : ℚ), offset.2 + (l : ℚ)) thickness true =
      gridFactorQ texcoord tiling offset thickness true := by
  unfold gridFactorQ
  dsimp
  simp only [Bool.true_and, decide_eq_true_eq]
  have hrow : moduloQ (texcoord.2 * tiling.2 - (offset.2 + (l : ℚ))) 2 =
      moduloQ (texcoord.2 * tiling.2 - offset.2) 2 := by
    let m : ℤ := (-l) / 2
    have hm : (-l : ℤ) = m * 2 := by
      have hl' : l = 2 * (l / 2) := by
        have hdiv : l = 2 * (l / 2) + l % 2 := by omega
        rw [hl] at hdiv
        omega
      dsimp [m]
      omega
    have hmq : -(l : ℚ) = (m : ℚ) * 2 := by
      exact_mod_cast hm
    have h : texcoord.2 * tiling.2 - (offset.2 + (l : ℚ)) =
        (texcoord.2 * tiling.2 - offset.2) + (m : ℚ) * 2 := by
      rw [show texcoord.2 * tiling.2 - (offset.2 + (l : ℚ)) =
          (texcoord.2 * tiling.2 - offset.2) + (-(l : ℚ)) by ring]
      rw [hmq]
    rw [h, moduloQ_add_int_multiple _ _ m (by norm_num : (0 : ℚ) < 2)]
  rw [hrow]
  rw [moduloQ_sub_offset_int_add (texcoord.1 * tiling.1) offset.1
        (if 1 < moduloQ (texcoord.2 * tiling.2 - offset.2) 2 then 1 / 2 else 0) k]
  rw [moduloQ_sub_offset_int (texcoord.2 * tiling.2) offset.2 l]

end MtlxSpec
