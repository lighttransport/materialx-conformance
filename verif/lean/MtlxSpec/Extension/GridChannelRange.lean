import MtlxSpec.Ops
import MtlxSpec.Extension.GridFactorRange

/-!
EXT-SUPPORT: EXT-001 — channel range of the modeled `grid` node.

`gridR` replicates the scalar grid factor into an RGB channel list. Since the
factor is an indicator (`gridFactorQ_range`), every emitted channel is exactly
0 or 1. This records the node's channel-range contract.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- Every channel emitted by `gridR` is exactly 0 or 1. -/
theorem gridR_range (texcoord tiling offset : ℚ × ℚ) (thickness : ℚ)
    (staggered : Bool) :
    ∀ y ∈ gridR texcoord tiling offset thickness staggered, y = 0 ∨ y = 1 := by
  unfold gridR
  dsimp
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> exact gridFactorQ_range _ _ _ _ _

theorem gridR_center_white (th : ℚ) (hth : 0 < th) :
    gridR (0, 0) (1, 1) (0, 0) th false = [1, 1, 1] := by
  norm_num [gridR, gridFactorQ, moduloQ, floorQ]
  linarith

end MtlxSpec
