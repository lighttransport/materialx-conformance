import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — binary mask range laws.

The shipped circle, cloverleaf, hexagon and tiled-hexagon nodes are masks: they
return `0` or `1`.  This module records that fact so downstream blends can use
them as in-range factors.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

theorem max_binary {a b : ℚ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    max a b = 0 ∨ max a b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem circleFactorQ_binary (texcoord center : ℚ × ℚ) (radius : ℚ) :
    circleFactorQ texcoord center radius = 0 ∨ circleFactorQ texcoord center radius = 1 := by
  unfold circleFactorQ
  dsimp only
  split <;> norm_num

theorem cloverleafFactorQ_binary (texcoord center : ℚ × ℚ) (radius : ℚ) :
    cloverleafFactorQ texcoord center radius = 0 ∨
      cloverleafFactorQ texcoord center radius = 1 := by
  unfold cloverleafFactorQ
  dsimp only
  exact max_binary (circleFactorQ_binary _ _ _)
    (max_binary (circleFactorQ_binary _ _ _)
      (max_binary (circleFactorQ_binary _ _ _) (circleFactorQ_binary _ _ _)))

theorem hexagonFactorQ_binary (texcoord center : ℚ × ℚ) (radius : ℚ) :
    hexagonFactorQ texcoord center radius = 0 ∨ hexagonFactorQ texcoord center radius = 1 := by
  unfold hexagonFactorQ
  dsimp only
  split <;> norm_num

theorem tiledHexagonsFactorQ_binary (texcoord tiling offset : ℚ × ℚ) (size : ℚ)
    (staggered : Bool) :
    tiledHexagonsFactorQ texcoord tiling offset size staggered = 0 ∨
      tiledHexagonsFactorQ texcoord tiling offset size staggered = 1 := by
  unfold tiledHexagonsFactorQ
  dsimp only
  split
  · exact hexagonFactorQ_binary _ _ _
  · exact max_binary (hexagonFactorQ_binary _ _ _)
      (max_binary (hexagonFactorQ_binary _ _ _) (hexagonFactorQ_binary _ _ _))

theorem circleFactorQ_range (texcoord center : ℚ × ℚ) (radius : ℚ) :
    0 ≤ circleFactorQ texcoord center radius ∧ circleFactorQ texcoord center radius ≤ 1 := by
  rcases circleFactorQ_binary texcoord center radius with h | h <;> simp [h]

theorem cloverleafFactorQ_range (texcoord center : ℚ × ℚ) (radius : ℚ) :
    0 ≤ cloverleafFactorQ texcoord center radius ∧
      cloverleafFactorQ texcoord center radius ≤ 1 := by
  rcases cloverleafFactorQ_binary texcoord center radius with h | h <;> simp [h]

theorem hexagonFactorQ_range (texcoord center : ℚ × ℚ) (radius : ℚ) :
    0 ≤ hexagonFactorQ texcoord center radius ∧ hexagonFactorQ texcoord center radius ≤ 1 := by
  rcases hexagonFactorQ_binary texcoord center radius with h | h <;> simp [h]

theorem tiledHexagonsFactorQ_range (texcoord tiling offset : ℚ × ℚ) (size : ℚ)
    (staggered : Bool) :
    0 ≤ tiledHexagonsFactorQ texcoord tiling offset size staggered ∧
      tiledHexagonsFactorQ texcoord tiling offset size staggered ≤ 1 := by
  rcases tiledHexagonsFactorQ_binary texcoord tiling offset size staggered with h | h <;> simp [h]

theorem tiledCloverleafFactorQ_binary (texcoord tiling offset : ℚ × ℚ) (size : ℚ)
    (staggered : Bool) :
    tiledCloverleafFactorQ texcoord tiling offset size staggered = 0 ∨
      tiledCloverleafFactorQ texcoord tiling offset size staggered = 1 := by
  unfold tiledCloverleafFactorQ
  dsimp only
  split
  · exact cloverleafFactorQ_binary _ _ _
  · exact max_binary (cloverleafFactorQ_binary _ _ _)
      (max_binary (cloverleafFactorQ_binary _ _ _) (cloverleafFactorQ_binary _ _ _))

theorem tiledCirclesFactorQ_binary (texcoord tiling offset : ℚ × ℚ) (size : ℚ)
    (staggered : Bool) :
    tiledCirclesFactorQ texcoord tiling offset size staggered = 0 ∨
      tiledCirclesFactorQ texcoord tiling offset size staggered = 1 := by
  unfold tiledCirclesFactorQ
  dsimp only
  split
  · exact circleFactorQ_binary _ _ _
  · exact max_binary (circleFactorQ_binary _ _ _)
      (max_binary (circleFactorQ_binary _ _ _) (circleFactorQ_binary _ _ _))

theorem tiledCloverleafFactorQ_range (texcoord tiling offset : ℚ × ℚ) (size : ℚ)
    (staggered : Bool) :
    0 ≤ tiledCloverleafFactorQ texcoord tiling offset size staggered ∧
      tiledCloverleafFactorQ texcoord tiling offset size staggered ≤ 1 := by
  rcases tiledCloverleafFactorQ_binary texcoord tiling offset size staggered with h | h <;>
    simp [h]

theorem tiledCirclesFactorQ_range (texcoord tiling offset : ℚ × ℚ) (size : ℚ)
    (staggered : Bool) :
    0 ≤ tiledCirclesFactorQ texcoord tiling offset size staggered ∧
      tiledCirclesFactorQ texcoord tiling offset size staggered ≤ 1 := by
  rcases tiledCirclesFactorQ_binary texcoord tiling offset size staggered with h | h <;>
    simp [h]

theorem tiledCloverleafFactorQ_regular_corner :
    tiledCloverleafFactorQ (0, 0) (1, 1) (0, 0) (1 / 2) false = 0 := by
  norm_num [tiledCloverleafFactorQ, cloverleafFactorQ, circleFactorQ, moduloQ, floorQ]

theorem crosshatchFactorQ_binary (tc til off : ℚ × ℚ) (th : ℚ) (st : Bool) :
    crosshatchFactorQ tc til off th st = 0 ∨ crosshatchFactorQ tc til off th st = 1 := by
  unfold crosshatchFactorQ
  dsimp
  split_ifs <;> simp

theorem crosshatchR_eq (tc til off : ℚ × ℚ) (th : ℚ) (st : Bool) :
    crosshatchR tc til off th st =
      [crosshatchFactorQ tc til off th st, crosshatchFactorQ tc til off th st,
        crosshatchFactorQ tc til off th st] := rfl

theorem crosshatchFactorQ_range (tc til off : ℚ × ℚ) (th : ℚ) (st : Bool) :
    0 ≤ crosshatchFactorQ tc til off th st ∧ crosshatchFactorQ tc til off th st ≤ 1 := by
  rcases crosshatchFactorQ_binary tc til off th st with h | h <;> simp [h]

theorem circleFactorQ_center_self (c : ℚ × ℚ) (r : ℚ) : circleFactorQ c c r = 1 := by
  norm_num [circleFactorQ]
  nlinarith [sq_nonneg r]

end MtlxSpec
