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

/-- For odd `l`, the row index modulo two is the same as for a shift by one. -/
theorem moduloQ_sub_odd_eq_sub_one (y : ℚ) (l : ℤ) (hl : l % 2 = 1) :
    moduloQ (y - (l : ℚ)) 2 = moduloQ (y - 1) 2 := by
  let m : ℤ := (l - 1) / 2
  have hm : l - 1 = m * 2 := by
    have hdiv : l = 2 * (l / 2) + l % 2 := by omega
    rw [hl] at hdiv
    dsimp [m]
    omega
  have hmq : (l : ℚ) - 1 = (m : ℚ) * 2 := by exact_mod_cast hm
  have harg : y - (l : ℚ) = (y - 1) + ((-m : ℤ) : ℚ) * 2 := by
    rw [show y - (l : ℚ) = (y - 1) - ((l : ℚ) - 1) by ring, hmq]
    push_cast
    ring
  rw [harg, moduloQ_add_int_multiple (y - 1) 2 (-m) (by norm_num : (0 : ℚ) < 2)]

/-- Subtracting one halves the row parity: the index toggles by `-1` on
`[1,2)` and by `+1` on `[0,1)`. -/
theorem moduloQ_sub_one_two (y : ℚ) :
    moduloQ (y - 1) 2 =
      if moduloQ y 2 < 1 then moduloQ y 2 + 1 else moduloQ y 2 - 1 := by
  set r : ℚ := moduloQ y 2 with hr
  let k : ℤ := ⌊y / 2⌋
  have hr0 : 0 ≤ r := (moduloQ_nonneg y 2 (by norm_num)).1
  have hr2 : r < 2 := (moduloQ_nonneg y 2 (by norm_num)).2
  have hkq : floorQ (y / 2) = (k : ℚ) := by simp [k, floorQ]
  have hy : y = r + 2 * (k : ℚ) := by
    rw [hr]
    unfold moduloQ
    rw [hkq]
    ring
  by_cases h1 : r < 1
  · have hfl_int : ⌊(y - 1) / 2⌋ = k - 1 := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast
        nlinarith [hr0]
      · push_cast
        nlinarith [h1]
    have hfl : floorQ ((y - 1) / 2) = floorQ (y / 2) - 1 := by
      unfold floorQ
      rw [hfl_int]
      simp [k]
    unfold moduloQ
    rw [hfl, hkq, if_pos h1]
    nlinarith
  · have h1' : 1 ≤ r := le_of_not_gt h1
    have hfl_int : ⌊(y - 1) / 2⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast
        nlinarith [h1']
      · push_cast
        nlinarith [hr2]
    have hfl : floorQ ((y - 1) / 2) = floorQ (y / 2) := by
      unfold floorQ
      rw [hfl_int]
    unfold moduloQ
    rw [hfl, hkq, if_neg h1]
    nlinarith

/-- On a row already past the half-cell boundary (`1 < row`), the odd shift
clears the staggered half-cell shift. -/
theorem staggeredShift_odd_of_one_lt (y : ℚ) (h : 1 < moduloQ y 2) :
    (if 1 < moduloQ (y - 1) 2 then (1 / 2 : ℚ) else 0) = 0 := by
  have hr2 : moduloQ y 2 < 2 := (moduloQ_nonneg y 2 (by norm_num)).2
  rw [moduloQ_sub_one_two]
  rw [if_neg (by linarith : ¬moduloQ y 2 < 1)]
  rw [if_neg (by linarith : ¬1 < moduloQ y 2 - 1)]

/-- On a row inside the first half cell (`0 < row < 1`) the odd shift turns the
staggered half-cell shift on. -/
theorem staggeredShift_odd_of_lt_one (y : ℚ)
    (h0 : 0 < moduloQ y 2) (h1 : moduloQ y 2 < 1) :
    (if 1 < moduloQ (y - 1) 2 then (1 / 2 : ℚ) else 0) = 1 / 2 := by
  rw [moduloQ_sub_one_two, if_pos h1]
  rw [if_pos (by linarith)]

/-- On the row boundary `row = 0` the odd shift keeps the staggered half-cell
shift off. -/
theorem staggeredShift_odd_of_eq_zero (y : ℚ) (h : moduloQ y 2 = 0) :
    (if 1 < moduloQ (y - 1) 2 then (1 / 2 : ℚ) else 0) = 0 := by
  rw [moduloQ_sub_one_two]
  rw [show (if moduloQ y 2 < 1 then moduloQ y 2 + 1 else moduloQ y 2 - 1) = 1 by
    rw [if_pos (by rw [h]; norm_num)]
    rw [h]
    norm_num]
  norm_num

/-- On the row boundary `row = 1` the odd shift also keeps the staggered
half-cell shift off. -/
theorem staggeredShift_odd_of_eq_one (y : ℚ) (h : moduloQ y 2 = 1) :
    (if 1 < moduloQ (y - 1) 2 then (1 / 2 : ℚ) else 0) = 0 := by
  rw [moduloQ_sub_one_two]
  rw [show (if moduloQ y 2 < 1 then moduloQ y 2 + 1 else moduloQ y 2 - 1) = 0 by
    rw [if_neg (by rw [h]; norm_num)]
    rw [h]
    norm_num]
  norm_num

/-- Odd uvoffset shifts leave the staggered grid factor unchanged on the two
exceptional row boundaries `row = 0` and `row = 1`: both the old and the shifted
row keep the half-cell shift off, and the 1-periodic mx argument cancels. -/
theorem gridFactorQ_offset_int_staggered_odd_boundary
    (texcoord tiling offset : ℚ × ℚ) (thickness : ℚ) (k l : ℤ)
    (hl : l % 2 = 1)
    (hrow : moduloQ (texcoord.2 * tiling.2 - offset.2) 2 = 0 ∨
      moduloQ (texcoord.2 * tiling.2 - offset.2) 2 = 1) :
    gridFactorQ texcoord tiling (offset.1 + (k : ℚ), offset.2 + (l : ℚ)) thickness true =
      gridFactorQ texcoord tiling offset thickness true := by
  have hrow' : moduloQ (texcoord.2 * tiling.2 - (offset.2 + (l : ℚ))) 2 =
      moduloQ ((texcoord.2 * tiling.2 - offset.2) - 1) 2 := by
    rw [show texcoord.2 * tiling.2 - (offset.2 + (l : ℚ)) =
        (texcoord.2 * tiling.2 - offset.2) - (l : ℚ) by ring]
    exact moduloQ_sub_odd_eq_sub_one _ l hl
  have hshift' : (if 1 < moduloQ ((texcoord.2 * tiling.2 - offset.2) - 1) 2
      then (1 / 2 : ℚ) else 0) = 0 := by
    rcases hrow with h | h
    · exact staggeredShift_odd_of_eq_zero _ h
    · exact staggeredShift_odd_of_eq_one _ h
  have hshift : (if 1 < moduloQ (texcoord.2 * tiling.2 - offset.2) 2
      then (1 / 2 : ℚ) else 0) = 0 := by
    rcases hrow with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  unfold gridFactorQ
  dsimp
  simp only [Bool.true_and, decide_eq_true_eq]
  rw [hrow', hshift', hshift]
  simp only [add_zero]
  rw [moduloQ_sub_offset_int (texcoord.1 * tiling.1) offset.1 k,
      moduloQ_sub_offset_int (texcoord.2 * tiling.2) offset.2 l]

/-- Half-cell shift with divisor one: `moduloQ (x + 1/2) 1` is the row-index
half-turn of `moduloQ x 1`. -/
theorem moduloQ_add_half_one (x : ℚ) :
    moduloQ (x + 1 / 2) 1 =
      if moduloQ x 1 < 1 / 2 then moduloQ x 1 + 1 / 2 else moduloQ x 1 - 1 / 2 := by
  set r : ℚ := moduloQ x 1 with hr
  let k : ℤ := ⌊x⌋
  have hr0 : 0 ≤ r := (moduloQ_nonneg x 1 (by norm_num)).1
  have hr1 : r < 1 := (moduloQ_nonneg x 1 (by norm_num)).2
  have hkq : floorQ x = (k : ℚ) := by simp [k, floorQ]
  have hx : x = r + (k : ℚ) := by
    rw [hr]
    unfold moduloQ
    rw [div_one, one_mul, hkq]
    ring
  by_cases h : r < 1 / 2
  · have hfl_int : ⌊x + 1 / 2⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> nlinarith [hr0, h]
    have hfl : floorQ (x + 1 / 2) = floorQ x := by
      unfold floorQ
      rw [hfl_int]
    unfold moduloQ
    rw [div_one, one_mul, hfl, hkq, if_pos h]
    nlinarith
  · have hge : 1 / 2 ≤ r := le_of_not_gt h
    have hfl_int : ⌊x + 1 / 2⌋ = k + 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> nlinarith [hr1]
    have hfl : floorQ (x + 1 / 2) = floorQ x + 1 := by
      unfold floorQ
      rw [hfl_int]
      simp [k]
    unfold moduloQ
    rw [div_one, one_mul, hfl, hkq, if_neg h]
    nlinarith

/-- Under the two half-cell shifts, the staggered detection argument
`|2·mx - 1|` moves by exactly `±1`, so the `1 - thickness` threshold can flip. -/
theorem half_shift_detection_delta (mx : ℚ) :
    |((2 * (mx + 1 / 2) - 1) - (2 * mx - 1))| = 1 ∧
      |((2 * (mx - 1 / 2) - 1) - (2 * mx - 1))| = 1 := by
  constructor
  · rw [show 2 * (mx + 1 / 2) - 1 - (2 * mx - 1) = 1 by ring]; norm_num
  · rw [show 2 * (mx - 1 / 2) - 1 - (2 * mx - 1) = -1 by ring]; norm_num

/-- Shifted detection value on the `mx + 1/2` branch. -/
theorem half_shift_detection_value_up (mx : ℚ) :
    |2 * (mx + 1 / 2) - 1| = 2 * |mx| := by
  rw [show 2 * (mx + 1 / 2) - 1 = 2 * mx by ring, abs_mul]
  norm_num

/-- Shifted detection value on the `mx - 1/2` branch. -/
theorem half_shift_detection_value_down (mx : ℚ) :
    |2 * (mx - 1 / 2) - 1| = |2 * mx - 2| := by
  congr 1
  ring

/-- The per-axis staggered detection value used by `gridFactorQ`. -/
def gridDetect (mx thickness : ℚ) : ℚ :=
  if abs (2 * mx - 1) > 1 - thickness then 0 else 1

/-- `gridFactorQ` with `staggered = true`, written in terms of `gridDetect` and
the explicit row shift. -/
theorem gridFactorQ_true_eq_detect (texcoord tiling offset : ℚ × ℚ) (thickness : ℚ) :
    gridFactorQ texcoord tiling offset thickness true =
      1 - min
        (gridDetect (moduloQ (texcoord.1 * tiling.1 - offset.1 +
          (if 1 < moduloQ (texcoord.2 * tiling.2 - offset.2) 2 then 1 / 2 else 0)) 1) thickness)
        (gridDetect (moduloQ (texcoord.2 * tiling.2 - offset.2) 1) thickness) := by
  unfold gridFactorQ gridDetect
  dsimp
  simp only [Bool.true_and, decide_eq_true_eq]

/-- Conditional odd-offset invariance on the interior rows.  On both interior
branches (`0 < row < 1` and `1 < row < 2`) the two half-cell shifts are `0` and
`1/2`, so the `mx` argument differs by a half cell.  If the detection predicate
happens to be unchanged across that half-cell move, the whole staggered factor is
unchanged.  The detection predicate can flip, so this hypothesis is necessary
(see `half_shift_detection_flip_witness`). -/
theorem gridFactorQ_offset_int_staggered_odd_of_detection
    (texcoord tiling offset : ℚ × ℚ) (thickness : ℚ) (k l : ℤ)
    (hl : l % 2 = 1)
    (hdet :
      gridDetect (moduloQ (texcoord.1 * tiling.1 - offset.1 +
        (if 1 < moduloQ ((texcoord.2 * tiling.2 - offset.2) - 1) 2 then 1 / 2 else 0)) 1) thickness =
      gridDetect (moduloQ (texcoord.1 * tiling.1 - offset.1 +
        (if 1 < moduloQ (texcoord.2 * tiling.2 - offset.2) 2 then 1 / 2 else 0)) 1) thickness) :
    gridFactorQ texcoord tiling (offset.1 + (k : ℚ), offset.2 + (l : ℚ)) thickness true =
      gridFactorQ texcoord tiling offset thickness true := by
  rw [gridFactorQ_true_eq_detect, gridFactorQ_true_eq_detect]
  dsimp only
  have hmy : moduloQ (texcoord.2 * tiling.2 - (offset.2 + (l : ℚ))) 1 =
      moduloQ (texcoord.2 * tiling.2 - offset.2) 1 :=
    moduloQ_sub_offset_int (texcoord.2 * tiling.2) offset.2 l
  have hrow : moduloQ (texcoord.2 * tiling.2 - (offset.2 + (l : ℚ))) 2 =
      moduloQ ((texcoord.2 * tiling.2 - offset.2) - 1) 2 := by
    rw [show texcoord.2 * tiling.2 - (offset.2 + (l : ℚ)) =
        (texcoord.2 * tiling.2 - offset.2) - (l : ℚ) by ring]
    exact moduloQ_sub_odd_eq_sub_one _ l hl
  rw [hrow, hmy]
  rw [moduloQ_sub_offset_int_add (texcoord.1 * tiling.1) offset.1
        (if 1 < moduloQ ((texcoord.2 * tiling.2 - offset.2) - 1) 2 then 1 / 2 else 0) k]
  rw [hdet]

/-- The detection predicate is not invariant under the half-cell shift in
general: at `mx = 1/8` and `thickness = 3/5` the shifted and unshifted
predicates differ.  This is the irreducible residual of the odd-offset case. -/
theorem half_shift_detection_flip_witness :
    (if abs (2 * ((1 : ℚ) / 8 + 1 / 2) - 1) > 1 - 3 / 5 then (0 : ℚ) else 1) ≠
      (if abs (2 * ((1 : ℚ) / 8) - 1) > 1 - 3 / 5 then (0 : ℚ) else 1) := by
  norm_num

theorem moduloQ_add_half_one_of_lt (x : ℚ) (h : moduloQ x 1 < 1 / 2) :
    moduloQ (x + 1 / 2) 1 = moduloQ x 1 + 1 / 2 := by
  by_cases hc : moduloQ x 1 < (2 : ℚ)⁻¹
  · rw [moduloQ_add_half_one]
    simp [hc]
  · exfalso
    norm_num at hc h ⊢
    linarith

theorem moduloQ_add_half_one_of_ge (x : ℚ) (h : 1 / 2 ≤ moduloQ x 1) :
    moduloQ (x + 1 / 2) 1 = moduloQ x 1 - 1 / 2 := by
  by_cases hc : moduloQ x 1 < (2 : ℚ)⁻¹
  · exfalso
    norm_num at hc h ⊢
    linarith
  · rw [moduloQ_add_half_one]
    simp [hc]

end MtlxSpec
