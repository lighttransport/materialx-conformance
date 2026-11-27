import Mathlib
import MtlxSpec.Ops
import MtlxSpec.Extension.CheckerboardPhase
import MtlxSpec.Extension.NodeArithmeticIdentities

/-!
EXT-SUPPORT: EXT-001 — lattice periodicity of the checkerboard phase (LEAN-207).

The phase at a texcoord shifted by whole cells depends only on the parity of
the number of cells traversed: even shifts preserve the factor, odd shifts swap
`0` and `1`. This makes the reference graph's implicit phase convention
explicit for arbitrary integer translations, not just one-cell shifts.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- Shifting by whole cells with even total parity preserves the factor. -/
theorem checkerboardFactorQ_lattice_shift_even (texcoord tiling offset : ℚ × ℚ)
    (k l : ℤ) (h1 : 0 < tiling.1) (h2 : 0 < tiling.2)
    (hk : (k + l) % 2 = 0) :
    checkerboardFactorQ
        (texcoord.1 + (k : ℚ) / tiling.1, texcoord.2 + (l : ℚ) / tiling.2) tiling offset =
      checkerboardFactorQ texcoord tiling offset := by
  let z : ℤ := ⌊texcoord.1 * tiling.1 - offset.1⌋
  let w : ℤ := ⌊texcoord.2 * tiling.2 - offset.2⌋
  have hz : floorQ (texcoord.1 * tiling.1 - offset.1) = (z : ℚ) := by
    simp [z, floorQ]
  have hw : floorQ (texcoord.2 * tiling.2 - offset.2) = (w : ℚ) := by
    simp [w, floorQ]
  have hzarg : (texcoord.1 + (k : ℚ) / tiling.1) * tiling.1 - offset.1 =
      (texcoord.1 * tiling.1 - offset.1) + (k : ℚ) := by
    field_simp [ne_of_gt h1]
    ring
  have hwarg : (texcoord.2 + (l : ℚ) / tiling.2) * tiling.2 - offset.2 =
      (texcoord.2 * tiling.2 - offset.2) + (l : ℚ) := by
    field_simp [ne_of_gt h2]
    ring
  have hz' : floorQ ((texcoord.1 + (k : ℚ) / tiling.1) * tiling.1 - offset.1) =
      ((z + k : ℤ) : ℚ) := by
    rw [hzarg, floorQ_add_int, hz]
    norm_num
  have hw' : floorQ ((texcoord.2 + (l : ℚ) / tiling.2) * tiling.2 - offset.2) =
      ((w + l : ℤ) : ℚ) := by
    rw [hwarg, floorQ_add_int, hw]
    norm_num
  unfold checkerboardFactorQ
  simp only [hz', hw', hz, hw]
  have hcast1 : ((z + k : ℤ) : ℚ) + ((w + l : ℤ) : ℚ) = ((z + k + w + l : ℤ) : ℚ) := by norm_num; ring
  have hcast2 : (z : ℚ) + (w : ℚ) = ((z + w : ℤ) : ℚ) := by norm_num
  rw [hcast1, hcast2, moduloQ_int_two, moduloQ_int_two]
  have hmod : (z + k + w + l) % 2 = (z + w) % 2 := by omega
  rw [hmod]

/-- Odd total parity swaps the factor. -/
theorem checkerboardFactorQ_lattice_shift_odd (texcoord tiling offset : ℚ × ℚ)
    (k l : ℤ) (h1 : 0 < tiling.1) (h2 : 0 < tiling.2)
    (hk : (k + l) % 2 = 1) :
    checkerboardFactorQ
        (texcoord.1 + (k : ℚ) / tiling.1, texcoord.2 + (l : ℚ) / tiling.2) tiling offset =
      1 - checkerboardFactorQ texcoord tiling offset := by
  let z : ℤ := ⌊texcoord.1 * tiling.1 - offset.1⌋
  let w : ℤ := ⌊texcoord.2 * tiling.2 - offset.2⌋
  have hz : floorQ (texcoord.1 * tiling.1 - offset.1) = (z : ℚ) := by simp [z, floorQ]
  have hw : floorQ (texcoord.2 * tiling.2 - offset.2) = (w : ℚ) := by simp [w, floorQ]
  have hzarg : (texcoord.1 + (k : ℚ) / tiling.1) * tiling.1 - offset.1 =
      (texcoord.1 * tiling.1 - offset.1) + (k : ℚ) := by
    field_simp [ne_of_gt h1]
    ring
  have hwarg : (texcoord.2 + (l : ℚ) / tiling.2) * tiling.2 - offset.2 =
      (texcoord.2 * tiling.2 - offset.2) + (l : ℚ) := by
    field_simp [ne_of_gt h2]
    ring
  have hz' : floorQ ((texcoord.1 + (k : ℚ) / tiling.1) * tiling.1 - offset.1) =
      ((z + k : ℤ) : ℚ) := by
    rw [hzarg, floorQ_add_int, hz]
    norm_num
  have hw' : floorQ ((texcoord.2 + (l : ℚ) / tiling.2) * tiling.2 - offset.2) =
      ((w + l : ℤ) : ℚ) := by
    rw [hwarg, floorQ_add_int, hw]
    norm_num
  unfold checkerboardFactorQ
  simp only [hz', hw', hz, hw]
  have hcast1 : ((z + k : ℤ) : ℚ) + ((w + l : ℤ) : ℚ) = ((z + k + w + l : ℤ) : ℚ) := by
    norm_num
    ring
  have hcast2 : (z : ℚ) + (w : ℚ) = ((z + w : ℤ) : ℚ) := by norm_num
  rw [hcast1, hcast2]
  have hkl : k + l = 2 * ((k + l) / 2) + 1 := by
    have hdiv : k + l = 2 * ((k + l) / 2) + (k + l) % 2 := by omega
    rw [hk] at hdiv
    omega
  let m : ℤ := (k + l) / 2
  have hsum : z + k + w + l = (z + w + 1) + 2 * m := by
    dsimp [m]
    omega
  rw [show ((z + k + w + l : ℤ) : ℚ) = ((z + w + 1 + 2 * m : ℤ) : ℚ) by
    exact_mod_cast hsum]
  rw [show ((z + w + 1 + 2 * m : ℤ) : ℚ) = ((z + w + 1 : ℤ) : ℚ) + (m : ℚ) * 2 by
    norm_num
    ring]
  rw [moduloQ_add_int_multiple _ _ m (by norm_num : (0 : ℚ) < 2)]
  rw [show ((z + w + 1 : ℤ) : ℚ) = ((z + w : ℤ) : ℚ) + 1 by norm_num]
  rw [moduloQ_toggle_int (z + w)]

/-- Adding integer offsets to both uvoffset axes with even total parity
preserves the checkerboard factor. -/
theorem checkerboardFactorQ_offset_even (texcoord tiling offset : ℚ × ℚ)
    (k l : ℤ) (hk : (k + l) % 2 = 0) :
    checkerboardFactorQ texcoord tiling (offset.1 + (k : ℚ), offset.2 + (l : ℚ)) =
      checkerboardFactorQ texcoord tiling offset := by
  let z : ℤ := ⌊texcoord.1 * tiling.1 - offset.1⌋
  let w : ℤ := ⌊texcoord.2 * tiling.2 - offset.2⌋
  have hz : floorQ (texcoord.1 * tiling.1 - offset.1) = (z : ℚ) := by simp [z, floorQ]
  have hw : floorQ (texcoord.2 * tiling.2 - offset.2) = (w : ℚ) := by simp [w, floorQ]
  have hzarg : texcoord.1 * tiling.1 - (offset.1 + (k : ℚ)) =
      (texcoord.1 * tiling.1 - offset.1) + ((-k : ℤ) : ℚ) := by push_cast; ring
  have hwarg : texcoord.2 * tiling.2 - (offset.2 + (l : ℚ)) =
      (texcoord.2 * tiling.2 - offset.2) + ((-l : ℤ) : ℚ) := by push_cast; ring
  have hz' : floorQ (texcoord.1 * tiling.1 - (offset.1 + (k : ℚ))) = ((z - k : ℤ) : ℚ) := by
    rw [hzarg, floorQ_add_int, hz]
    push_cast
    ring
  have hw' : floorQ (texcoord.2 * tiling.2 - (offset.2 + (l : ℚ))) = ((w - l : ℤ) : ℚ) := by
    rw [hwarg, floorQ_add_int, hw]
    push_cast
    ring
  unfold checkerboardFactorQ
  simp only [hz', hw', hz, hw]
  have hcast1 : ((z - k : ℤ) : ℚ) + ((w - l : ℤ) : ℚ) = ((z - k + (w - l) : ℤ) : ℚ) := by
    push_cast
    ring
  have hcast2 : (z : ℚ) + (w : ℚ) = ((z + w : ℤ) : ℚ) := by norm_num
  rw [hcast1, hcast2, moduloQ_int_two, moduloQ_int_two]
  have hmod : (z - k + (w - l)) % 2 = (z + w) % 2 := by omega
  rw [hmod]

/-- Adding integer offsets to both uvoffset axes with odd total parity swaps
the checkerboard factor. -/
theorem checkerboardFactorQ_offset_odd (texcoord tiling offset : ℚ × ℚ)
    (k l : ℤ) (hk : (k + l) % 2 = 1) :
    checkerboardFactorQ texcoord tiling (offset.1 + (k : ℚ), offset.2 + (l : ℚ)) =
      1 - checkerboardFactorQ texcoord tiling offset := by
  let z : ℤ := ⌊texcoord.1 * tiling.1 - offset.1⌋
  let w : ℤ := ⌊texcoord.2 * tiling.2 - offset.2⌋
  have hz : floorQ (texcoord.1 * tiling.1 - offset.1) = (z : ℚ) := by simp [z, floorQ]
  have hw : floorQ (texcoord.2 * tiling.2 - offset.2) = (w : ℚ) := by simp [w, floorQ]
  have hzarg : texcoord.1 * tiling.1 - (offset.1 + (k : ℚ)) =
      (texcoord.1 * tiling.1 - offset.1) + ((-k : ℤ) : ℚ) := by push_cast; ring
  have hwarg : texcoord.2 * tiling.2 - (offset.2 + (l : ℚ)) =
      (texcoord.2 * tiling.2 - offset.2) + ((-l : ℤ) : ℚ) := by push_cast; ring
  have hz' : floorQ (texcoord.1 * tiling.1 - (offset.1 + (k : ℚ))) = ((z - k : ℤ) : ℚ) := by
    rw [hzarg, floorQ_add_int, hz]
    push_cast
    ring
  have hw' : floorQ (texcoord.2 * tiling.2 - (offset.2 + (l : ℚ))) = ((w - l : ℤ) : ℚ) := by
    rw [hwarg, floorQ_add_int, hw]
    push_cast
    ring
  unfold checkerboardFactorQ
  simp only [hz', hw', hz, hw]
  have hcast1 : ((z - k : ℤ) : ℚ) + ((w - l : ℤ) : ℚ) = ((z - k + (w - l) : ℤ) : ℚ) := by
    push_cast
    ring
  have hcast2 : (z : ℚ) + (w : ℚ) = ((z + w : ℤ) : ℚ) := by norm_num
  rw [hcast1, hcast2]
  let m : ℤ := (-(k + l) - 1) / 2
  have hsum : z - k + (w - l) = (z + w + 1) + 2 * m := by
    have hdiv : k + l = 2 * ((k + l) / 2) + (k + l) % 2 := by omega
    rw [hk] at hdiv
    dsimp [m]
    omega
  rw [show z - k + (w - l) = (z + w + 1) + 2 * m from hsum]
  push_cast
  rw [show (2 * (m : ℚ)) = (m : ℚ) * 2 by ring]
  rw [moduloQ_add_int_multiple _ _ m (by norm_num : (0 : ℚ) < 2)]
  rw [show ((↑z + ↑w + (1 : ℚ)) : ℚ) = (((z + w : ℤ) : ℚ) + 1) by push_cast; ring]
  rw [moduloQ_toggle_int (z + w)]
  rw [show (↑z + ↑w : ℚ) = ((z + w : ℤ) : ℚ) by push_cast; ring]

/-- The checkerboard factor is always exactly 0 or 1. -/
theorem checkerboardFactorQ_range (texcoord tiling offset : ℚ × ℚ) :
    checkerboardFactorQ texcoord tiling offset = 0 ∨
      checkerboardFactorQ texcoord tiling offset = 1 := by
  let z : ℤ := ⌊texcoord.1 * tiling.1 - offset.1⌋
  let w : ℤ := ⌊texcoord.2 * tiling.2 - offset.2⌋
  have hz : floorQ (texcoord.1 * tiling.1 - offset.1) = (z : ℚ) := by simp [z, floorQ]
  have hw : floorQ (texcoord.2 * tiling.2 - offset.2) = (w : ℚ) := by simp [w, floorQ]
  unfold checkerboardFactorQ
  simp only [hz, hw]
  have hcast : (z : ℚ) + (w : ℚ) = ((z + w : ℤ) : ℚ) := by norm_num
  rw [hcast, moduloQ_int_two]
  rcases Int.emod_two_eq_zero_or_one (z + w) with h | h <;> simp [h]

end MtlxSpec
