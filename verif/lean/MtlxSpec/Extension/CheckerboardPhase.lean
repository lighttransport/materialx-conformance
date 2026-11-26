import Mathlib
import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — the checkerboard phase is a toggle (LEAN-207).

The MaterialX standard calls `uvoffset` an offset but does not fix its sign or
the checkerboard cell phase; the shipped `NG_checkerboard_color3` subtracts it
before flooring. This module proves the phase algebra that the reference graph
relies on: `floorQ (q+1) = floorQ q + 1`, the induced modulo-2 toggle for an
integer lattice coordinate, and hence that shifting either texcoord by one
cell (`1/tiling`) swaps `checkerboardFactorQ` between 0 and 1. This makes the
chosen sign/phase convention explicit rather than implicit in three examples.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

set_option maxHeartbeats 1000000

/-- Shifting a real by one shifts its floor by one. -/
theorem floorQ_add_one (q : ℚ) : floorQ (q + 1) = floorQ q + 1 := by
  unfold floorQ
  rw [Int.floor_add_one]
  norm_num

/-- For an integer lattice coordinate, `moduloQ · 2` is its `Int.emod` representative. -/
theorem moduloQ_int_two (z : ℤ) : moduloQ (z : ℚ) 2 = (z % 2 : ℤ) := by
  unfold moduloQ floorQ
  let n : ℕ := 2
  change (z : ℚ) - 2 * ((⌊(z : ℚ) / (n : ℚ)⌋ : ℤ) : ℚ) = ((z % 2 : ℤ) : ℚ)
  rw [Int.floor_div_natCast (z : ℚ) n]
  simp only [Int.floor_intCast]
  have hz : z = z / 2 * 2 + z % 2 := by omega
  nth_rewrite 1 [hz]
  norm_num
  ring

/-- Adding one to an integer coordinate swaps its modulo-2 representative. -/
theorem moduloQ_toggle_int (z : ℤ) :
    moduloQ ((z : ℚ) + 1) 2 = 1 - moduloQ (z : ℚ) 2 := by
  rw [show (z : ℚ) + 1 = ((z + 1 : ℤ) : ℚ) by norm_num]
  rw [moduloQ_int_two (z + 1), moduloQ_int_two z]
  rcases Int.emod_two_eq_zero_or_one z with hz | hz
  · have hz1 : (z + 1) % 2 = 1 := by omega
    rw [hz, hz1]
    norm_num
  · have hz1 : (z + 1) % 2 = 0 := by omega
    rw [hz, hz1]
    norm_num

/-- Shifting the U texcoord by one U cell swaps the checkerboard factor. -/
theorem checkerboardFactorQ_shift_u (texcoord tiling offset : ℚ × ℚ) (ht : 0 < tiling.1) :
    checkerboardFactorQ (texcoord.1 + 1 / tiling.1, texcoord.2) tiling offset =
      1 - checkerboardFactorQ texcoord tiling offset := by
  let z : ℤ := ⌊texcoord.1 * tiling.1 - offset.1⌋
  let w : ℤ := ⌊texcoord.2 * tiling.2 - offset.2⌋
  have hbase : floorQ (texcoord.1 * tiling.1 - offset.1) = (z : ℚ) := by
    simp [z, floorQ]
  have hbasev : floorQ (texcoord.2 * tiling.2 - offset.2) = (w : ℚ) := by
    simp [w, floorQ]
  have hshift_arg : (texcoord.1 + 1 / tiling.1) * tiling.1 - offset.1 =
      (texcoord.1 * tiling.1 - offset.1) + 1 := by
    field_simp [ne_of_gt ht]
    ring
  have hshift : floorQ ((texcoord.1 + 1 / tiling.1) * tiling.1 - offset.1) = (z : ℚ) + 1 := by
    rw [hshift_arg, floorQ_add_one, hbase]
  unfold checkerboardFactorQ
  simp only [hshift, hbase, hbasev]
  have hsum : (z : ℚ) + 1 + (w : ℚ) = ((z + w : ℤ) : ℚ) + 1 := by
    norm_num [Int.cast_add]
    ring
  have hsum' : (z : ℚ) + (w : ℚ) = ((z + w : ℤ) : ℚ) := by
    norm_num [Int.cast_add]
  rw [hsum, hsum', moduloQ_toggle_int (z + w)]

/-- Shifting the V texcoord by one V cell swaps the checkerboard factor. -/
theorem checkerboardFactorQ_shift_v (texcoord tiling offset : ℚ × ℚ) (ht : 0 < tiling.2) :
    checkerboardFactorQ (texcoord.1, texcoord.2 + 1 / tiling.2) tiling offset =
      1 - checkerboardFactorQ texcoord tiling offset := by
  let z : ℤ := ⌊texcoord.1 * tiling.1 - offset.1⌋
  let w : ℤ := ⌊texcoord.2 * tiling.2 - offset.2⌋
  have hbase : floorQ (texcoord.1 * tiling.1 - offset.1) = (z : ℚ) := by
    simp [z, floorQ]
  have hbasev : floorQ (texcoord.2 * tiling.2 - offset.2) = (w : ℚ) := by
    simp [w, floorQ]
  have hshift_arg : (texcoord.2 + 1 / tiling.2) * tiling.2 - offset.2 =
      (texcoord.2 * tiling.2 - offset.2) + 1 := by
    field_simp [ne_of_gt ht]
    ring
  have hshift : floorQ ((texcoord.2 + 1 / tiling.2) * tiling.2 - offset.2) = (w : ℚ) + 1 := by
    rw [hshift_arg, floorQ_add_one, hbasev]
  unfold checkerboardFactorQ
  simp only [hbase, hbasev, hshift]
  have hsum : (z : ℚ) + ((w : ℚ) + 1) = ((z + w : ℤ) : ℚ) + 1 := by
    norm_num [Int.cast_add]
    ring
  have hsum' : (z : ℚ) + (w : ℚ) = ((z + w : ℤ) : ℚ) := by
    norm_num [Int.cast_add]
  rw [hsum, hsum', moduloQ_toggle_int (z + w)]

end MtlxSpec
