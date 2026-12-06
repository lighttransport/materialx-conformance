import MtlxSpec.OpsReal

/-!
EXT-SUPPORT: EXT-001 — cheap endpoint laws for the real-valued node model.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

theorem trianglewaveR_zero : trianglewaveR 0 = 0 := by
  norm_num [trianglewaveR, floorQ]
theorem magnitudeR_nil : magnitudeR [] = 0 := by
  norm_num [magnitudeR]
theorem dot3R_zero : dot3R (0, 0, 0) (1, 2, 3) = 0 := by
  norm_num [dot3R]

open Real

theorem rotate2dR_half_turn : rotate2dR 1 0 180 = (-1, 0) := by
  have h : (180 : ℝ) * π / 180 = π := by ring
  simp [rotate2dR, h]
theorem rotate2dR_full_turn : rotate2dR 1 0 360 = (1, 0) := by
  have h : (360 : ℝ) * π / 180 = 2 * π := by ring
  simp [rotate2dR, h]

theorem rotate2dRef_half_turn : rotate2dRef 1 0 180 = (-1, 0) := by
  have h : (180 : ℝ) * π / 180 = π := by ring
  simp [rotate2dRef, h]

theorem rotate2dRef_full_turn : rotate2dRef 1 0 360 = (1, 0) := by
  have h : (360 : ℝ) * π / 180 = 2 * π := by ring
  simp [rotate2dRef, h]

theorem dot3R_comm (a b : ℝ × ℝ × ℝ) : dot3R a b = dot3R b a := by
  simp [dot3R]
  ring

theorem dot3R_zero_right (a : ℝ × ℝ × ℝ) : dot3R a (0, 0, 0) = 0 := by
  simp [dot3R]

theorem reflect3R_zero_normal (i : ℝ × ℝ × ℝ) : reflect3R i (0, 0, 0) = i := by
  simp [reflect3R, dot3R]

theorem magnitudeR_singleton (x : ℝ) : magnitudeR [x] = |x| := by
  simp only [magnitudeR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← sq, Real.sqrt_sq_eq_abs]

theorem normalizeR_nil : normalizeR [] = [] := by
  simp [normalizeR]

theorem trianglewaveR_half : trianglewaveR (1 / 2) = 1 / 2 := by
  norm_num [trianglewaveR]

end MtlxSpec
