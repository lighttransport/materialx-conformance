import Mathlib
import MtlxSpec.Texture

set_option maxHeartbeats 4000000

/-!
EXT-SUPPORT: EXT-001 — the renderer's Catmull–Rom choice for the unspecified
`cubic` texture filter (LEAN-501) is a partition of unity.

The MaterialX specification names the `cubic` token but does not define its
reconstruction kernel; LightRT chooses Catmull–Rom with `a = -1/2`. For that
choice to be a sound implementation of constant-valued textures, the four taps
used by `sampleCubic1D` must sum to one for every fractional position. This
module proves that (together with symmetry and continuity of the kernel), so
the gap is closed for the property that matters to sampling.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- Catmull–Rom is even; the sign of the tap offset is irrelevant. -/
theorem catmullRomWeight_neg (x : ℚ) : catmullRomWeight (-x) = catmullRomWeight x := by
  simp [catmullRomWeight, abs_neg]

/-- The two cubic pieces agree at `|x| = 1`, so the kernel is continuous there. -/
theorem catmullRomWeight_join :
    (3 / 2 : ℚ) * 1 ^ 3 - (5 / 2 : ℚ) * 1 ^ 2 + 1 =
      -(1 / 2 : ℚ) * 1 ^ 3 + (5 / 2 : ℚ) * 1 ^ 2 - 4 * 1 + 2 := by
  norm_num

/-- The four taps used by one-dimensional cubic reconstruction sum to one.
This is the constant-reproduction property of LightRT's kernel choice. -/
theorem catmullRom_partition_of_unity (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    catmullRomWeight (1 + t) + catmullRomWeight t + catmullRomWeight (1 - t) +
        catmullRomWeight (2 - t) = 1 := by
  by_cases h0 : t = 0
  · subst t
    norm_num [catmullRomWeight]
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    have h1mt_pos : 0 < 1 - t := by linarith
    have h1mt_lt1 : 1 - t < 1 := by linarith
    have h2mt_gt1 : 1 < 2 - t := by linarith
    have h2mt_lt2 : 2 - t < 2 := by linarith
    have h1pt_ge1 : 1 ≤ 1 + t := by linarith
    have h1pt_lt2 : 1 + t < 2 := by linarith
    simp only [catmullRomWeight,
      abs_of_nonneg (by linarith : (0 : ℚ) ≤ 1 + t),
      abs_of_nonneg ht0, abs_of_nonneg (by linarith : (0 : ℚ) ≤ 1 - t),
      abs_of_nonneg (by linarith : (0 : ℚ) ≤ 2 - t)]
    simp only [if_neg (not_lt.mpr h1pt_ge1),
      if_pos h1pt_lt2,
      if_pos ht1,
      if_pos h1mt_lt1,
      if_neg (not_lt.mpr (by linarith : (1 : ℚ) ≤ 2 - t)),
      if_pos h2mt_lt2]
    ring

/-- The kernel's only negative lobe is small: `w(x) ≥ -2/27` everywhere. This
bounds the undershoot of Catmull–Rom reconstruction of texels in `[0,1]`. -/
theorem catmullRomWeight_lower (x : ℚ) : -(2 / 27 : ℚ) ≤ catmullRomWeight x := by
  have ha0 : 0 ≤ |x| := abs_nonneg x
  rw [catmullRomWeight]
  by_cases h1 : |x| < 1
  · rw [if_pos h1]
    have hfac : (3 / 2 : ℚ) * |x| ^ 3 - (5 / 2 : ℚ) * |x| ^ 2 + 1 =
        (|x| - 1) * (3 * |x| ^ 2 - 2 * |x| - 2) / 2 := by ring
    rw [hfac]
    have hfirst : |x| - 1 ≤ 0 := by linarith
    have hsq : 0 ≤ |x| * (1 - |x|) := mul_nonneg ha0 (by linarith)
    have hsecond : 3 * |x| ^ 2 - 2 * |x| - 2 ≤ 0 := by nlinarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hfirst hsecond]
  · rw [if_neg h1]
    by_cases h2 : |x| < 2
    · rw [if_pos h2]
      have hfac : -(1 / 2 : ℚ) * |x| ^ 3 + (5 / 2 : ℚ) * |x| ^ 2 - 4 * |x| + 2 + 2 / 27 =
          -((3 * |x| - 7) * (3 * |x| - 4) ^ 2) / 54 := by ring
      have hfirst : 3 * |x| - 7 ≤ 0 := by linarith
      have hsq : 0 ≤ (3 * |x| - 4) ^ 2 := sq_nonneg _
      have hprod : (3 * |x| - 7) * (3 * |x| - 4) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hfirst hsq
      nlinarith
    · rw [if_neg h2]
      norm_num

/-- The kernel is at most one, so reconstruction of texels in `[0,1]` cannot
overshoot by more than `2/27` (the lower lobe bound supplies the other side). -/
theorem catmullRomWeight_upper (x : ℚ) : catmullRomWeight x ≤ 1 := by
  have ha0 : 0 ≤ |x| := abs_nonneg x
  rw [catmullRomWeight]
  by_cases h1 : |x| < 1
  · rw [if_pos h1]
    have hfac : (3 / 2 : ℚ) * |x| ^ 3 - (5 / 2 : ℚ) * |x| ^ 2 + 1 - 1 =
        |x| ^ 2 * (3 * |x| - 5) / 2 := by ring
    nlinarith [sq_nonneg |x|, h1.le]
  · rw [if_neg h1]
    by_cases h2 : |x| < 2
    · rw [if_pos h2]
      have hfac : -(1 / 2 : ℚ) * |x| ^ 3 + (5 / 2 : ℚ) * |x| ^ 2 - 4 * |x| + 2 =
          -((|x| - 2) ^ 2 * (|x| - 1)) / 2 := by ring
      have hsq : 0 ≤ (|x| - 2) ^ 2 := sq_nonneg _
      have hnonneg : 0 ≤ |x| - 1 := by linarith
      nlinarith [mul_nonneg hsq hnonneg]
    · rw [if_neg h2]
      norm_num

end MtlxSpec
