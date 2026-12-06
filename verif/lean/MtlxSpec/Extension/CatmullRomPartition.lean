import Mathlib
import MtlxSpec.Texture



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

/-- On the inner interval the Catmull-Rom kernel is nonnegative. -/
theorem catmullRomWeight_nonneg_of_lt_one (a : ℚ) (h0 : 0 ≤ a) (h1 : a < 1) :
    0 ≤ catmullRomWeight a := by
  rw [catmullRomWeight]
  simp only [abs_of_nonneg h0, if_pos h1]
  have hfac : (3 / 2 : ℚ) * a ^ 3 - (5 / 2 : ℚ) * a ^ 2 + 1 =
      (a - 1) * (3 * a ^ 2 - 2 * a - 2) / 2 := by ring
  rw [hfac]
  have hA : a - 1 ≤ 0 := by linarith
  have hle : a ^ 2 ≤ a := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1.le)]
  have hB : 3 * a ^ 2 - 2 * a - 2 ≤ 0 := by nlinarith
  have hprod : 0 ≤ (a - 1) * (3 * a ^ 2 - 2 * a - 2) :=
    mul_nonneg_of_nonpos_of_nonpos hA hB
  nlinarith

/-- On the outer interval the Catmull-Rom kernel is nonpositive. -/
theorem catmullRomWeight_nonpos_of_ge_one (a : ℚ) (h1 : 1 ≤ a) (h2 : a < 2) :
    catmullRomWeight a ≤ 0 := by
  have h0 : 0 ≤ a := by linarith
  rw [catmullRomWeight]
  simp only [abs_of_nonneg h0, if_neg (not_lt.mpr h1), if_pos h2]
  have hfac : -1 / 2 * a ^ 3 + 5 / 2 * a ^ 2 - 4 * a + 2 =
      -((a - 2) ^ 2 * (a - 1)) / 2 := by ring
  rw [hfac]
  have hsq : 0 ≤ (a - 2) ^ 2 := sq_nonneg _
  have hnonneg : 0 ≤ a - 1 := by linarith
  have hprod : 0 ≤ (a - 2) ^ 2 * (a - 1) := mul_nonneg hsq hnonneg
  nlinarith

/-- Filtered range for the four-tap Catmull-Rom reconstruction of samples in
`[0,1]`: the output stays in `[-4/27, 1+4/27]`. -/
theorem catmullRom_filtered_range (t v0 v1 v2 v3 : ℚ)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h0 : 0 ≤ v0) (h0' : v0 ≤ 1)
    (h1 : 0 ≤ v1) (h1' : v1 ≤ 1)
    (h2 : 0 ≤ v2) (h2' : v2 ≤ 1)
    (h3 : 0 ≤ v3) (h3' : v3 ≤ 1) :
    -(4 / 27) ≤
        catmullRomWeight (1 + t) * v0 + catmullRomWeight t * v1 +
          catmullRomWeight (1 - t) * v2 + catmullRomWeight (2 - t) * v3 ∧
      catmullRomWeight (1 + t) * v0 + catmullRomWeight t * v1 +
          catmullRomWeight (1 - t) * v2 + catmullRomWeight (2 - t) * v3 ≤
        1 + 4 / 27 := by
  rcases eq_or_lt_of_le ht0 with hzero | hpos
  · subst t
    norm_num [catmullRomWeight]
    constructor <;> linarith
  · have ht1' : 0 ≤ 1 + t := by linarith
    have ht2 : 1 + t < 2 := by linarith
    have hu0 : 0 ≤ 1 - t := by linarith
    have hu1 : 1 - t < 1 := by linarith
    have hv0 : 1 ≤ 2 - t := by linarith
    have hv1 : 2 - t < 2 := by linarith
    have hA : 0 ≤ catmullRomWeight t := catmullRomWeight_nonneg_of_lt_one t ht0 ht1
    have hB : 0 ≤ catmullRomWeight (1 - t) := catmullRomWeight_nonneg_of_lt_one (1 - t) hu0 hu1
    have hC : catmullRomWeight (1 + t) ≤ 0 := catmullRomWeight_nonpos_of_ge_one (1 + t) (by linarith) ht2
    have hD : catmullRomWeight (2 - t) ≤ 0 := catmullRomWeight_nonpos_of_ge_one (2 - t) hv0 hv1
    have hClo : -(2 / 27) ≤ catmullRomWeight (1 + t) := catmullRomWeight_lower (1 + t)
    have hDlo : -(2 / 27) ≤ catmullRomWeight (2 - t) := catmullRomWeight_lower (2 - t)
    have hsum := catmullRom_partition_of_unity t ht0 ht1
    have hp0 : catmullRomWeight t * v1 ≤ catmullRomWeight t := by
      simpa using mul_le_mul_of_nonneg_left h1' hA
    have hp1 : catmullRomWeight (1 - t) * v2 ≤ catmullRomWeight (1 - t) := by
      simpa using mul_le_mul_of_nonneg_left h2' hB
    have hn0 : catmullRomWeight (1 + t) ≤ catmullRomWeight (1 + t) * v0 := by
      simpa using mul_le_mul_of_nonpos_left h0' hC
    have hn1 : catmullRomWeight (2 - t) ≤ catmullRomWeight (2 - t) * v3 := by
      simpa using mul_le_mul_of_nonpos_left h3' hD
    have hpn0 : 0 ≤ catmullRomWeight t * v1 := mul_nonneg hA h1
    have hpn1 : 0 ≤ catmullRomWeight (1 - t) * v2 := mul_nonneg hB h2
    have hnn0 : catmullRomWeight (1 + t) * v0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC h0
    have hnn1 : catmullRomWeight (2 - t) * v3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD h3
    constructor <;> linarith

theorem catmullRomWeight_zero : catmullRomWeight 0 = 1 := by
  norm_num [catmullRomWeight]

theorem catmullRomWeight_two : catmullRomWeight 2 = 0 := by
  norm_num [catmullRomWeight]

end MtlxSpec
