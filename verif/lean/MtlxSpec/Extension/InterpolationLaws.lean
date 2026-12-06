import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — interpolation-node laws.

MaterialX's `smoothstep` is a monotone, endpoint-respecting remap, and `remap`
maps an input interval into the output interval.  These are the typing facts the
reference graphs rely on; this module proves them on the rational model.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec



theorem smoothstepQ_le_low (x lo hi : ℚ) (h : x ≤ lo) : smoothstepQ x lo hi = 0 := by
  simp [smoothstepQ, h]

theorem smoothstepQ_ge_high (x lo hi : ℚ) (hlh : lo < hi) (h : hi ≤ x) :
    smoothstepQ x lo hi = 1 := by
  have hxlo : ¬ x ≤ lo := by linarith
  simp [smoothstepQ, hxlo, h]

/-- The cubic `t²(3-2t)` is nonnegative on `[0,1]`. -/
theorem smoothstepCubic_nonneg (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ t ^ 2 * (3 - 2 * t) := by
  have h3 : 0 ≤ 3 - 2 * t := by linarith
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h3]

/-- The cubic `t²(3-2t)` is at most one on `[0,1]`. -/
theorem smoothstepCubic_le_one (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t ^ 2 * (3 - 2 * t) ≤ 1 := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), sq_nonneg (t - 1),
    mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

/-- The cubic `t²(3-2t)` is monotone on `[0,1]`. -/
theorem smoothstepCubic_mono (a b : ℚ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a ^ 2 * (3 - 2 * a) ≤ b ^ 2 * (3 - 2 * b) := by
  have hb0 : 0 ≤ b := le_trans ha hab
  have ha1 : a ≤ 1 := le_trans hab hb
  have ha2 : a ^ 2 ≤ a := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  have hb2 : b ^ 2 ≤ b := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)]
  have hab2 : 2 * a * b ≤ a + b := by nlinarith [sq_nonneg (a - b), ha2, hb2]
  have hbr : 0 ≤ 3 * (a + b) - 2 * (a ^ 2 + a * b + b ^ 2) := by nlinarith
  have hdiff : b ^ 2 * (3 - 2 * b) - a ^ 2 * (3 - 2 * a) =
      (b - a) * (3 * (a + b) - 2 * (a ^ 2 + a * b + b ^ 2)) := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) hbr]

/-- `smoothstep` is monotone on `[lo, hi]`. -/
theorem smoothstepQ_mono (x y lo hi : ℚ) (hlh : lo < hi) (hx : lo ≤ x) (hxy : x ≤ y)
    (hy : y ≤ hi) : smoothstepQ x lo hi ≤ smoothstepQ y lo hi := by
  have hden : (0 : ℚ) < hi - lo := sub_pos.mpr hlh
  by_cases hxlo : x ≤ lo
  · rw [smoothstepQ_le_low x lo hi hxlo]
    by_cases hylo : y ≤ lo
    · rw [smoothstepQ_le_low y lo hi hylo]
    · unfold smoothstepQ
      rw [if_neg hylo]
      by_cases hyhi : hi ≤ y
      · rw [if_pos hyhi]
        norm_num
      · rw [if_neg hyhi]
        simpa [pow_two, mul_assoc] using smoothstepCubic_nonneg _
          (div_nonneg (sub_nonneg.mpr (le_of_lt (not_le.mp hylo))) hden.le)
          ((div_le_one hden).mpr (by linarith [hy]))
  · by_cases hxhi : hi ≤ x
    · have hyhi : hi ≤ y := le_trans hxhi hxy
      rw [smoothstepQ_ge_high x lo hi hlh hxhi, smoothstepQ_ge_high y lo hi hlh hyhi]
    · have hylo : ¬ y ≤ lo := by linarith
      by_cases hyhi : hi ≤ y
      · rw [smoothstepQ_ge_high y lo hi hlh hyhi]
        have hxle : x ≤ hi := le_of_not_ge hxhi
        have htx0 : 0 ≤ (x - lo) / (hi - lo) := div_nonneg (by linarith) hden.le
        have htx1 : (x - lo) / (hi - lo) ≤ 1 := (div_le_one hden).mpr (by linarith)
        unfold smoothstepQ
        rw [if_neg hxlo, if_neg hxhi]
        simpa [pow_two, mul_assoc] using smoothstepCubic_le_one _ htx0 htx1
      · unfold smoothstepQ
        rw [if_neg hxlo, if_neg hxhi, if_neg hylo, if_neg hyhi]
        have htx0 : 0 ≤ (x - lo) / (hi - lo) := div_nonneg (by linarith) hden.le
        have htx1 : (x - lo) / (hi - lo) ≤ 1 :=
          (div_le_one hden).mpr (by linarith [le_of_not_ge hxhi])
        have hty0 : 0 ≤ (y - lo) / (hi - lo) := div_nonneg (by linarith) hden.le
        have hty1 : (y - lo) / (hi - lo) ≤ 1 :=
          (div_le_one hden).mpr (by linarith [le_of_not_ge hyhi])
        have hxy' : (x - lo) / (hi - lo) ≤ (y - lo) / (hi - lo) := by
          rw [← sub_nonneg]
          have hsub : (y - lo) / (hi - lo) - (x - lo) / (hi - lo) =
              (y - x) / (hi - lo) := by field_simp; ring
          rw [hsub]
          exact div_nonneg (sub_nonneg.mpr hxy) hden.le
        simpa [pow_two, mul_assoc] using smoothstepCubic_mono _ _ htx0 hxy' hty1

/-- `remap` maps `[il, ih]` into `[ol, oh]` when `il < ih` and `ol ≤ oh`. -/
theorem remapQ_range (x il ih ol oh : ℚ) (hih : il < ih) (hx0 : il ≤ x) (hx1 : x ≤ ih)
    (hol : ol ≤ oh) :
    ol ≤ remapQ x il ih ol oh ∧ remapQ x il ih ol oh ≤ oh := by
  unfold remapQ
  have hden : (0 : ℚ) < ih - il := sub_pos.mpr hih
  set t : ℚ := (x - il) / (ih - il) with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx0) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hEq : ol + (x - il) * (oh - ol) / (ih - il) = ol + t * (oh - ol) := by
    rw [ht]
    ring
  rw [hEq]
  constructor <;> nlinarith

/-- Remapping an interval onto itself is the identity. -/
theorem remapQ_id (x il ih : ℚ) (h : il ≠ ih) : remapQ x il ih il ih = x := by
  unfold remapQ
  field_simp [h]
  ring

/-- Consecutive linear remaps compose. -/
theorem remapQ_comp (x il ih ol oh ol2 oh2 : ℚ) (hih : il ≠ ih) (hoh : ol ≠ oh) :
    remapQ (remapQ x il ih ol oh) ol oh ol2 oh2 = remapQ x il ih ol2 oh2 := by
  unfold remapQ
  field_simp [hih, hoh]
  ring

/-- Linear remaps invert when the source and target intervals are swapped. -/
theorem remapQ_inv (x il ih ol oh : ℚ) (hih : il ≠ ih) (hoh : ol ≠ oh) :
    remapQ (remapQ x il ih ol oh) ol oh il ih = x := by
  unfold remapQ
  field_simp [hih, hoh]
  ring

/-- A zero contrast amount collapses to the pivot. -/
theorem contrastQ_zero (x pivot : ℚ) : contrastQ x 0 pivot = pivot := by
  unfold contrastQ
  ring

/-- A unit contrast amount is the identity. -/
theorem contrastQ_one (x pivot : ℚ) : contrastQ x 1 pivot = x := by
  unfold contrastQ
  ring

/-- `smoothstep` at the midpoint of a nondegenerate interval is one half. -/
theorem smoothstepQ_midpoint (lo hi : ℚ) (hlh : lo < hi) :
    smoothstepQ ((lo + hi) / 2) lo hi = 1 / 2 := by
  have hxlo : ¬ ((lo + hi) / 2) ≤ lo := by linarith
  have hxhi : ¬ hi ≤ ((lo + hi) / 2) := by linarith
  unfold smoothstepQ
  rw [if_neg hxlo, if_neg hxhi]
  have hden : hi - lo ≠ 0 := ne_of_gt (sub_pos.mpr hlh)
  field_simp [hden]
  ring

theorem remapQ_left (il ih ol oh : ℚ) : remapQ il il ih ol oh = ol := by
  simp [remapQ]

theorem remapQ_right (il ih ol oh : ℚ) (h : il ≠ ih) : remapQ ih il ih ol oh = oh := by
  unfold remapQ
  field_simp
  ring

end MtlxSpec
