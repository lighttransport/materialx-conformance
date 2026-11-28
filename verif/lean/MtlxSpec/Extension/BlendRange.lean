import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — blend-node endpoint and range laws.

MaterialX's `screen` and `overlay` blend nodes are total on `[0,1]` inputs.
This module proves the endpoint values, the `[0,1]` range preservation used by
the reference graph typing, and the complement symmetry of `overlay`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- `screen` with a zero foreground is the background. -/
theorem screenQ_zero_left (b : ℚ) : screenQ 0 b = b := by
  unfold screenQ
  ring

/-- `screen` with a unit foreground saturates. -/
theorem screenQ_one_left (b : ℚ) : screenQ 1 b = 1 := by
  unfold screenQ
  ring

/-- `screen` maps `[0,1] × [0,1]` into `[0,1]`. -/
theorem screenQ_range (f b : ℚ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ screenQ f b ∧ screenQ f b ≤ 1 := by
  unfold screenQ
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hb1),
    mul_nonneg hf0 hb0]

/-- `overlay` with a zero background is zero. -/
theorem overlayQ_zero (f : ℚ) : overlayQ f 0 = 0 := by
  norm_num [overlayQ]

/-- `overlay` with a unit background saturates. -/
theorem overlayQ_one (f : ℚ) : overlayQ f 1 = 1 := by
  norm_num [overlayQ]

/-- `overlay` maps `[0,1] × [0,1]` into `[0,1]`. -/
theorem overlayQ_range (f b : ℚ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ overlayQ f b ∧ overlayQ f b ≤ 1 := by
  unfold overlayQ
  by_cases h : b < 1 / 2
  · rw [if_pos h]
    constructor <;> nlinarith
  · rw [if_neg h]
    have hb : 1 / 2 ≤ b := le_of_not_gt h
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hb1),
      mul_nonneg hf0 hb0]

/-- `overlay` is complement-symmetric: swapping foreground/background for their
complements maps the result to the complement. -/
theorem overlayQ_compl (f b : ℚ) :
    overlayQ (1 - f) (1 - b) = 1 - overlayQ f b := by
  rcases lt_trichotomy b (1 / 2) with hb | hb | hb
  · have h1 : ¬ (1 - b < 1 / 2) := by intro h; linarith
    simp only [overlayQ, hb, h1, if_true, if_false]
    ring
  · subst hb
    norm_num [overlayQ]
    ring
  · have h1 : 1 - b < 1 / 2 := by linarith
    have h2 : ¬ b < 1 / 2 := by linarith
    simp only [overlayQ, h1, h2, if_true, if_false]
    ring

end MtlxSpec
