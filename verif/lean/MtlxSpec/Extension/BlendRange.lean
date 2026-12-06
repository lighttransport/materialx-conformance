import MtlxSpec.Ops
import MtlxSpec.Extension.MixRange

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

/-- A successful blend preserves the foreground length. -/
theorem blend_length (op : ℚ → ℚ → ℚ) (fg bg : Chans) (m : ℚ) (out : Chans)
    (h : blend op fg bg m = some out) : out.length = fg.length := by
  unfold blend at h
  split at h
  · rename_i hlen
    cases h
    rw [List.length_zipWith, hlen, min_self]
  · contradiction

/-- A unit blend returns the operator applied channelwise. -/
theorem blend_mix_one (op : ℚ → ℚ → ℚ) (fg bg : Chans) (h : fg.length = bg.length) :
    blend op fg bg 1 = some (List.zipWith op fg bg) := by
  simp only [blend, h, ↓reduceIte]
  induction fg generalizing bg with
  | nil => cases bg <;> simp_all
  | cons f fs ih =>
    cases bg with
    | nil => simp at h
    | cons b bs => simp [mixQ_one, ih bs (by simpa using h)]

/-- A half blend returns the channelwise arithmetic mean. -/
theorem blend_mix_half (op : ℚ → ℚ → ℚ) (fg bg : Chans) (h : fg.length = bg.length) :
    blend op fg bg (1 / 2) =
      some (List.zipWith (fun f b => (op f b + b) / 2) fg bg) := by
  simp only [blend, h, ↓reduceIte]
  induction fg generalizing bg with
  | nil => cases bg <;> simp_all
  | cons f fs ih =>
    cases bg with
    | nil => simp at h
    | cons b bs =>
      have h' : fs.length = bs.length := by simpa using h
      have htail : List.zipWith (fun f b => mixQ (op f b) b (1 / 2)) fs bs =
          List.zipWith (fun f b => (op f b + b) / 2) fs bs := by
        simpa using ih bs h'
      change some (mixQ (op f b) b (1 / 2) ::
          List.zipWith (fun f b => mixQ (op f b) b (1 / 2)) fs bs) =
        some ((op f b + b) / 2 ::
          List.zipWith (fun f b => (op f b + b) / 2) fs bs)
      rw [mixQ_half, htail]

/-- Right-hand blend endpoint laws. -/
theorem screenQ_zero_right (f : ℚ) : screenQ f 0 = f := by unfold screenQ; ring
theorem screenQ_one_right (f : ℚ) : screenQ f 1 = 1 := by unfold screenQ; ring

/-- Half overlay is the foreground; guarded burn/dodge endpoints. -/
theorem overlayQ_half (f : ℚ) : overlayQ f (1 / 2) = f := by
  norm_num [overlayQ]
  ring

theorem dodgeQ_zero (f : ℚ) : dodgeQ f 0 = 0 := by
  unfold dodgeQ
  split <;> norm_num

theorem burnQ_one (f : ℚ) (hf : f ≠ 0) : burnQ f 1 = 1 := by
  unfold burnQ
  simp [hf]

/-- Guarded burn/dodge endpoint laws on the foreground channel. -/
theorem burnQ_zero (b : ℚ) : burnQ 0 b = 0 := by simp [burnQ]
theorem burnQ_one_left (b : ℚ) : burnQ 1 b = b := by simp [burnQ]
theorem dodgeQ_zero_left (b : ℚ) : dodgeQ 0 b = b := by simp [dodgeQ]
theorem dodgeQ_one_left (b : ℚ) : dodgeQ 1 b = 0 := by simp [dodgeQ]

/-- Overlay on the four binary corners. -/
theorem overlayQ_zero_zero : overlayQ 0 0 = 0 := by norm_num [overlayQ]
theorem overlayQ_one_zero : overlayQ 1 0 = 0 := by norm_num [overlayQ]
theorem overlayQ_zero_one : overlayQ 0 1 = 1 := by norm_num [overlayQ]
theorem overlayQ_one_one : overlayQ 1 1 = 1 := by norm_num [overlayQ]

end MtlxSpec
