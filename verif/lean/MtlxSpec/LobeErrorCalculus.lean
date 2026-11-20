import Mathlib

/-!
SPEC: LightRT `--energy-mode conservative` reserve (doc/validation/certified-albedo.md).

Forward-error calculus for the binary32 lobe evaluation, over the standard rounding
model `fl(r) = r (1 + δ)`, `|δ| ≤ u` (normal range; `u = 2⁻²⁴`).  The model is the
one proved for the executable semantics by `Binary32.mul_global_error` and
friends, apart from the absolute subnormal term `2⁻¹⁵⁰`, which the lobe domain
(all intermediate values above `2⁻¹²⁶`) excludes.

`Rel x xh ε` says that `xh` approximates `x` within relative error `ε`.  Each lemma
turns relative errors of the operands into a relative error of the rounded result.
-/

namespace MtlxSpec.LobeError

/-- Relative approximation. -/
def Rel (x xh ε : ℝ) : Prop := |xh - x| ≤ ε * |x|

/-- One binary32 rounding in the standard model. -/
def Fl (u r rh : ℝ) : Prop := ∃ δ : ℝ, |δ| ≤ u ∧ rh = r * (1 + δ)

lemma Fl.abs_sub {u r rh : ℝ} (h : Fl u r rh) : |rh - r| ≤ u * |r| := by
  obtain ⟨δ, hδ, rfl⟩ := h
  have : r * (1 + δ) - r = r * δ := by ring
  rw [this, abs_mul]; nlinarith [abs_nonneg r]

lemma rel_abs_le {x xh ε : ℝ} (h : Rel x xh ε) : |xh| ≤ (1 + ε) * |x| := by
  have h1 : |xh| ≤ |x| + |xh - x| := by
    calc |xh| = |x + (xh - x)| := by ring_nf
      _ ≤ |x| + |xh - x| := abs_add_le _ _
  unfold Rel at h; linarith

/-- Rounded product. -/
theorem rel_mul {u a b x y xh yh z : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : Rel x xh a) (hy : Rel y yh b) (hz : Fl u (xh * yh) z) :
    Rel (x * y) z ((1 + a) * (1 + b) * (1 + u) - 1) := by
  have hxa := rel_abs_le hx
  have hyb := rel_abs_le hy
  unfold Rel at *
  have h1 := hz.abs_sub
  have hxy : |xh * yh - x * y| ≤ ((1 + a) * b + a) * |x * y| := by
    have : xh * yh - x * y = xh * (yh - y) + (xh - x) * y := by ring
    rw [this]
    calc _ ≤ |xh * (yh - y)| + |(xh - x) * y| := abs_add_le _ _
      _ = |xh| * |yh - y| + |xh - x| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ ((1 + a) * |x|) * (b * |y|) + (a * |x|) * |y| := by
          apply add_le_add
          · exact mul_le_mul hxa hy (abs_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = ((1 + a) * b + a) * |x * y| := by rw [abs_mul]; ring
  have hp : |xh * yh| ≤ (1 + a) * (1 + b) * |x * y| := by
    rw [abs_mul, abs_mul]
    calc |xh| * |yh| ≤ ((1 + a) * |x|) * ((1 + b) * |y|) :=
          mul_le_mul hxa hyb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have : |z - x * y| ≤ |z - xh * yh| + |xh * yh - x * y| := by
    calc |z - x * y| = |(z - xh * yh) + (xh * yh - x * y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left hp hu]

/-- Rounded quotient (denominator error below one). -/
theorem rel_div {u a b x y xh yh z : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b < 1)
    (hy0 : y ≠ 0) (hx : Rel x xh a) (hy : Rel y yh b) (hz : Fl u (xh / yh) z) :
    Rel (x / y) z (((1 + a) * (1 + u) + b - 1) / (1 - b) + 0) := by
  have hxa := rel_abs_le hx
  unfold Rel at *
  have h1 := hz.abs_sub
  have hay : 0 < |y| := abs_pos.mpr hy0
  have hlow : (1 - b) * |y| ≤ |yh| := by
    have : |y| ≤ |yh| + |yh - y| := by
      calc |y| = |yh + (y - yh)| := by ring_nf
        _ ≤ |yh| + |y - yh| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm yh y]
    linarith
  have hb1' : 0 < 1 - b := by linarith
  have hyh : 0 < |yh| := lt_of_lt_of_le (mul_pos hb1' hay) hlow
  have hyh0 : yh ≠ 0 := abs_pos.mp hyh
  have hq : |xh / yh - x / y| ≤ ((a + b) / (1 - b)) * |x / y| := by
    have e : xh / yh - x / y = ((xh - x) * y - x * (yh - y)) / (yh * y) := by
      field_simp; ring
    have hn : |(xh - x) * y - x * (yh - y)| ≤ (a + b) * |x| * |y| := by
      calc _ ≤ |(xh - x) * y| + |x * (yh - y)| := abs_sub _ _
        _ = |xh - x| * |y| + |x| * |yh - y| := by rw [abs_mul, abs_mul]
        _ ≤ (a * |x|) * |y| + |x| * (b * |y|) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
            · exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
        _ = (a + b) * |x| * |y| := by ring
    have hden : 0 < |yh| * |y| := mul_pos hyh hay
    rw [e, abs_div, abs_mul yh y, div_le_iff₀ hden, abs_div]
    have hk : 0 ≤ (a + b) * |x| := mul_nonneg (add_nonneg ha hb) (abs_nonneg x)
    calc |(xh - x) * y - x * (yh - y)| ≤ (a + b) * |x| * |y| := hn
      _ ≤ (a + b) * |x| * |yh| / (1 - b) := by
          rw [le_div_iff₀ hb1']
          nlinarith [mul_le_mul_of_nonneg_left hlow hk]
      _ = (a + b) / (1 - b) * (|x| / |y|) * (|yh| * |y|) := by
          field_simp
  have hq2 : |xh / yh| ≤ ((1 + a) / (1 - b)) * |x / y| := by
    rw [abs_div, abs_div, div_le_iff₀ hyh]
    calc |xh| ≤ (1 + a) * |x| := hxa
      _ = ((1 + a) / (1 - b)) * (|x| / |y|) * ((1 - b) * |y|) := by field_simp
      _ ≤ ((1 + a) / (1 - b)) * (|x| / |y|) * |yh| := by
          have : 0 ≤ ((1 + a) / (1 - b)) * (|x| / |y|) := by
            have : 0 < 1 - b := by linarith
            positivity
          exact mul_le_mul_of_nonneg_left hlow this
  have : |z - x / y| ≤ |z - xh / yh| + |xh / yh - x / y| := by
    calc |z - x / y| = |(z - xh / yh) + (xh / yh - x / y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hc : ((1 + a) * (1 + u) + b - 1) / (1 - b) = u * ((1 + a) / (1 - b)) + (a + b) / (1 - b) := by
    field_simp; ring
  rw [add_zero, hc]
  nlinarith [mul_le_mul_of_nonneg_left hq2 hu]

/-- Rounded sum of nonnegative quantities. -/
theorem rel_add_nonneg {u a b x y xh yh z : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : Rel x xh a) (hy : Rel y yh b)
    (hz : Fl u (xh + yh) z) :
    Rel (x + y) z (max a b + u * (1 + max a b)) := by
  unfold Rel at *
  have h1 := hz.abs_sub
  set m := max a b with hm
  have ham : a ≤ m := le_max_left _ _
  have hbm : b ≤ m := le_max_right _ _
  rw [abs_of_nonneg hx0] at hx
  rw [abs_of_nonneg hy0] at hy
  have hxs : |xh + yh - (x + y)| ≤ m * (x + y) := by
    have : xh + yh - (x + y) = (xh - x) + (yh - y) := by ring
    rw [this]
    calc _ ≤ |xh - x| + |yh - y| := abs_add_le _ _
      _ ≤ a * x + b * y := add_le_add hx hy
      _ ≤ m * x + m * y := by nlinarith
      _ = _ := by ring
  have hsum : |xh + yh| ≤ (1 + m) * (x + y) := by
    have : |xh + yh| ≤ |xh + yh - (x + y)| + |x + y| := by
      calc |xh + yh| = |(xh + yh - (x + y)) + (x + y)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg (add_nonneg hx0 hy0)] at this; nlinarith
  have : |z - (x + y)| ≤ |z - (xh + yh)| + |xh + yh - (x + y)| := by
    calc |z - (x + y)| = |(z - (xh + yh)) + (xh + yh - (x + y))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  rw [abs_of_nonneg (add_nonneg hx0 hy0)]
  nlinarith [mul_le_mul_of_nonneg_left hsum hu]

/-- Rounded square root. -/
theorem rel_sqrt {u a x xh z : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx0 : 0 ≤ x)
    (hx : Rel x xh a) (hz : Fl u (Real.sqrt xh) z) :
    Rel (Real.sqrt x) z (a + u * (1 + a)) := by
  unfold Rel at *
  have h1 := hz.abs_sub
  rw [abs_of_nonneg hx0] at hx
  have hxh0 : 0 ≤ xh := by
    have := (abs_le.mp hx).1
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr ha1)]
  have hsx := Real.sqrt_nonneg x
  have hsxh := Real.sqrt_nonneg xh
  have hd : |Real.sqrt xh - Real.sqrt x| ≤ a * Real.sqrt x := by
    rcases eq_or_lt_of_le hsx with h0 | hpos
    · have hx00 : x = 0 := (Real.sqrt_eq_zero hx0).mp h0.symm
      subst hx00
      have : xh = 0 := abs_nonpos_iff.mp (by simpa using hx)
      simp [this]
    · have hden : 0 < Real.sqrt xh + Real.sqrt x := by linarith
      have hid : Real.sqrt xh - Real.sqrt x = (xh - x) / (Real.sqrt xh + Real.sqrt x) := by
        rw [eq_div_iff hden.ne']
        linear_combination (Real.mul_self_sqrt hxh0) - (Real.mul_self_sqrt hx0)
      rw [hid, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      calc |xh - x| ≤ a * x := hx
        _ = a * Real.sqrt x * Real.sqrt x := by linear_combination (-a) * Real.mul_self_sqrt hx0
        _ ≤ a * Real.sqrt x * (Real.sqrt xh + Real.sqrt x) := by
            have : 0 ≤ a * Real.sqrt x := by positivity
            nlinarith
  have hxhb : Real.sqrt xh ≤ (1 + a) * Real.sqrt x := by
    have : Real.sqrt xh ≤ Real.sqrt x + a * Real.sqrt x := by
      have := (abs_le.mp hd).2; linarith
    linarith
  have : |z - Real.sqrt x| ≤ |z - Real.sqrt xh| + |Real.sqrt xh - Real.sqrt x| := by
    calc |z - Real.sqrt x| = |(z - Real.sqrt xh) + (Real.sqrt xh - Real.sqrt x)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  rw [abs_of_nonneg hsxh] at h1
  rw [abs_of_nonneg hsx]
  nlinarith [mul_le_mul_of_nonneg_left hxhb hu]

end MtlxSpec.LobeError
