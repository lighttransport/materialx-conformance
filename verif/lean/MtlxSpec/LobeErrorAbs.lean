import MtlxSpec.LobeErrorCalculus

/-!
Absolute-error companions of `LobeErrorCalculus`, for the Fresnel factors where a
subtraction cancels (`η c - cos θt`, `c - η cos θt`, `1 - F`).  A difference is only
converted to a relative error once a lower bound on its magnitude is known.
-/

namespace MtlxSpec.LobeError

/-- A rounded difference of two relatively approximated operands. -/
theorem abs_sub_round {u a b x y xh yh z : ℝ} (hu : 0 ≤ u)
    (hx : Rel x xh a) (hy : Rel y yh b) (hz : Fl u (xh - yh) z) :
    |z - (x - y)| ≤ (a * |x| + b * |y|) + u * (|x - y| + (a * |x| + b * |y|)) := by
  have h1 := hz.abs_sub
  unfold Rel at hx hy
  have hA : |xh - yh - (x - y)| ≤ a * |x| + b * |y| := by
    have : xh - yh - (x - y) = (xh - x) - (yh - y) := by ring
    rw [this]; exact (abs_sub _ _).trans (add_le_add hx hy)
  have hB : |xh - yh| ≤ |x - y| + (a * |x| + b * |y|) := by
    calc |xh - yh| = |(x - y) + (xh - yh - (x - y))| := by ring_nf
      _ ≤ |x - y| + |xh - yh - (x - y)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have : |z - (x - y)| ≤ |z - (xh - yh)| + |xh - yh - (x - y)| := by
    calc |z - (x - y)| = |(z - (xh - yh)) + (xh - yh - (x - y))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left hB hu]

/-- An absolute error against a lower bound on the magnitude is a relative error. -/
theorem rel_of_abs {x z A L : ℝ} (hL : 0 < L) (hx : L ≤ |x|) (h : |z - x| ≤ A) :
    Rel x z (A / L) := by
  unfold Rel
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  nlinarith [abs_nonneg (z - x)]

/-- A rounded quotient whose numerator has an absolute error and whose denominator is
bounded below and has a relative error below one; the quotient has magnitude at most one. -/
theorem abs_div_round {u A b x y xh yh z L : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A) (hb : 0 ≤ b) (hb1 : b < 1)
    (hL : 0 < L) (hy : L ≤ y) (hxy : |x| ≤ y) (hxe : |xh - x| ≤ A)
    (hyr : Rel y yh b) (hz : Fl u (xh / yh) z) :
    |z - x / y| ≤ (A / L + b) / (1 - b) + u * (1 + (A / L + b) / (1 - b)) := by
  have h1 := hz.abs_sub
  have hy0 : 0 < y := lt_of_lt_of_le hL hy
  have hyr' := hyr
  unfold Rel at hyr'
  rw [abs_of_pos hy0] at hyr'
  have hb1' : 0 < 1 - b := by linarith
  have hyl : (1 - b) * y ≤ yh := by
    have := (abs_le.mp hyr').1; nlinarith
  have hyh : 0 < yh := lt_of_lt_of_le (mul_pos hb1' hy0) hyl
  have hyL : (1 - b) * L ≤ yh := le_trans (mul_le_mul_of_nonneg_left hy hb1'.le) hyl
  have hq : |xh / yh - x / y| ≤ (A / L + b) / (1 - b) := by
    have e : xh / yh - x / y = (xh - x) / yh + x * (y - yh) / (yh * y) := by
      field_simp; ring
    rw [e]
    have t1 : |(xh - x) / yh| ≤ A / ((1 - b) * L) := by
      rw [abs_div, abs_of_pos hyh]
      calc |xh - x| / yh ≤ A / yh := div_le_div_of_nonneg_right hxe hyh.le
        _ ≤ A / ((1 - b) * L) := div_le_div_of_nonneg_left hA (mul_pos hb1' hL) hyL
    have t2 : |x * (y - yh) / (yh * y)| ≤ b / (1 - b) := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hyh hy0), div_le_div_iff₀ (mul_pos hyh hy0) hb1']
      have hd : |y - yh| ≤ b * y := by rw [abs_sub_comm]; exact hyr'
      have h3 : |x| * |y - yh| ≤ y * (b * y) := mul_le_mul hxy hd (abs_nonneg _) hy0.le
      nlinarith [mul_le_mul_of_nonneg_left hyl (mul_nonneg hb hy0.le), mul_nonneg hb hy0.le]
    calc _ ≤ |(xh - x) / yh| + |x * (y - yh) / (yh * y)| := abs_add_le _ _
      _ ≤ A / ((1 - b) * L) + b / (1 - b) := add_le_add t1 t2
      _ = (A / L + b) / (1 - b) := by field_simp
  have hq2 : |xh / yh| ≤ 1 + (A / L + b) / (1 - b) := by
    have hxy1 : |x / y| ≤ 1 := by rw [abs_div, abs_of_pos hy0, div_le_one hy0]; exact hxy
    calc |xh / yh| = |x / y + (xh / yh - x / y)| := by ring_nf
      _ ≤ |x / y| + |xh / yh - x / y| := abs_add_le _ _
      _ ≤ _ := by linarith
  have : |z - x / y| ≤ |z - xh / yh| + |xh / yh - x / y| := by
    calc |z - x / y| = |(z - xh / yh) + (xh / yh - x / y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left hq2 hu]

/-- A rounded square of a value with absolute error `A` and magnitude at most one. -/
theorem abs_square_round {u A r rh w : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A) (hr : |r| ≤ 1)
    (hrh : |rh - r| ≤ A) (hw : Fl u (rh * rh) w) :
    |w - r ^ 2| ≤ A * (2 + A) + u * (1 + A) ^ 2 := by
  have h1 := hw.abs_sub
  have hb : |rh| ≤ 1 + A := by
    calc |rh| = |r + (rh - r)| := by ring_nf
      _ ≤ |r| + |rh - r| := abs_add_le _ _
      _ ≤ _ := by linarith
  have h2 : |rh * rh - r ^ 2| ≤ A * (2 + A) := by
    have : rh * rh - r ^ 2 = (rh - r) * (rh + r) := by ring
    rw [this, abs_mul]
    have : |rh + r| ≤ 2 + A := by
      calc |rh + r| ≤ |rh| + |r| := abs_add_le _ _
        _ ≤ _ := by linarith
    exact mul_le_mul hrh this (abs_nonneg _) hA
  have h3 : |rh * rh| ≤ (1 + A) ^ 2 := by
    rw [abs_mul, ← sq]; nlinarith [abs_nonneg rh]
  have : |w - r ^ 2| ≤ |w - rh * rh| + |rh * rh - r ^ 2| := by
    calc |w - r ^ 2| = |(w - rh * rh) + (rh * rh - r ^ 2)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left h3 hu]

/-- A rounded square of a value with absolute error `A` and magnitude at most `ρ`. -/
theorem abs_square_round_gen {u A ρ r rh w : ℝ} (hu : 0 ≤ u) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hr : |r| ≤ ρ)
    (hrh : |rh - r| ≤ A) (hw : Fl u (rh * rh) w) :
    |w - r ^ 2| ≤ A * (2 * ρ + A) + u * (ρ + A) ^ 2 := by
  have h1 := hw.abs_sub
  have hb : |rh| ≤ ρ + A := by
    calc |rh| = |r + (rh - r)| := by ring_nf
      _ ≤ |r| + |rh - r| := abs_add_le _ _
      _ ≤ _ := by linarith
  have h2 : |rh * rh - r ^ 2| ≤ A * (2 * ρ + A) := by
    have : rh * rh - r ^ 2 = (rh - r) * (rh + r) := by ring
    rw [this, abs_mul]
    have : |rh + r| ≤ 2 * ρ + A := by
      calc |rh + r| ≤ |rh| + |r| := abs_add_le _ _
        _ ≤ _ := by linarith
    exact mul_le_mul hrh this (abs_nonneg _) hA
  have h3 : |rh * rh| ≤ (ρ + A) ^ 2 := by
    rw [abs_mul, ← sq]; nlinarith [abs_nonneg rh]
  have : |w - r ^ 2| ≤ |w - rh * rh| + |rh * rh - r ^ 2| := by
    calc |w - r ^ 2| = |(w - rh * rh) + (rh * rh - r ^ 2)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left h3 hu]

end MtlxSpec.LobeError
