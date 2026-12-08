import MtlxSpec.Binary32Rounding

/-!
# Binary32 rounding with gradual underflow and bounded exponent

`fl32` (`Binary32Rounding`) rounds with an unbounded exponent: it has no subnormal grid and no
overflow, so error bounds proved with it are only valid when every intermediate stays in the
normal range. This module removes that premise for the unified-noise rotation.

* `fl32g` adds gradual underflow: below `2^-126` it rounds to the subnormal grid `2^-149`.
  `fl32g_error` gives the IEEE-style mixed bound `|fl32g x - x| ≤ u |x| + 2^-150`.
* `flcombG_error` and `rot2_binary32g_error` redo the rotation bound for any rounding that
  satisfies such a mixed bound. The subnormal grid adds at most `8 (1 + C) η` to the
  relative error.
* `rot2_intermediate_bound` bounds every rounded intermediate of the rotation by
  `3 (1 + C) (|x| + |y|) + 4 (1 + C) η`. With `|x| + |y| ≤ 2^120` they all stay below `2^124`, far
  from the binary32 overflow threshold `2^128`, so the model never needs the overflow branch.
-/
namespace MtlxSpec
open Real

/-- Half of the smallest binary32 subnormal: the absolute rounding error below `2^-126`. -/
noncomputable def eta32 : ℝ := (2 : ℝ) ^ (-150 : ℤ)

theorem eta32_pos : 0 < eta32 := by unfold eta32; positivity

/-- Binary32 round-to-nearest with gradual underflow (no overflow; see
`rot2_intermediate_bound`). -/
noncomputable def fl32g (x : ℝ) : ℝ :=
  if |x| < (2 : ℝ) ^ (-126 : ℤ) then
    (round (x / (2 : ℝ) ^ (-149 : ℤ)) : ℝ) * (2 : ℝ) ^ (-149 : ℤ)
  else fl32 x

/-- A rounding function with relative error `u32` and absolute error `η`. -/
def MixedRounding (fl : ℝ → ℝ) (η : ℝ) : Prop := ∀ x, |fl x - x| ≤ u32 * |x| + η

theorem fl32_mixed : MixedRounding fl32 0 := fun x => by simpa using fl32_error x

theorem fl32g_error (x : ℝ) : |fl32g x - x| ≤ u32 * |x| + eta32 := by
  unfold fl32g
  split_ifs with h
  · have hg : (0 : ℝ) < (2 : ℝ) ^ (-149 : ℤ) := by positivity
    have hr := abs_sub_round (x / (2 : ℝ) ^ (-149 : ℤ))
    have : (round (x / (2 : ℝ) ^ (-149 : ℤ)) : ℝ) * (2 : ℝ) ^ (-149 : ℤ) - x =
        ((round (x / (2 : ℝ) ^ (-149 : ℤ)) : ℝ) - x / (2 : ℝ) ^ (-149 : ℤ)) *
          (2 : ℝ) ^ (-149 : ℤ) := by field_simp
    rw [this, abs_mul, abs_of_pos hg, abs_sub_comm]
    have he : eta32 = (1 / 2) * (2 : ℝ) ^ (-149 : ℤ) := by
      unfold eta32; rw [show (-150 : ℤ) = -1 + -149 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    rw [he]
    have : 0 ≤ u32 * |x| := mul_nonneg u32_pos.le (abs_nonneg x)
    nlinarith
  · have := fl32_error x
    linarith [eta32_pos]

theorem fl32g_mixed : MixedRounding fl32g eta32 := fl32g_error

theorem MixedRounding.abs_le {fl : ℝ → ℝ} {η : ℝ} (h : MixedRounding fl η) (x : ℝ) :
    |fl x| ≤ (1 + u32) * |x| + η := by
  have := h x
  have := abs_sub_abs_le_abs_sub (fl x) x
  linarith

/-- Mixed-error version of `flcomb_error`: `fl (fl (fl p · c₁) + σ fl (fl q · c₂))`
against `p c₁ + σ q c₂`. -/
theorem flcombG_error {fl : ℝ → ℝ} {η : ℝ} (hfl : MixedRounding fl η) (hη : 0 ≤ η)
    (p q c1 c2 C σ : ℝ) (hσ : |σ| = 1) (hc1 : |c1| ≤ C) (hc2 : |c2| ≤ C) :
    |fl (fl (fl p * c1) + σ * fl (fl q * c2)) - (p * c1 + σ * (q * c2))| ≤
      5 * u32 * C * (|p| + |q|) + 8 * (1 + C) * η := by
  have hu := u32_pos
  have hu1 := u32_le
  have hC : 0 ≤ C := (abs_nonneg _).trans hc1
  set X := fl p
  set Y := fl q
  set P1 := fl (X * c1)
  set P2 := fl (Y * c2)
  have hp0 := abs_nonneg p
  have hq0 := abs_nonneg q
  have hXa : |X| ≤ (1 + u32) * |p| + η := hfl.abs_le p
  have hYa : |Y| ≤ (1 + u32) * |q| + η := hfl.abs_le q
  have hXe : |X - p| ≤ u32 * |p| + η := hfl p
  have hYe : |Y - q| ≤ u32 * |q| + η := hfl q
  have hXc : |X * c1| ≤ ((1 + u32) * |p| + η) * C := by
    rw [abs_mul]; exact mul_le_mul hXa hc1 (abs_nonneg _) (by positivity)
  have hYc : |Y * c2| ≤ ((1 + u32) * |q| + η) * C := by
    rw [abs_mul]; exact mul_le_mul hYa hc2 (abs_nonneg _) (by positivity)
  have hP1e : |P1 - X * c1| ≤ u32 * (((1 + u32) * |p| + η) * C) + η :=
    (hfl _).trans (by gcongr)
  have hP2e : |P2 - Y * c2| ≤ u32 * (((1 + u32) * |q| + η) * C) + η :=
    (hfl _).trans (by gcongr)
  have hP1a : |P1| ≤ (1 + u32) * (((1 + u32) * |p| + η) * C) + η :=
    (hfl.abs_le _).trans (by gcongr)
  have hP2a : |P2| ≤ (1 + u32) * (((1 + u32) * |q| + η) * C) + η :=
    (hfl.abs_le _).trans (by gcongr)
  have hOe : |fl (P1 + σ * P2) - (P1 + σ * P2)| ≤ u32 * (|P1| + |P2|) + η := by
    refine (hfl _).trans ?_
    have : |P1 + σ * P2| ≤ |P1| + |P2| := by
      calc |P1 + σ * P2| ≤ |P1| + |σ * P2| := abs_add_le _ _
        _ = |P1| + |P2| := by rw [abs_mul, hσ, one_mul]
    nlinarith
  have hx1 : |X * c1 - p * c1| ≤ (u32 * |p| + η) * C := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul hXe hc1 (abs_nonneg _) (by positivity)
  have hy1 : |Y * c2 - q * c2| ≤ (u32 * |q| + η) * C := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul hYe hc2 (abs_nonneg _) (by positivity)
  have hsplit : fl (P1 + σ * P2) - (p * c1 + σ * (q * c2)) =
      (fl (P1 + σ * P2) - (P1 + σ * P2)) + (P1 - X * c1) + σ * (P2 - Y * c2) +
        (X * c1 - p * c1) + σ * (Y * c2 - q * c2) := by ring
  have t3 : |σ * (P2 - Y * c2)| ≤ u32 * (((1 + u32) * |q| + η) * C) + η := by
    rw [abs_mul, hσ, one_mul]; exact hP2e
  have t5 : |σ * (Y * c2 - q * c2)| ≤ (u32 * |q| + η) * C := by
    rw [abs_mul, hσ, one_mul]; exact hy1
  have htri : |fl (P1 + σ * P2) - (p * c1 + σ * (q * c2))| ≤
      |fl (P1 + σ * P2) - (P1 + σ * P2)| + |P1 - X * c1| + |σ * (P2 - Y * c2)| +
        |X * c1 - p * c1| + |σ * (Y * c2 - q * c2)| := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    gcongr
    refine (abs_add_le _ _).trans ?_
    gcongr
    refine (abs_add_le _ _).trans ?_
    gcongr
    exact abs_add_le _ _
  refine htri.trans ?_
  -- collect: every u²-, u³- and uη-term is absorbed using u ≤ 1/1000
  have hηC := mul_nonneg hη hC
  have hA : u32 * (|P1| + |P2|) ≤ u32 * ((1 + u32) * (((1 + u32) * |p| + η) * C) + η +
      ((1 + u32) * (((1 + u32) * |q| + η) * C) + η)) := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hu.le hC) hp0, mul_nonneg (mul_nonneg hu.le hC) hq0,
    mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) hC) hp0,
    mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) hC) hq0,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) hu.le) hC) hp0,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) hu.le) hC) hq0,
    mul_nonneg hu.le hηC, mul_nonneg (mul_nonneg hu.le hu.le) hηC, mul_nonneg hu.le hη]

/-- Every rounded intermediate of `fl (fl (fl x · c) ± fl (fl y · s))` is bounded by
`3 (1 + C)(|x| + |y|) + 4 (1 + C) η` when `|c|, |s| ≤ C`. -/
theorem rot2_intermediate_bound {fl : ℝ → ℝ} {η : ℝ} (hfl : MixedRounding fl η) (hη : 0 ≤ η)
    (x y c s C σ : ℝ) (hσ : |σ| = 1) (hc : |c| ≤ C) (hs : |s| ≤ C) :
    |fl x| ≤ 3 * (1 + C) * (|x| + |y|) + 4 * (1 + C) * η ∧
    |fl (fl x * c)| ≤ 3 * (1 + C) * (|x| + |y|) + 4 * (1 + C) * η ∧
    |fl (fl (fl x * c) + σ * fl (fl y * s))| ≤ 3 * (1 + C) * (|x| + |y|) + 4 * (1 + C) * η := by
  have hu := u32_pos
  have hu1 := u32_le
  have hC : 0 ≤ C := (abs_nonneg _).trans hc
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  have hX := hfl.abs_le x
  have hY := hfl.abs_le y
  have hXc : |fl x * c| ≤ ((1 + u32) * |x| + η) * C := by
    rw [abs_mul]; exact mul_le_mul hX hc (abs_nonneg _) (by positivity)
  have hYs : |fl y * s| ≤ ((1 + u32) * |y| + η) * C := by
    rw [abs_mul]; exact mul_le_mul hY hs (abs_nonneg _) (by positivity)
  have hP1 : |fl (fl x * c)| ≤ (1 + u32) * (((1 + u32) * |x| + η) * C) + η :=
    (hfl.abs_le _).trans (by gcongr)
  have hP2 : |fl (fl y * s)| ≤ (1 + u32) * (((1 + u32) * |y| + η) * C) + η :=
    (hfl.abs_le _).trans (by gcongr)
  have hsum : |fl (fl x * c) + σ * fl (fl y * s)| ≤ |fl (fl x * c)| + |fl (fl y * s)| := by
    calc _ ≤ |fl (fl x * c)| + |σ * fl (fl y * s)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, hσ, one_mul]
  have hO := hfl.abs_le (fl (fl x * c) + σ * fl (fl y * s))
  have hηC := mul_nonneg hη hC
  have hk : 1 + u32 ≤ 1001 / 1000 := by linarith
  have hk0 : 0 ≤ 1 + u32 := by linarith
  have hxC := mul_nonneg hC hx0
  have hyC := mul_nonneg hC hy0
  have q1 : |fl (fl x * c)| ≤ 1001 / 1000 * ((1001 / 1000 * |x| + η) * C) + η :=
    hP1.trans (by gcongr)
  have q2 : |fl (fl y * s)| ≤ 1001 / 1000 * ((1001 / 1000 * |y| + η) * C) + η :=
    hP2.trans (by gcongr)
  have b1 : |fl x| ≤ 3 * (1 + C) * (|x| + |y|) + 4 * (1 + C) * η := by nlinarith
  have b2 : |fl (fl x * c)| ≤ 3 * (1 + C) * (|x| + |y|) + 4 * (1 + C) * η := by nlinarith
  refine ⟨b1, b2, ?_⟩
  have q3 : |fl (fl (fl x * c) + σ * fl (fl y * s))| ≤ 1001 / 1000 *
      (1001 / 1000 * ((1001 / 1000 * |x| + η) * C) + η +
        (1001 / 1000 * ((1001 / 1000 * |y| + η) * C) + η)) + η :=
    hO.trans (by gcongr; exact hsum.trans (add_le_add q1 q2))
  nlinarith

/-- No overflow on the noise domain: with `|x| + |y| ≤ 2^120` and `|c|, |s| ≤ 2`, every
gradual-underflow rounded intermediate of the rotation stays below `2^124 < 2^128`. -/
theorem rot2_no_overflow (x y c s σ : ℝ) (hσ : |σ| = 1) (hc : |c| ≤ 2) (hs : |s| ≤ 2)
    (hxy : |x| + |y| ≤ (2 : ℝ) ^ (120 : ℕ)) :
    |fl32g (fl32g (fl32g x * c) + σ * fl32g (fl32g y * s))| < (2 : ℝ) ^ (124 : ℕ) := by
  have h := (rot2_intermediate_bound fl32g_mixed eta32_pos.le x y c s 2 σ hσ hc hs).2.2
  have he : eta32 ≤ 1 := by unfold eta32; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have : (3 : ℝ) * (1 + 2) * (2 : ℝ) ^ (120 : ℕ) + 4 * (1 + 2) * 1 < (2 : ℝ) ^ (124 : ℕ) := by
    norm_num
  nlinarith

/-- **Binary32 2D unified-noise rotation with gradual underflow.** Same statement as
`rot2_binary32_error`, but the coordinate products and sums are rounded by `fl32g`, which
models the subnormal grid. The subnormal grid adds `8 (2 + εf) 2^-150`. -/
theorem rot2_binary32g_error (j J x y c s εf : ℝ) (hJ : |j| ≤ J)
    (hc : |c - Real.cos (fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180))| ≤ εf)
    (hs : |s - Real.sin (fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180))| ≤ εf) :
    |fl32g (fl32g (fl32g x * c) - fl32g (fl32g y * s)) - (rot2 (unifiedAngle j) x y).1| ≤
        (|x| + |y|) * (angleErrBound J + εf) + (5 * u32 * (1 + εf) * (|x| + |y|) +
          8 * (1 + (1 + εf)) * eta32) ∧
      |fl32g (fl32g (fl32g x * s) + fl32g (fl32g y * c)) - (rot2 (unifiedAngle j) x y).2| ≤
        (|x| + |y|) * (angleErrBound J + εf) + (5 * u32 * (1 + εf) * (|x| + |y|) +
          8 * (1 + (1 + εf)) * eta32) := by
  set rad := fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180)
  have hθ := unifiedAngle_binary32_error j J hJ
  have hcb : |c| ≤ 1 + εf := by
    have h1 := abs_sub_abs_le_abs_sub c (Real.cos rad)
    have h2 := Real.abs_cos_le_one rad
    linarith
  have hsb : |s| ≤ 1 + εf := by
    have h1 := abs_sub_abs_le_abs_sub s (Real.sin rad)
    have h2 := Real.abs_sin_le_one rad
    linarith
  have h1 := flcombG_error fl32g_mixed eta32_pos.le x y c s (1 + εf) (-1) (by simp) hcb hsb
  have h2 := flcombG_error fl32g_mixed eta32_pos.le x y s c (1 + εf) 1 (by simp) hsb hcb
  have h1' : |fl32g (fl32g (fl32g x * c) - fl32g (fl32g y * s)) - (x * c - y * s)| ≤
      5 * u32 * (1 + εf) * (|x| + |y|) + 8 * (1 + (1 + εf)) * eta32 := by
    have e : fl32g (fl32g x * c) - fl32g (fl32g y * s) =
        fl32g (fl32g x * c) + (-1) * fl32g (fl32g y * s) := by ring
    rw [e, show x * c - y * s = x * c + (-1) * (y * s) by ring]
    exact h1
  have h2' : |fl32g (fl32g (fl32g x * s) + fl32g (fl32g y * c)) - (x * s + y * c)| ≤
      5 * u32 * (1 + εf) * (|x| + |y|) + 8 * (1 + (1 + εf)) * eta32 := by
    simpa using h2
  exact rot2_error (unifiedAngle j) rad c s x y _ _ (angleErrBound J) εf _ hθ hc hs h1' h2'

end MtlxSpec
