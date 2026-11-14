import MtlxSpec.NoiseRotation
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Log
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Binary32 rounding model and the unified-noise rotation pipeline

SPEC: IEEE 754 binary32 (24-bit significand); MaterialX.StandardNodes.md (unifiednoise)
`fl32` rounds a real to the nearest value with a 24-bit significand and unbounded exponent range
(normal numbers only: overflow and subnormals are outside the model). `fl32_error` proves the
standard bound `|fl32 x - x| <= 2^-24 |x|`. The 2D rotation pipeline of `unifiedRotate2dBinary32`
is then modelled step by step (`j32 = fl j`, `t = fl (j32 - 1)`, `a = fl (90000 t)`,
`rad = fl (fl (a π32) / 180)`, cosine and sine within `εf` of the exact value at `rad`, and the
four products and two sums rounded) and `rot2_binary32_error` bounds its output against the exact
real rotation for **every** jitter and point, with explicit constants. `cosf`/`sinf` are not
correctly rounded in general, so their accuracy `εf` is a parameter.
-/
namespace MtlxSpec
open Real

/-- Binary32 unit roundoff. -/
noncomputable def u32 : ℝ := (2 : ℝ) ^ (-24 : ℤ)

/-- Round to the nearest binary32 value (normal range model). -/
noncomputable def fl32 (x : ℝ) : ℝ :=
  if x = 0 then 0 else
    let ulp : ℝ := (2 : ℝ) ^ (Int.log 2 |x| - 23)
    (round (x / ulp) : ℝ) * ulp

theorem u32_pos : 0 < u32 := by unfold u32; positivity

theorem fl32_error (x : ℝ) : |fl32 x - x| ≤ u32 * |x| := by
  by_cases hx : x = 0
  · simp [fl32, hx]
  · have hx0 : 0 < |x| := abs_pos.mpr hx
    unfold fl32
    rw [if_neg hx]
    simp only
    set e := Int.log 2 |x| with he
    have hulp : 0 < (2 : ℝ) ^ (e - 23) := by positivity
    have h2e : (2 : ℝ) ^ e ≤ |x| := Int.zpow_log_le_self (by norm_num) hx0
    have hround : |(round (x / (2 : ℝ) ^ (e - 23)) : ℝ) - x / (2 : ℝ) ^ (e - 23)| ≤ 1 / 2 :=
      by rw [abs_sub_comm]; exact abs_sub_round _
    calc |(round (x / (2 : ℝ) ^ (e - 23)) : ℝ) * (2 : ℝ) ^ (e - 23) - x|
        = |(round (x / (2 : ℝ) ^ (e - 23)) : ℝ) - x / (2 : ℝ) ^ (e - 23)| * (2 : ℝ) ^ (e - 23) := by
          rw [← abs_of_pos hulp, ← abs_mul, abs_of_pos hulp]
          congr 1; field_simp
      _ ≤ 1 / 2 * (2 : ℝ) ^ (e - 23) := mul_le_mul_of_nonneg_right hround hulp.le
      _ = (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ e := by
          rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
          have : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
          rw [this, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
          congr 1; ring
      _ ≤ u32 * |x| := by
          unfold u32
          exact mul_le_mul_of_nonneg_left h2e (by positivity)

theorem u32_le : u32 ≤ 1 / 1000 := by unfold u32; norm_num

theorem fl32_abs_le (x : ℝ) : |fl32 x| ≤ (1 + u32) * |x| := by
  have h := fl32_error x
  have := abs_sub_abs_le_abs_sub (fl32 x) x
  linarith

/-- Bound on `|rad - a π / 180|` for `rad = fl (fl (a π32) / 180)`. -/
theorem rad_error (a : ℝ) :
    |fl32 (fl32 (a * fl32 π) / 180) - a * π / 180| ≤ (u32 * π / 45) * |a| := by
  have hu := u32_pos
  have hu1 := u32_le
  set p32 := fl32 π with hp32
  set r1 := fl32 (a * p32) with hr1
  have e1 : |fl32 (r1 / 180) - r1 / 180| ≤ u32 * |r1 / 180| := fl32_error _
  have e2 : |r1 - a * p32| ≤ u32 * |a * p32| := fl32_error _
  have e3 : |p32 - π| ≤ u32 * |π| := fl32_error _
  have hπ : 0 < π := Real.pi_pos
  have hp32abs : |p32| ≤ (1 + u32) * π := by
    have := fl32_abs_le π; rwa [abs_of_pos hπ] at this
  have hr1abs : |r1| ≤ (1 + u32) * (|a| * ((1 + u32) * π)) := by
    have h := fl32_abs_le (a * p32)
    rw [abs_mul] at h
    calc |r1| ≤ (1 + u32) * (|a| * |p32|) := h
      _ ≤ _ := by gcongr
  have hsplit : fl32 (r1 / 180) - a * π / 180 =
      (fl32 (r1 / 180) - r1 / 180) + (r1 - a * p32) / 180 + a * (p32 - π) / 180 := by ring
  rw [hsplit]
  have t1 : |fl32 (r1 / 180) - r1 / 180| ≤ u32 * (|r1| / 180) := by
    calc _ ≤ u32 * |r1 / 180| := e1
      _ = _ := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 180)]
  have t2 : |(r1 - a * p32) / 180| ≤ u32 * (|a| * |p32|) / 180 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 180)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [abs_mul] at e2; exact e2
  have t3 : |a * (p32 - π) / 180| ≤ |a| * (u32 * π) / 180 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 180)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [abs_of_pos hπ] at e3
    exact mul_le_mul_of_nonneg_left e3 (abs_nonneg a)
  calc _ ≤ |fl32 (r1 / 180) - r1 / 180| + |(r1 - a * p32) / 180| + |a * (p32 - π) / 180| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ u32 * (|r1| / 180) + u32 * (|a| * |p32|) / 180 + |a| * (u32 * π) / 180 := by
        gcongr
    _ ≤ (u32 * π / 45) * |a| := by
        have hA := abs_nonneg a
        have : u32 * (|r1| / 180) ≤ u32 * ((1 + u32) * (|a| * ((1 + u32) * π))) / 180 := by
          rw [mul_div_assoc']; gcongr
        have h2 : u32 * (|a| * |p32|) / 180 ≤ u32 * (|a| * ((1 + u32) * π)) / 180 := by
          gcongr
        nlinarith [mul_nonneg hA hπ.le, mul_nonneg (mul_nonneg hA hπ.le) hu.le,
          mul_nonneg (mul_nonneg hA hπ.le) (mul_nonneg hu.le hu.le)]

/-- Worst-case angle error of the binary32 pipeline for jitter `|j| ≤ J`. -/
noncomputable def angleErrBound (J : ℝ) : ℝ :=
  (u32 * π / 45) * ((1 + u32) * (90000 * ((1 + u32) * ((1 + u32) * J + 1)))) +
    500 * π * u32 * ((1 + u32) * ((1 + u32) * J + 1) + ((1 + u32) * J + 1) + J)

/-- The angle `rad` computed by the binary32 pipeline is within `angleErrBound J` of the exact
angle `(j - 1) · 90000°` for every jitter with `|j| ≤ J`. -/
theorem unifiedAngle_binary32_error (j J : ℝ) (hJ : |j| ≤ J) :
    |fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180) - unifiedAngle j| ≤
      angleErrBound J := by
  have hu := u32_pos
  have hu1 := u32_le
  set j32 := fl32 j with hj32
  set t := fl32 (j32 - 1) with ht
  set a := fl32 (t * 90000) with ha
  have hj : |j32 - j| ≤ u32 * |j| := fl32_error j
  have ht' : |t - (j32 - 1)| ≤ u32 * |j32 - 1| := fl32_error _
  have ha' : |a - 90000 * t| ≤ u32 * |90000 * t| := by
    have := fl32_error (t * 90000); rw [← ha, mul_comm] at this; exact this
  have hr := rad_error a
  have key := unifiedAngle_pipeline_error j j32 t a _ u32 (u32 * π / 45) hj ht' ha' hr
  -- magnitudes
  have hJ0 : 0 ≤ J := (abs_nonneg j).trans hJ
  have hj32 : |j32| ≤ (1 + u32) * J := (fl32_abs_le j).trans (mul_le_mul_of_nonneg_left hJ (by linarith))
  have hS : |j32 - 1| ≤ (1 + u32) * J + 1 := by
    calc |j32 - 1| ≤ |j32| + 1 := by simpa using abs_sub j32 1
      _ ≤ _ := by linarith
  have hT : |t| ≤ (1 + u32) * ((1 + u32) * J + 1) :=
    (fl32_abs_le _).trans (by gcongr)
  have hA : |a| ≤ (1 + u32) * (90000 * ((1 + u32) * ((1 + u32) * J + 1))) := by
    have h1 : |a| ≤ (1 + u32) * |t * 90000| := fl32_abs_le _
    have h2 : |t * 90000| ≤ 90000 * ((1 + u32) * ((1 + u32) * J + 1)) := by
      rw [abs_mul, show |(90000 : ℝ)| = 90000 by norm_num, mul_comm]
      exact mul_le_mul_of_nonneg_left hT (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  refine key.trans ?_
  unfold angleErrBound
  have hπ := Real.pi_pos
  have c1 : u32 * π / 45 * |a| ≤ u32 * π / 45 *
      ((1 + u32) * (90000 * ((1 + u32) * ((1 + u32) * J + 1)))) := by gcongr
  have c2 : 500 * π * u32 * (|t| + |j32 - 1| + |j|) ≤ 500 * π * u32 *
      ((1 + u32) * ((1 + u32) * J + 1) + ((1 + u32) * J + 1) + J) := by gcongr
  linarith

/-- Error of `fl (fl (fl p · c₁) + σ · fl (fl q · c₂))` against `p c₁ + σ q c₂` for `|σ| = 1`. -/
theorem flcomb_error (p q c1 c2 C σ : ℝ) (hσ : |σ| = 1) (hc1 : |c1| ≤ C) (hc2 : |c2| ≤ C) :
    |fl32 (fl32 (fl32 p * c1) + σ * fl32 (fl32 q * c2)) - (p * c1 + σ * (q * c2))| ≤
      5 * u32 * C * (|p| + |q|) := by
  have hu := u32_pos
  have hu1 := u32_le
  have hC : 0 ≤ C := (abs_nonneg _).trans hc1
  set X := fl32 p with hX
  set Y := fl32 q with hY
  set P1 := fl32 (X * c1) with hP1
  set P2 := fl32 (Y * c2) with hP2
  have hXa : |X| ≤ (1 + u32) * |p| := fl32_abs_le p
  have hYa : |Y| ≤ (1 + u32) * |q| := fl32_abs_le q
  have hXe : |X - p| ≤ u32 * |p| := fl32_error p
  have hYe : |Y - q| ≤ u32 * |q| := fl32_error q
  have hP1e : |P1 - X * c1| ≤ u32 * |X * c1| := fl32_error _
  have hP2e : |P2 - Y * c2| ≤ u32 * |Y * c2| := fl32_error _
  have hXc : |X * c1| ≤ (1 + u32) * |p| * C := by
    rw [abs_mul]; exact mul_le_mul hXa hc1 (abs_nonneg _) (by positivity)
  have hYc : |Y * c2| ≤ (1 + u32) * |q| * C := by
    rw [abs_mul]; exact mul_le_mul hYa hc2 (abs_nonneg _) (by positivity)
  have hP1a : |P1| ≤ (1 + u32) * ((1 + u32) * |p| * C) := (fl32_abs_le _).trans (by gcongr)
  have hP2a : |P2| ≤ (1 + u32) * ((1 + u32) * |q| * C) := (fl32_abs_le _).trans (by gcongr)
  have hOe : |fl32 (P1 + σ * P2) - (P1 + σ * P2)| ≤ u32 * (|P1| + |P2|) := by
    refine (fl32_error _).trans ?_
    apply mul_le_mul_of_nonneg_left _ hu.le
    calc |P1 + σ * P2| ≤ |P1| + |σ * P2| := abs_add_le _ _
      _ = |P1| + |P2| := by rw [abs_mul, hσ, one_mul]
  have hx1 : |X * c1 - p * c1| ≤ u32 * |p| * C := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul hXe hc1 (abs_nonneg _) (by positivity)
  have hy1 : |Y * c2 - q * c2| ≤ u32 * |q| * C := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul hYe hc2 (abs_nonneg _) (by positivity)
  have hsplit : fl32 (P1 + σ * P2) - (p * c1 + σ * (q * c2)) =
      (fl32 (P1 + σ * P2) - (P1 + σ * P2)) + (P1 - X * c1) + σ * (P2 - Y * c2) +
        (X * c1 - p * c1) + σ * (Y * c2 - q * c2) := by ring
  refine (le_of_eq (congrArg abs hsplit)).trans ?_
  have t1 := hOe
  have t2 : |P1 - X * c1| ≤ u32 * ((1 + u32) * |p| * C) := hP1e.trans (by gcongr)
  have t3 : |σ * (P2 - Y * c2)| ≤ u32 * ((1 + u32) * |q| * C) := by
    rw [abs_mul, hσ, one_mul]; exact hP2e.trans (by gcongr)
  have t4 := hx1
  have t5 : |σ * (Y * c2 - q * c2)| ≤ u32 * |q| * C := by rw [abs_mul, hσ, one_mul]; exact hy1
  calc _ ≤ |fl32 (P1 + σ * P2) - (P1 + σ * P2)| + |P1 - X * c1| + |σ * (P2 - Y * c2)| +
        |X * c1 - p * c1| + |σ * (Y * c2 - q * c2)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ 5 * u32 * C * (|p| + |q|) := by
        have hp0 := abs_nonneg p
        have hq0 := abs_nonneg q
        nlinarith [mul_nonneg (mul_nonneg hu.le hC) hp0, mul_nonneg (mul_nonneg hu.le hC) hq0,
          mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) hC) hp0,
          mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) hC) hq0,
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) hu.le) hC) hp0,
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) hu.le) hC) hq0]

/-- **Binary32 2D unified-noise rotation, every jitter and point.** With the angle computed as in
`unifiedRotate2dBinary32`, cosine and sine within `εf` of the exact values at that angle, and every
product and sum rounded to binary32, each rotated coordinate is within
`(|x| + |y|)(angleErrBound J + εf) + 5 u (1 + εf)(|x| + |y|)` of the exact real rotation by
`(j - 1) · 90000°`, whenever `|j| ≤ J`. -/
theorem rot2_binary32_error (j J x y c s εf : ℝ) (hJ : |j| ≤ J)
    (hc : |c - Real.cos (fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180))| ≤ εf)
    (hs : |s - Real.sin (fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180))| ≤ εf) :
    |fl32 (fl32 (fl32 x * c) - fl32 (fl32 y * s)) - (rot2 (unifiedAngle j) x y).1| ≤
        (|x| + |y|) * (angleErrBound J + εf) + 5 * u32 * (1 + εf) * (|x| + |y|) ∧
      |fl32 (fl32 (fl32 x * s) + fl32 (fl32 y * c)) - (rot2 (unifiedAngle j) x y).2| ≤
        (|x| + |y|) * (angleErrBound J + εf) + 5 * u32 * (1 + εf) * (|x| + |y|) := by
  set rad := fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180) with hrad
  have hθ := unifiedAngle_binary32_error j J hJ
  have hεf : 0 ≤ εf := (abs_nonneg _).trans hc
  have hcb : |c| ≤ 1 + εf := by
    have h1 := abs_sub_abs_le_abs_sub c (Real.cos rad)
    have h2 := Real.abs_cos_le_one rad
    linarith
  have hsb : |s| ≤ 1 + εf := by
    have h1 := abs_sub_abs_le_abs_sub s (Real.sin rad)
    have h2 := Real.abs_sin_le_one rad
    linarith
  have h1 := flcomb_error x y c s (1 + εf) (-1) (by simp) hcb hsb
  have h2 := flcomb_error x y s c (1 + εf) 1 (by simp) hsb hcb
  have e1 : fl32 (fl32 x * c) - fl32 (fl32 y * s) = fl32 (fl32 x * c) + (-1) * fl32 (fl32 y * s) := by ring
  rw [e1] at *
  have h1' : |fl32 (fl32 (fl32 x * c) + (-1) * fl32 (fl32 y * s)) - (x * c - y * s)| ≤
      5 * u32 * (1 + εf) * (|x| + |y|) := by
    have := h1
    rw [show x * c + (-1) * (y * s) = x * c - y * s by ring] at this
    rw [e1]
    simpa [mul_assoc] using this
  have h2' : |fl32 (fl32 (fl32 x * s) + fl32 (fl32 y * c)) - (x * s + y * c)| ≤
      5 * u32 * (1 + εf) * (|x| + |y|) := by
    simpa using h2
  have := rot2_error (unifiedAngle j) rad c s x y _ _ (angleErrBound J) εf
    (5 * u32 * (1 + εf) * (|x| + |y|)) hθ hc hs h1'
    (by simpa using h2')
  exact this

/-- For jitter in `[-2, 2]` the worst-case angle error is below `1/400` radian. -/
theorem angleErrBound_two : angleErrBound 2 ≤ 1 / 400 := by
  have hπ : π < 3.15 := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  unfold angleErrBound u32
  have : (2 : ℝ) ^ (-24 : ℤ) = 1 / 16777216 := by norm_num
  rw [this]
  nlinarith [hπ, hπ0]

end MtlxSpec
