import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import MtlxSpec.Binary32Finite

/-! EXT-SUPPORT: EXT-003 — truncated series of `log2` and `exp2` for the walk's own `powf`.

`lb_log2` and `lb_exp2` in LightRT's `lightbsdf.h` evaluate these polynomials; this file bounds
their truncation (no rounding yet): `log2((1+s)/(1-s))` for `|s| ≤ 1/5` by a degree-9 odd
polynomial, and `2^f` for `|f| ≤ 13/25` by a degree-6 polynomial. -/
namespace MtlxSpec.LightBsdf.Pow
open Real Finset

/-- The odd polynomial `2 (s + s³/3 + s⁵/5 + s⁷/7 + s⁹/9)` of `log((1+s)/(1-s))`. -/
noncomputable def logPoly (s : ℝ) : ℝ :=
  2 * s * (1 + s ^ 2 / 3 + s ^ 4 / 5 + s ^ 6 / 7 + s ^ 8 / 9)

/-- Truncation error of the logarithm series. -/
theorem logPoly_error {s : ℝ} (hs : |s| < 1) :
    |logPoly s - (Real.log (1 + s) - Real.log (1 - s))| ≤ 2 * (|s| ^ 11 / (1 - |s|)) := by
  have hn : |-s| < 1 := by rwa [abs_neg]
  have hA := Real.abs_log_sub_add_sum_range_le hs 10
  have hB := Real.abs_log_sub_add_sum_range_le hn 10
  rw [abs_neg] at hB
  have hid : logPoly s - (Real.log (1 + s) - Real.log (1 - s)) =
      -((∑ i ∈ range 10, (-s) ^ (i + 1) / (i + 1) + Real.log (1 - -s)) -
        (∑ i ∈ range 10, s ^ (i + 1) / (i + 1) + Real.log (1 - s))) := by
    simp only [logPoly, sub_neg_eq_add, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  rw [hid, abs_neg]
  calc _ ≤ |∑ i ∈ range 10, (-s) ^ (i + 1) / (i + 1) + Real.log (1 - -s)| +
        |∑ i ∈ range 10, s ^ (i + 1) / (i + 1) + Real.log (1 - s)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- The same in base two: `2/ln 2` times the polynomial approximates `log₂((1+s)/(1-s))`. -/
theorem logPoly_error_logb {s : ℝ} (hs : |s| < 1) :
    |logPoly s / Real.log 2 - Real.logb 2 ((1 + s) / (1 - s))| ≤
      2 * (|s| ^ 11 / (1 - |s|)) / Real.log 2 := by
  have h1 : 0 < 1 + s := by have := (abs_lt.1 hs).1; linarith
  have h2 : 0 < 1 - s := by have := (abs_lt.1 hs).2; linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : logPoly s / Real.log 2 - Real.logb 2 ((1 + s) / (1 - s)) =
      (logPoly s - (Real.log (1 + s) - Real.log (1 - s))) / Real.log 2 := by
    rw [Real.logb, Real.log_div h1.ne' h2.ne']
    ring
  rw [e, abs_div, abs_of_pos hl]
  exact div_le_div_of_nonneg_right (logPoly_error hs) hl.le

/-- The approximation of `ln 2` the exp2 coefficients are built from. -/
def ln2Approx : ℚ := 287209 / 414355

/-- Coefficient `k` of the exp2 polynomial: `(ln2Approx)^k / k!`. -/
noncomputable def expC (k : ℕ) : ℝ := (ln2Approx : ℝ) ^ k / (k.factorial : ℝ)

/-- The degree-6 polynomial of `2^f` in Horner form. -/
noncomputable def expPoly (f : ℝ) : ℝ :=
  1 + f * (expC 1 + f * (expC 2 + f * (expC 3 + f * (expC 4 + f * (expC 5 + f * expC 6)))))

theorem expPoly_eq_sum (f : ℝ) :
    expPoly f = ∑ m ∈ range 7, ((ln2Approx : ℝ) * f) ^ m / (m.factorial : ℝ) := by
  simp only [expPoly, expC, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

theorem ln2_gap : |(ln2Approx : ℝ) - Real.log 2| ≤ 1 / 10 ^ 10 := by
  have h := Real.log_two_near_10
  have : (ln2Approx : ℝ) = 287209 / 414355 := by norm_num [ln2Approx]
  rw [this, abs_sub_comm]
  exact h

/-- Truncation error of `2^f`, `|f| ≤ 13/25`, below `3 * 2^-23`. -/
theorem expPoly_error {f : ℝ} (hf : |f| ≤ 13 / 25) :
    |expPoly f - (2 : ℝ) ^ f| ≤ 3 * (1 / 2) ^ 23 := by
  have hr : (ln2Approx : ℝ) = 287209 / 414355 := by norm_num [ln2Approx]
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  have hgap := ln2_gap
  have hx : |(ln2Approx : ℝ) * f| ≤ 1 := by
    rw [abs_mul, hr]
    have : |(287209 / 414355 : ℝ)| ≤ 7 / 10 := by norm_num [abs_of_pos]
    nlinarith [abs_nonneg f]
  have hb := Real.exp_bound hx (n := 7) (by norm_num)
  rw [← expPoly_eq_sum] at hb
  have hpow : (2 : ℝ) ^ f = Real.exp (Real.log 2 * f) := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
  -- the two exponents differ by at most 1e-10 * 13/25
  have hd : |(ln2Approx : ℝ) * f - Real.log 2 * f| ≤ 1 / 10 ^ 9 := by
    rw [← sub_mul, abs_mul]
    have : 0 ≤ |f| := abs_nonneg f
    nlinarith
  have hexp : |Real.exp ((ln2Approx : ℝ) * f) - Real.exp (Real.log 2 * f)| ≤ 1 / 10 ^ 8 := by
    have hx1 : |(ln2Approx : ℝ) * f - Real.log 2 * f| ≤ 1 := hd.trans (by norm_num)
    have h1 := Real.abs_exp_sub_one_le hx1
    have e : Real.exp ((ln2Approx : ℝ) * f) - Real.exp (Real.log 2 * f) =
        Real.exp (Real.log 2 * f) * (Real.exp ((ln2Approx : ℝ) * f - Real.log 2 * f) - 1) := by
      rw [mul_sub, ← Real.exp_add]
      simp [mul_one]
    have hE : Real.exp (Real.log 2 * f) ≤ 2 := by
      rw [← hpow]
      calc (2 : ℝ) ^ f ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(abs_le.1 hf).2])
        _ = 2 := Real.rpow_one 2
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : |Real.exp ((ln2Approx : ℝ) * f - Real.log 2 * f) - 1| ≤ 2 / 10 ^ 9 := by
      have := h1.trans (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2))
      linarith
    have := mul_le_mul hE h2 (abs_nonneg _) (by norm_num)
    linarith
  rw [hpow]
  have hq : |expPoly f - Real.exp ((ln2Approx : ℝ) * f)| ≤ 2 * (1 / 2) ^ 23 := by
    have h2 : |(ln2Approx : ℝ) * f| ^ 7 ≤ (7 / 10 * (13 / 25)) ^ 7 := by
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_mul, hr]
      have : |(287209 / 414355 : ℝ)| ≤ 7 / 10 := by norm_num [abs_of_pos]
      exact mul_le_mul this hf (abs_nonneg _) (by norm_num)
    rw [abs_sub_comm]
    refine hb.trans ?_
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    norm_num [Nat.factorial]
  calc |expPoly f - Real.exp (Real.log 2 * f)|
      ≤ |expPoly f - Real.exp ((ln2Approx : ℝ) * f)| +
        |Real.exp ((ln2Approx : ℝ) * f) - Real.exp (Real.log 2 * f)| := abs_sub_le _ _ _
    _ ≤ _ := by norm_num at hq hexp ⊢; linarith

end MtlxSpec.LightBsdf.Pow
