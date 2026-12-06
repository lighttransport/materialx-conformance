import HairSpec.LogI0RiccatiFast

/-!
# Sharp `sinh` log-asymptotic error and the resulting kernel bound

For `y ≥ 4`, `y - log 2 - log (sinh y) = -log (1 - e^{-2y})` and `e^{-2y} ≤ e^{-8} ≤ 1/2980`,
so the error is at most `1/2900` (about `3.4e-4`), far below the older `1/128` of
`log_sinh_asymptotic_error`.  Combined with `|A₃ - log I₀| ≤ 886·10⁻⁶`
(`hairLogI0Fast3_error`) this gives a fast longitudinal-kernel relative error of at most
`exp(886·10⁻⁶ + 1/2900) - 1 < 1/800` (about `0.123 %`), with no measured input.

No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Sharp error of the `sinh` log-asymptotic for `y ≥ 4`. -/
theorem log_sinh_asymptotic_error_sharp {y : ℝ} (hy : 4 ≤ y) :
    |y - log 2 - log (sinh y)| ≤ 1 / 2900 := by
  have h8err : exp (-(2 * y)) ≤ exp (-8) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have htiny : exp (-(2 * y)) ≤ 1 / 2980 := h8err.trans exp_neg_eight_le
  have ht0 : 0 ≤ exp (-(2 * y)) := (Real.exp_pos _).le
  have ht1 : 1 - exp (-(2 * y)) > 0 := by linarith
  have hsinh : sinh y = exp y * (1 - exp (-(2 * y))) / 2 := by
    rw [Real.sinh_eq]
    have h : exp (-y) = exp y * exp (-(2 * y)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h]
    ring
  have hlog : log (sinh y) = y + log (1 - exp (-(2 * y))) - log 2 := by
    rw [hsinh, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (Real.exp_pos _).ne' ht1.ne', Real.log_exp]
  rw [hlog]
  have hsimp : y - log 2 - (y + log (1 - exp (-(2 * y))) - log 2)
      = -log (1 - exp (-(2 * y))) := by ring
  rw [hsimp]
  have hlog_le : log (1 - exp (-(2 * y))) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  have hlow : 0 ≤ -log (1 - exp (-(2 * y))) := by linarith
  have hup : -log (1 - exp (-(2 * y))) ≤ exp (-(2 * y)) / (1 - exp (-(2 * y))) := by
    have hinv : -log (1 - exp (-(2 * y))) = log ((1 - exp (-(2 * y)))⁻¹) := by
      rw [Real.log_inv]
    rw [hinv]
    have hbound := Real.log_le_sub_one_of_pos (inv_pos.mpr ht1)
    have heq : (1 - exp (-(2 * y)))⁻¹ - 1
        = exp (-(2 * y)) / (1 - exp (-(2 * y))) := by
      field_simp
      ring
    rwa [heq] at hbound
  have hratio : exp (-(2 * y)) / (1 - exp (-(2 * y))) ≤ 1 / 2900 := by
    rw [div_le_iff₀ ht1]
    nlinarith [htiny, ht0]
  rw [abs_of_nonneg hlow]
  linarith

/-- Composition with a sharp `sinh` term: only the `I₀` log error `ε₁` remains. -/
theorem hairMp_log_error_sinh_sharp {v si ci so co logI0' ε₁ : ℝ} (hv : 0 < v)
    (hy : 4 ≤ 1 / v)
    (h₁ : |logI0' - log (hairBesselI0 (ci * co / v))| ≤ ε₁) :
    |exp (-(si * so) / v + logI0' - log (2 * v) - (1 / v - log 2)) -
        hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (ε₁ + 1 / 2900) - 1) :=
  hairMp_log_error hv h₁ (log_sinh_asymptotic_error_sharp hy)

/-- End-to-end rigorous error of the fast longitudinal kernel (three-term hybrid,
sharp `sinh`): `exp(886·10⁻⁶ + 1/2900) - 1`. -/
theorem hairMp_fast_branch3_error_sharp {v si ci so co : ℝ} (hv : 0 < v) (hy : 4 ≤ 1 / v) :
    |exp (-(si * so) / v + hairLogI0Fast3 (ci * co / v) - log (2 * v) - (1 / v - log 2)) -
        hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (886 / 10 ^ 6 + 1 / 2900) - 1) :=
  hairMp_log_error_sinh_sharp hv hy (hairLogI0Fast3_error _)

theorem exp_logI0_add_2900_le : exp (886 / 10 ^ 6 + 1 / 2900) - 1 ≤ 1 / 800 := by
  have hx : (886 : ℝ) / 10 ^ 6 + 1 / 2900 < 1 / 800 := by norm_num
  have h := Real.add_one_le_exp (-(886 / 10 ^ 6 + 1 / 2900 : ℝ))
  have hprod : exp (886 / 10 ^ 6 + 1 / 2900 : ℝ) * exp (-(886 / 10 ^ 6 + 1 / 2900 : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (886 / 10 ^ 6 + 1 / 2900 : ℝ)
  nlinarith

/-- The fast kernel is within `1/800` (about `0.125 %`) relative error, rigorously. -/
theorem hairMp_fast_branch3_error_sharp_div_800 {v si ci so co : ℝ} (hv : 0 < v)
    (hy : 4 ≤ 1 / v) :
    |exp (-(si * so) / v + hairLogI0Fast3 (ci * co / v) - log (2 * v) - (1 / v - log 2)) -
        hairMp v si ci so co| ≤ hairMp v si ci so co / 800 := by
  refine (hairMp_fast_branch3_error_sharp hv hy).trans ?_
  have hMp : 0 ≤ hairMp v si ci so co := hairMp_nonneg v si ci so co hv
  nlinarith [exp_logI0_add_2900_le]

end HairSpec
