import HairSpec.FastKernelBranch
import HairSpec.I0RiccatiSharp4

/-!
# Rigorous fast-kernel error from the Riccati bound

`logI0_asymptotic_three_term_bound` gives `|A₃(z) - log I₀(z)| ≤ 5/(16 z⁴)` for `z ≥ 4`,
where `A₃ = z - log(2πz)/2 + 1/(8z) + 1/(16z²) + 25/(384z³)`.  The hybrid
`hairLogI0Fast3` (three-term asymptote for `z > 4`, exact `log I₀` otherwise; this is
`fast_log_i0` in `tests/hair_fast_compare.py` after adding the `z⁻³` term) is therefore
within `886·10⁻⁶` of `log I₀` for every `z` (`logI0_asymptotic_three_term_bound_sharp`: the
residual is monotone on `[4, ∞)`, so its value at `z = 4` bounds it), and the longitudinal
kernel error is at most `exp(886·10⁻⁶ + 1/128) - 1 < 1 %`, with no measured input.

No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Hybrid log-I₀ with the three-term asymptote. -/
noncomputable def hairLogI0Fast3 (z : ℝ) : ℝ :=
  if 4 < z then z - log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2) + 25 / (384 * z ^ 3)
  else log (hairBesselI0 z)

/-- The hybrid is within `886·10⁻⁶` of `log I₀` for every `z`. -/
theorem hairLogI0Fast3_error (z : ℝ) :
    |hairLogI0Fast3 z - log (hairBesselI0 z)| ≤ (886 : ℝ) / 10 ^ 6 := by
  unfold hairLogI0Fast3
  split_ifs with h
  · exact logI0_asymptotic_three_term_bound_sharp h.le
  · simp only [sub_self, abs_zero]; norm_num

/-- End-to-end rigorous error of the fast longitudinal kernel (three-term hybrid). -/
theorem hairMp_fast_branch3_error {v si ci so co : ℝ} (hv : 0 < v) (hy : 4 ≤ 1 / v) :
    |exp (-(si * so) / v + hairLogI0Fast3 (ci * co / v) - log (2 * v) - (1 / v - log 2)) -
        hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (886 / 10 ^ 6 + 1 / 128) - 1) :=
  hairMp_log_error_sinh hv hy (hairLogI0Fast3_error _)

theorem exp_logI0_add_128_le : exp (886 / 10 ^ 6 + 1 / 128) - 1 ≤ 1 / 100 := by
  have hx : (886 : ℝ) / 10 ^ 6 + 1 / 128 = 86985 / 10000000 := by norm_num
  rw [hx]
  have h := Real.add_one_le_exp (-(86985 / 10000000 : ℝ))
  have hprod : exp (86985 / 10000000 : ℝ) * exp (-(86985 / 10000000 : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (86985 / 10000000 : ℝ)
  nlinarith

/-- The three-term fast kernel is within 1 % relative error (rigorous). -/
theorem hairMp_fast_branch3_error_one_percent {v si ci so co : ℝ} (hv : 0 < v)
    (hy : 4 ≤ 1 / v) :
    |exp (-(si * so) / v + hairLogI0Fast3 (ci * co / v) - log (2 * v) - (1 / v - log 2)) -
        hairMp v si ci so co| ≤ hairMp v si ci so co / 100 := by
  refine (hairMp_fast_branch3_error hv hy).trans ?_
  have hMp : 0 ≤ hairMp v si ci so co := hairMp_nonneg v si ci so co hv
  nlinarith [exp_logI0_add_128_le]

end HairSpec
