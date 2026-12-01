import HairSpec.FastKernelBranch
import HairSpec.I0RiccatiLimit

/-!
# Rigorous fast-kernel error from the Riccati bound

`logI0_asymptotic_three_term_bound` gives `|A₃(z) - log I₀(z)| ≤ 5/(16 z⁴)` for `z ≥ 4`,
where `A₃ = z - log(2πz)/2 + 1/(8z) + 1/(16z²) + 25/(384z³)`.  The hybrid
`hairLogI0Fast3` (three-term asymptote for `z > 4`, exact `log I₀` otherwise; this is
`fast_log_i0` in `tests/hair_fast_compare.py` after adding the `z⁻³` term) is therefore
within `5/4096` of `log I₀` for every `z`, and the longitudinal kernel error is at most
`exp(5/4096 + 1/128) - 1 < 1 %`, with no measured input.

No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Hybrid log-I₀ with the three-term asymptote. -/
noncomputable def hairLogI0Fast3 (z : ℝ) : ℝ :=
  if 4 < z then z - log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2) + 25 / (384 * z ^ 3)
  else log (hairBesselI0 z)

/-- The hybrid is within `5/4096` of `log I₀` for every `z`. -/
theorem hairLogI0Fast3_error (z : ℝ) :
    |hairLogI0Fast3 z - log (hairBesselI0 z)| ≤ (5 : ℝ) / 4096 := by
  unfold hairLogI0Fast3
  split_ifs with h
  · refine (logI0_asymptotic_three_term_bound h.le).trans ?_
    have hz4 : (256 : ℝ) ≤ z ^ 4 := by
      have : (4 : ℝ) ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ (by norm_num) h.le 4
      norm_num at this
      exact this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · simp only [sub_self, abs_zero]; norm_num

/-- End-to-end rigorous error of the fast longitudinal kernel (three-term hybrid). -/
theorem hairMp_fast_branch3_error {v si ci so co : ℝ} (hv : 0 < v) (hy : 4 ≤ 1 / v) :
    |exp (-(si * so) / v + hairLogI0Fast3 (ci * co / v) - log (2 * v) - (1 / v - log 2)) -
        hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (5 / 4096 + 1 / 128) - 1) :=
  hairMp_log_error_sinh hv hy (hairLogI0Fast3_error _)

theorem exp_five_4096_add_128_le : exp (5 / 4096 + 1 / 128) - 1 ≤ 1 / 100 := by
  have hx : (5 : ℝ) / 4096 + 1 / 128 = 37 / 4096 := by norm_num
  rw [hx]
  have h := Real.add_one_le_exp (-(37 / 4096 : ℝ))
  have hprod : exp (37 / 4096 : ℝ) * exp (-(37 / 4096 : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (37 / 4096 : ℝ)
  nlinarith

/-- The three-term fast kernel is within 1 % relative error (rigorous). -/
theorem hairMp_fast_branch3_error_one_percent {v si ci so co : ℝ} (hv : 0 < v)
    (hy : 4 ≤ 1 / v) :
    |exp (-(si * so) / v + hairLogI0Fast3 (ci * co / v) - log (2 * v) - (1 / v - log 2)) -
        hairMp v si ci so co| ≤ hairMp v si ci so co / 100 := by
  refine (hairMp_fast_branch3_error hv hy).trans ?_
  have hMp : 0 ≤ hairMp v si ci so co := hairMp_nonneg v si ci so co hv
  nlinarith [exp_five_4096_add_128_le]

end HairSpec
