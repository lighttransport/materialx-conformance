import HairSpec.LogI0GaussianFastTight

/-!
# Hybrid fast log-I₀ (asymptotic for `z > 4`, exact otherwise)

Mirrors `fast_mp` in `tests/hair_fast_compare.py`: the corrected asymptote
`z - log(2πz)/2 + 1/(8z) + 1/(16z²)` is used only for `z > 4`; for `z ≤ 4` the exact
`log I₀` is used. The rigorous log-error is therefore `≤ 1/20` for every `z`
(zero below the switch), and the kernel error is `exp(1/20 + 1/128) - 1`.
-/

namespace HairSpec

open Real

/-- Hybrid log-I₀ used by the fast kernel. -/
noncomputable def hairLogI0Fast (z : ℝ) : ℝ :=
  if 4 < z then z - log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)
  else log (hairBesselI0 z)

/-- The hybrid is within `1/20` of `log I₀` for every `z`. -/
theorem hairLogI0Fast_error (z : ℝ) :
    |hairLogI0Fast z - log (hairBesselI0 z)| ≤ (1 : ℝ) / 20 := by
  unfold hairLogI0Fast
  split_ifs with h
  · exact logI0_asymptotic_corrected_gaussian_four h.le
  · simp

/-- End-to-end rigorous error of the fast longitudinal kernel with the hybrid switch. -/
theorem hairMp_fast_branch_error {v si ci so co : ℝ} (hv : 0 < v) (hy : 4 ≤ 1 / v) :
    |exp (-(si * so) / v + hairLogI0Fast (ci * co / v) - log (2 * v) - (1 / v - log 2)) -
        hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (1 / 20 + 1 / 128) - 1) :=
  hairMp_log_error_sinh hv hy (hairLogI0Fast_error _)

end HairSpec
