import HairSpec.I0LaplaceGaussian
import HairSpec.FastLogError

/-!
# Fast-kernel error from the Gaussian `log I₀` residual

`HairSpec/I0LaplaceGaussian.lean` proves
`|log I₀(z) - (z - log(2πz)/2)| ≤ 1/20` for `z ≥ 16`. This module feeds that
residual into `hairMp_log_error_sinh`, giving the unconditional longitudinal
kernel error `exp(1/20 + 1/128) - 1 ≈ 5.9%` instead of the older, much looser
`exp(10 + 1/128) - 1`.

Both the plain asymptote and the version with the `1/(8z) + 1/(16z²)`
corrections are provided. No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- The Gaussian `log I₀` residual, oriented as the `logI0'` hypothesis of
`hairMp_log_error_sinh`. -/
theorem logI0_sub_asymptotic_gaussian {z : ℝ} (hz : 16 ≤ z) :
    |(z - log (2 * π * z) / 2) - log (hairBesselI0 z)| ≤ (1 : ℝ) / 20 := by
  rw [abs_sub_comm]
  exact log_hairBesselI0_residual_gaussian hz

/-- Same residual with the `1/(8z) + 1/(16z²)` corrections added to the
asymptote; the bound grows by exactly the correction size. -/
theorem logI0_asymptotic_corrected_gaussian {z : ℝ} (hz : 16 ≤ z) :
    |(z - log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
        log (hairBesselI0 z)| ≤
      (1 : ℝ) / 20 + (1 / (8 * z) + 1 / (16 * z ^ 2)) := by
  have hzpos : 0 < z := by linarith
  have h1 := logI0_sub_asymptotic_gaussian hz
  have hδ : 0 ≤ 1 / (8 * z) + 1 / (16 * z ^ 2) := by positivity
  have hsplit : (z - log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
      log (hairBesselI0 z) =
      ((z - log (2 * π * z) / 2) - log (hairBesselI0 z)) +
        (1 / (8 * z) + 1 / (16 * z ^ 2)) := by ring
  rw [hsplit]
  calc |((z - log (2 * π * z) / 2) - log (hairBesselI0 z)) +
        (1 / (8 * z) + 1 / (16 * z ^ 2))|
      ≤ |(z - log (2 * π * z) / 2) - log (hairBesselI0 z)| +
        |1 / (8 * z) + 1 / (16 * z ^ 2)| := abs_add_le _ _
    _ ≤ 1 / 20 + (1 / (8 * z) + 1 / (16 * z ^ 2)) := by
        rw [abs_of_nonneg hδ]
        linarith

/-- Unconditional fast longitudinal-kernel error using the proved `1/20`
log-I₀ residual (plain asymptote, `z ≥ 16`). -/
theorem hairMp_log_error_unconditional_gaussian {v si ci so co : ℝ} (hv : 0 < v)
    (hy : 4 ≤ 1 / v) (hz : 16 ≤ ci * co / v) :
    |exp (-(si * so) / v +
        (ci * co / v - log (2 * π * (ci * co / v)) / 2) -
        log (2 * v) - (1 / v - log 2)) - hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (1 / 20 + 1 / 128) - 1) := by
  apply hairMp_log_error_sinh hv hy
  exact logI0_sub_asymptotic_gaussian hz

/-- Unconditional fast longitudinal-kernel error using the `1/20` residual and
the `1/(8z) + 1/(16z²)` corrections. -/
theorem hairMp_log_error_unconditional_gaussian_corrected {v si ci so co : ℝ}
    (hv : 0 < v) (hy : 4 ≤ 1 / v) (hz : 16 ≤ ci * co / v) :
    |exp (-(si * so) / v +
        (ci * co / v - log (2 * π * (ci * co / v)) / 2 +
          1 / (8 * (ci * co / v)) + 1 / (16 * (ci * co / v) ^ 2)) -
        log (2 * v) - (1 / v - log 2)) - hairMp v si ci so co| ≤
      hairMp v si ci so co *
        (exp (1 / 20 + (1 / (8 * (ci * co / v)) + 1 / (16 * (ci * co / v) ^ 2)) +
          1 / 128) - 1) := by
  apply hairMp_log_error_sinh hv hy
  exact logI0_asymptotic_corrected_gaussian hz

end HairSpec
