import HairSpec.I0LaplaceGaussianZ2
import HairSpec.FastLogError

/-!
# Fast-kernel error from the sharpened `log I₀` residuals

Feeds the proved residuals of `I0LaplaceGaussianSharp2` into
`hairMp_log_error_sinh`:

* plain asymptote, residual `≤ 1/100`: kernel error `exp(1/100 + 1/128) - 1`;
* asymptote with `1/(8z) + 1/(16z²)`, residual `≤ 1/1000`:
  kernel error `exp(1/1000 + 1/128) - 1 ≈ 0.88 %`;
* `z ≥ 4`, corrected asymptote, residual `≤ 1/20`: `exp(1/20 + 1/128) - 1 ≈ 5.9 %`;
* `z ≥ 8`, corrected asymptote, residual `≤ 1/40`: `exp(1/40 + 1/128) - 1 ≈ 3.3 %`.

No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Plain asymptote, `|asym - log I₀| ≤ 1/100` for `z ≥ 16`. -/
theorem logI0_sub_asymptotic_gaussian_tight {z : ℝ} (hz : 16 ≤ z) :
    |(z - log (2 * π * z) / 2) - log (hairBesselI0 z)| ≤ (1 : ℝ) / 100 := by
  rw [abs_sub_comm]
  exact log_hairBesselI0_residual_gaussian_tight hz

/-- Corrected asymptote, `|asym - log I₀| ≤ 1/1000` for `z ≥ 16`. -/
theorem logI0_asymptotic_corrected_gaussian_tight {z : ℝ} (hz : 16 ≤ z) :
    |(z - log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
        log (hairBesselI0 z)| ≤ (1 : ℝ) / 1000 := by
  rw [abs_sub_comm]
  exact log_hairBesselI0_residual_gaussian_corrected hz

/-- Fast longitudinal-kernel error with the plain asymptote and the `1/100` residual. -/
theorem hairMp_log_error_unconditional_gaussian_tight {v si ci so co : ℝ} (hv : 0 < v)
    (hy : 4 ≤ 1 / v) (hz : 16 ≤ ci * co / v) :
    |exp (-(si * so) / v +
        (ci * co / v - log (2 * π * (ci * co / v)) / 2) -
        log (2 * v) - (1 / v - log 2)) - hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (1 / 100 + 1 / 128) - 1) :=
  hairMp_log_error_sinh hv hy (logI0_sub_asymptotic_gaussian_tight hz)

/-- Fast longitudinal-kernel error with the corrected asymptote and the `1/1000` residual. -/
theorem hairMp_log_error_unconditional_gaussian_corrected_tight {v si ci so co : ℝ}
    (hv : 0 < v) (hy : 4 ≤ 1 / v) (hz : 16 ≤ ci * co / v) :
    |exp (-(si * so) / v +
        (ci * co / v - log (2 * π * (ci * co / v)) / 2 +
          1 / (8 * (ci * co / v)) + 1 / (16 * (ci * co / v) ^ 2)) -
        log (2 * v) - (1 / v - log 2)) - hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (1 / 1000 + 1 / 128) - 1) :=
  hairMp_log_error_sinh hv hy (logI0_asymptotic_corrected_gaussian_tight hz)

/-- Corrected asymptote, `|asym - log I₀| ≤ 1/40` for `z ≥ 8`. -/
theorem logI0_asymptotic_corrected_gaussian_eight {z : ℝ} (hz : 8 ≤ z) :
    |(z - log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
        log (hairBesselI0 z)| ≤ (1 : ℝ) / 40 := by
  rw [abs_sub_comm]
  exact log_hairBesselI0_residual_gaussian_corrected_eight hz

/-- Fast longitudinal-kernel error with the corrected asymptote for `z ≥ 8`:
`exp(1/40 + 1/128) - 1 ≈ 3.3 %`. -/
theorem hairMp_log_error_unconditional_gaussian_corrected_eight {v si ci so co : ℝ}
    (hv : 0 < v) (hy : 4 ≤ 1 / v) (hz : 8 ≤ ci * co / v) :
    |exp (-(si * so) / v +
        (ci * co / v - log (2 * π * (ci * co / v)) / 2 +
          1 / (8 * (ci * co / v)) + 1 / (16 * (ci * co / v) ^ 2)) -
        log (2 * v) - (1 / v - log 2)) - hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (1 / 40 + 1 / 128) - 1) :=
  hairMp_log_error_sinh hv hy (logI0_asymptotic_corrected_gaussian_eight hz)

/-- Corrected asymptote, `|asym - log I₀| ≤ 1/20` for `z ≥ 4`. -/
theorem logI0_asymptotic_corrected_gaussian_four {z : ℝ} (hz : 4 ≤ z) :
    |(z - log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
        log (hairBesselI0 z)| ≤ (1 : ℝ) / 20 := by
  rw [abs_sub_comm]
  exact log_hairBesselI0_residual_gaussian_corrected_four hz

/-- Fast longitudinal-kernel error with the corrected asymptote for `z ≥ 4`:
`exp(1/20 + 1/128) - 1 ≈ 5.9 %`. -/
theorem hairMp_log_error_unconditional_gaussian_corrected_four {v si ci so co : ℝ}
    (hv : 0 < v) (hy : 4 ≤ 1 / v) (hz : 4 ≤ ci * co / v) :
    |exp (-(si * so) / v +
        (ci * co / v - log (2 * π * (ci * co / v)) / 2 +
          1 / (8 * (ci * co / v)) + 1 / (16 * (ci * co / v) ^ 2)) -
        log (2 * v) - (1 / v - log 2)) - hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (1 / 20 + 1 / 128) - 1) :=
  hairMp_log_error_sinh hv hy (logI0_asymptotic_corrected_gaussian_four hz)

/-- Corrected asymptote, `|asym - log I₀| ≤ 1/4` for `z ≥ 2`. -/
theorem logI0_asymptotic_corrected_gaussian_z2 {z : ℝ} (hz : 2 ≤ z) :
    |(z - log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
        log (hairBesselI0 z)| ≤ (1 : ℝ) / 4 := by
  rw [abs_sub_comm]
  exact log_hairBesselI0_residual_gaussian_corrected_z2 hz

/-- Fast longitudinal-kernel error with the corrected asymptote for `z ≥ 2`
(`exp(1/4 + 1/128) - 1 ≈ 29 %`; coarse, but it is a rigorous bound where none existed). -/
theorem hairMp_log_error_unconditional_gaussian_corrected_z2 {v si ci so co : ℝ}
    (hv : 0 < v) (hy : 4 ≤ 1 / v) (hz : 2 ≤ ci * co / v) :
    |exp (-(si * so) / v +
        (ci * co / v - log (2 * π * (ci * co / v)) / 2 +
          1 / (8 * (ci * co / v)) + 1 / (16 * (ci * co / v) ^ 2)) -
        log (2 * v) - (1 / v - log 2)) - hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (1 / 4 + 1 / 128) - 1) :=
  hairMp_log_error_sinh hv hy (logI0_asymptotic_corrected_gaussian_z2 hz)

end HairSpec
