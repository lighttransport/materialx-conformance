import MtlxSpec.Binary64Finite

namespace MtlxSpec.Binary64

theorem normal_half_ulp (m : Nat) (hn : m / fractionSize ≠ 0) :
    ulp m / 2 ≤ pow2 (-53) * magnitudeRat m := by
  have hn' : m / 4503599627370496 ≠ 0 := hn
  simp only [ulp, magnitudeRat, hn, hn', ite_false, Nat.cast_add]
  have hp : 0 ≤ pow2 (((m / fractionSize : Nat) : Int) - 1075) := by
    unfold pow2
    positivity
  have hf : 0 ≤ ((m % fractionSize : Nat) : Rat) := by positivity
  have hu : pow2 (-53) = (1 : Rat) / 9007199254740992 := by norm_num [pow2]
  rw [hu]
  norm_num [fractionSize] at hp ⊢
  nlinarith

/-- Relative binary64 rounding error for nonnegative normal results. -/
theorem roundedValue_normal_error (q : Rat) (hq : 0 ≤ q)
    (hf : q < magnitudeRat maxFinite + pow2 970)
    (hn : floorMagnitude q / fractionSize ≠ 0) :
    |roundedValue q - q| ≤ pow2 (-53) * q := by
  rw [roundedValue_error_eq, abs_of_nonneg hq]
  have he := nearestMagnitude_ulp_error q hq hf
  have hm := mul_le_mul_of_nonneg_left (floorMagnitude_spec q hq).2.1
    (by unfold pow2; positivity : 0 ≤ pow2 (-53))
  exact he.trans ((normal_half_ulp _ hn).trans hm)

/-- Global finite binary64 error includes the half-subnormal absolute term. -/
theorem roundedValue_nonneg_error (q : Rat) (hq : 0 ≤ q)
    (hf : q < magnitudeRat maxFinite + pow2 970) :
    |roundedValue q - q| ≤ pow2 (-53) * q + pow2 (-1075) := by
  by_cases hn : floorMagnitude q / fractionSize = 0
  · have hn' : floorMagnitude q / 4503599627370496 = 0 := hn
    have hu : ulp (floorMagnitude q) / 2 = pow2 (-1075) := by
      simp only [ulp, hn', ite_true]
      norm_num [pow2]
      rw [show (1075 : Nat) = 1074 + 1 by decide, pow_succ]
      field_simp
    rw [roundedValue_error_eq, abs_of_nonneg hq]
    have hr := nearestMagnitude_ulp_error q hq hf
    rw [hu] at hr
    exact hr.trans (le_add_of_nonneg_left (mul_nonneg (by unfold pow2; positivity) hq))
  · exact (roundedValue_normal_error q hq hf hn).trans
      (le_add_of_nonneg_right (by unfold pow2; positivity))

/-- Signed finite binary64 error uses the input magnitude for the relative term. -/
theorem roundedValue_error (q : Rat) (hf : |q| < magnitudeRat maxFinite + pow2 970) :
    |roundedValue q - q| ≤ pow2 (-53) * |q| + pow2 (-1075) := by
  have h := roundedValue_nonneg_error |q| (abs_nonneg q) hf
  rw [roundedValue_error_eq, abs_of_nonneg (abs_nonneg q)] at h
  rw [roundedValue_error_eq]
  exact h

end MtlxSpec.Binary64
