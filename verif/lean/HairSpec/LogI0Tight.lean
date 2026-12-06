import HairSpec.LogI0Asymptotic

/-!
# A strictly tighter large-argument log-I0 bound

The existing `log_hairBesselI0_asymptotic` proves error `≤ 10` for `z ≥ 4`.
This additive module tightens the lower estimate for `z ≥ 16` by keeping the
`log 2` gained from `⌊z/2⌋ ≤ z/2`, giving error `≤ 8`. This is a strictly
proved intermediate bound; the measured `≈1.9e-3` residual remains numeric.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Improved lower estimate for `z ≥ 16`. -/
theorem log_hairBesselI0_ge_tight {z : ℝ} (hz : 16 ≤ z) :
    z - Real.log z / 2 - 6 ≤ Real.log (hairBesselI0 z) := by
  have hzpos : 0 < z := by linarith
  have hz8 : 8 ≤ z := by linarith
  set m := Nat.floor (z / 2) with hm
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_le : (m : ℝ) ≤ z / 2 := Nat.floor_le (by linarith : 0 ≤ z / 2)
  have h1 : hairBesselI0 z ≥ exp (z - 4) / (4 * Real.sqrt (m : ℝ)) := by
    simpa [hm] using hairBesselI0_ge_exp_div_sqrt hz8
  have hI0pos : 0 < hairBesselI0 z := hairBesselI0_pos z
  have hdenpos : 0 < 4 * Real.sqrt (m : ℝ) := by positivity
  have hexpdivpos : 0 < exp (z - 4) / (4 * Real.sqrt (m : ℝ)) := by positivity
  have hlog := Real.log_le_log hexpdivpos h1
  rw [Real.log_div (Real.exp_pos (z - 4)).ne' hdenpos.ne', Real.log_exp,
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity : Real.sqrt (m : ℝ) ≠ 0),
    Real.log_sqrt (by positivity : (0 : ℝ) ≤ m)] at hlog
  have hlogm : Real.log (m : ℝ) ≤ Real.log z - Real.log 2 := by
    have hz2pos : 0 < z / 2 := by linarith
    have hle := Real.log_le_log hmpos hm_le
    rw [Real.log_div hzpos.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hle
    exact hle
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    exact this
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [hlog4] at hlog
  nlinarith

/-- The improved leading asymptotic envelope for `z ≥ 16`. -/
theorem log_hairBesselI0_asymptotic_A0_tight {z : ℝ} (hz : 16 ≤ z) :
    |Real.log (hairBesselI0 z) - (z - Real.log z / 2)| ≤ 6 := by
  rw [abs_le]
  constructor
  · linarith [log_hairBesselI0_ge_tight hz]
  · linarith [log_hairBesselI0_le (by linarith : 4 ≤ z)]

/-- Rigorous error `≤ 8` (strictly better than the existing `≤ 10`) for the
fast kernel's `log I₀` approximation at `z ≥ 16`. -/
theorem log_hairBesselI0_asymptotic_tight {z : ℝ} (hz : 16 ≤ z) :
    |Real.log (hairBesselI0 z) -
      (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤ 8 := by
  have hA0 := log_hairBesselI0_asymptotic_A0_tight hz
  have hshift : |(z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
      (z - Real.log z / 2)| ≤ 2 := by
    have hzpos : 0 < z := by linarith
    have hlog2piz : Real.log (2 * π * z) = Real.log (2 * π) + Real.log z := by
      rw [Real.log_mul (by positivity : (2 : ℝ) * π ≠ 0) hzpos.ne']
    rw [hlog2piz]
    have hrewrite :
        (z - (Real.log (2 * π) + Real.log z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
          (z - Real.log z / 2) =
        -(Real.log (2 * π)) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2) := by ring
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this ⊢
      exact this
    have hlogpi : Real.log π ≤ π - 1 := Real.log_le_sub_one_of_pos Real.pi_pos
    have hlog2pi_le : Real.log (2 * π) ≤ 4 := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne']
      nlinarith [Real.pi_lt_four]
    have hsmall_nonneg : (0 : ℝ) ≤ 1 / (8 * z) + 1 / (16 * z ^ 2) := by positivity
    have h8z : 128 ≤ 8 * z := by nlinarith
    have hle1 : (1 : ℝ) / (8 * z) ≤ 1 / 128 :=
      one_div_le_one_div_of_le (by norm_num) h8z
    have hzsq : 256 ≤ z ^ 2 := by nlinarith [sq_nonneg (z - 16)]
    have h16z2 : 4096 ≤ 16 * z ^ 2 := by nlinarith
    have hle2 : (1 : ℝ) / (16 * z ^ 2) ≤ 1 / 4096 :=
      one_div_le_one_div_of_le (by norm_num) h16z2
    have hsmall_le : (1 / (8 * z) + 1 / (16 * z ^ 2) : ℝ) ≤ 2 := by
      norm_num at hle1 hle2 ⊢
      nlinarith
    have hlog2pi_nonneg : 0 ≤ Real.log (2 * π) :=
      Real.log_nonneg (by nlinarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * π)
    rw [hrewrite, abs_le]
    constructor <;> linarith
  calc
    |Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤
        |Real.log (hairBesselI0 z) - (z - Real.log z / 2)| +
          |(z - Real.log z / 2) -
            (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| := by
      have := abs_add_le (Real.log (hairBesselI0 z) - (z - Real.log z / 2))
        ((z - Real.log z / 2) -
          (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)))
      convert this using 2; ring
    _ ≤ 6 + 2 := by
      apply add_le_add hA0
      rw [abs_sub_comm]
      exact hshift
    _ = 8 := by norm_num

end HairSpec
