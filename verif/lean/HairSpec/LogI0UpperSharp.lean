import HairSpec.LogI0Tight

/-!
# A tight upper side of the large-argument log-I0 asymptotic

For `z ≥ 16`, the proved upper inequality improves from
`log I0 ≤ z − log z/2 + 2` to
`log I0 ≤ z − log(2πz)/2 + 1/2`. This uses `⌊z/2⌋ ≥ 7z/16` instead of the
coarser `z/4`, and a rigorous Taylor lower bound on `exp 1 ≥ 16/7`. The lower
side remains the loose `-6` estimate, so this is progress toward, not a proof
of, the measured `≈1.9e-3` residual. No axioms, no `sorry`.
-/

namespace HairSpec

open Real

theorem log_hairBesselI0_upper_sharp {z : ℝ} (hz : 16 ≤ z) :
    Real.log (hairBesselI0 z) ≤ z - Real.log (2 * π * z) / 2 + 1 / 2 := by
  have hzpos : 0 < z := by linarith
  have hI0pos : 0 < hairBesselI0 z := hairBesselI0_pos z
  set m := Nat.floor (z / 2) with hm
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmgt : (m : ℝ) > z / 2 - 1 := by
    have := Nat.lt_floor_add_one (z / 2)
    linarith
  have hmge : (7 : ℝ) * z / 16 ≤ (m : ℝ) := by linarith
  have h1 : hairBesselI0 z ≤ exp z / Real.sqrt (2 * π * (m : ℝ)) := by
    simpa [hm] using hairBesselI0_le_exp_div_sqrt (by linarith : 2 ≤ z)
  have hdenpos : 0 < Real.sqrt (2 * π * (m : ℝ)) := by positivity
  have hlog := Real.log_le_log hI0pos h1
  rw [Real.log_div (Real.exp_pos z).ne' hdenpos.ne', Real.log_exp,
    Real.log_sqrt (by positivity)] at hlog
  have hlogleft : Real.log (2 * π * ((7 : ℝ) * z / 16)) ≤
      Real.log (2 * π * (m : ℝ)) := by
    apply Real.log_le_log (by positivity)
    nlinarith [Real.pi_pos]
  have hexp : (16 : ℝ) / 7 ≤ exp 1 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 6) (by norm_num)
    rw [abs_sub_le_iff] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb ⊢
    linarith
  have hlog16 : Real.log (16 / 7 : ℝ) ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) hexp
  have hlogeq : Real.log (2 * π * ((7 : ℝ) * z / 16)) =
      Real.log (2 * π * z) - Real.log (16 / 7 : ℝ) := by
    have hA : (2 * π * ((7 : ℝ) * z / 16)) * (16 / 7 : ℝ) = 2 * π * z := by ring
    rw [← hA, Real.log_mul (by positivity) (by norm_num : (16 / 7 : ℝ) ≠ 0)]
    ring
  rw [hlogeq] at hlogleft
  linarith

end HairSpec
