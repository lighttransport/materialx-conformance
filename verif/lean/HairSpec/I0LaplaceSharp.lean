import HairSpec.LogI0UpperSharp
import Mathlib

/-!
# Sharper Laplace lower bound for log-I0

The single-rectangle Laplace estimate is refined from error `1` to `3/4` by
proving `log(π/2) ≤ 1/2` (via a Taylor lower bound on `exp(1/2)`). Combining
with the proved upper side `+1/2` and the small correction shift gives a
two-sided proved residual `≤ 4/5` for `z ≥ 16`, improving on `≤ 2`.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

lemma i0_integrand_integrable (z a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => exp (z * cos θ)) volume a b := by
  exact (by fun_prop : Continuous (fun θ : ℝ => exp (z * cos θ))).intervalIntegrable a b

/-- Laplace lower estimate: `log I₀(z) ≥ z − log(2πz)/2 − 1` for `z ≥ 1`. -/
theorem log_hairBesselI0_laplace_lower_sharp {z : ℝ} (hz : 1 ≤ z) :
    z - Real.log (2 * π * z) / 2 - (3 : ℝ) / 4 ≤ Real.log (hairBesselI0 z) := by
  have hzpos : 0 < z := by linarith
  let a : ℝ := 1 / Real.sqrt z
  have hsqrpos : 0 < Real.sqrt z := Real.sqrt_pos.2 hzpos
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_le_one : a ≤ 1 := by
    dsimp [a]
    rw [div_le_iff₀ hsqrpos]
    nlinarith [(Real.one_le_sqrt).2 hz]
  have ha_le_pi : a ≤ π := by linarith [Real.pi_gt_three]
  have hsub : ∫ θ in (-a)..a, exp (z * cos θ) ≤ ∫ θ in (-π)..π, exp (z * cos θ) := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall (fun θ => (Real.exp_pos _).le)
    · exact i0_integrand_integrable z (-π) π
  have hconst : ∫ θ in (-a)..a, exp (z - 1 / 2) ≤ ∫ θ in (-a)..a, exp (z * cos θ) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact intervalIntegrable_const
    · exact i0_integrand_integrable z (-a) a
    · intro θ hθ
      have hθsq : θ ^ 2 ≤ a ^ 2 := by
        nlinarith [sq_nonneg (θ - a), sq_nonneg (θ + a), hθ.1, hθ.2]
      have ha_sq : a ^ 2 = 1 / z := by
        dsimp [a]
        rw [div_pow, one_pow, Real.sq_sqrt hzpos.le]
      have hcos : 1 - θ ^ 2 / 2 ≤ cos θ := Real.one_sub_sq_div_two_le_cos
      rw [ha_sq] at hθsq
      have hzθ : z * θ ^ 2 ≤ 1 := by
        rw [mul_comm]
        exact (le_div_iff₀ hzpos).mp hθsq
      have harg : z - 1 / 2 ≤ z * cos θ := by
        nlinarith [hcos, hθsq, hzθ, hzpos]
      exact Real.exp_le_exp.2 harg
  have hconstval : (∫ θ in (-a)..a, exp (z - 1 / 2)) = 2 * a * exp (z - 1 / 2) := by
    rw [intervalIntegral.integral_const]
    simp
    ring
  have hrep := integral_exp_cos_eq z
  have hlow : 2 * a * exp (z - 1 / 2) ≤ 2 * π * hairBesselI0 z := by
    rw [← hconstval]
    calc ∫ θ in (-a)..a, exp (z - 1 / 2) ≤ ∫ θ in (-a)..a, exp (z * cos θ) := hconst
      _ ≤ ∫ θ in (-π)..π, exp (z * cos θ) := hsub
      _ = 2 * π * hairBesselI0 z := hrep
  have hlow' : exp (z - 1 / 2) / (π * Real.sqrt z) ≤ hairBesselI0 z := by
    have hmul := mul_le_mul_of_nonneg_right hlow hsqrpos.le
    dsimp [a] at hmul
    field_simp [hsqrpos.ne'] at hmul
    rw [div_le_iff₀ (by positivity : 0 < π * Real.sqrt z)]
    have hleft : exp ((2 * z - 1) / 2) = exp (z - 1 / 2) := by congr 1; ring
    rw [← hleft]
    nlinarith [hmul]
  have hlog := Real.log_le_log (by positivity : 0 < exp (z - 1 / 2) / (π * Real.sqrt z)) hlow'
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity : π * Real.sqrt z ≠ 0), Real.log_exp,
    Real.log_mul Real.pi_pos.ne' hsqrpos.ne', Real.log_sqrt hzpos.le] at hlog
  have hexphalf : π / 2 ≤ exp (1 / 2 : ℝ) := by
    have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_sub_le_iff] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb ⊢
    nlinarith [Real.pi_lt_d2]
  have hlogpi2 : Real.log (π / 2) ≤ (1 : ℝ) / 2 := by
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (by positivity) hexphalf
  have hlog2piz : Real.log (2 * π * z) = Real.log 2 + Real.log π + Real.log z := by
    rw [Real.log_mul (by positivity : (2 : ℝ) * π ≠ 0) hzpos.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne']
  rw [hlog2piz]
  have hlogpidiv : Real.log (π / 2) = Real.log π - Real.log 2 := by
    rw [Real.log_div Real.pi_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  linarith

/-- The shift between the leading term `z − log(2πz)/2` and the truncation
approximation is at most one for `z ≥ 16`. -/
theorem laplace_shift_le_one_sharp {z : ℝ} (hz : 16 ≤ z) :
    |(z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
      (z - Real.log (2 * π * z) / 2)| ≤ 1 := by
  have hzpos : 0 < z := by linarith
  have hexp1 : (8 : ℝ) / 3 ≤ exp 1 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 10) (by norm_num)
    rw [abs_sub_le_iff] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb ⊢
    linarith
  have hexp2 : 2 * π ≤ exp 2 := by
    rw [show exp 2 = exp 1 * exp 1 by
      rw [← Real.exp_add]
      norm_num]
    nlinarith [hexp1, Real.pi_lt_d2]
  have hlog2pi : Real.log (2 * π) ≤ 2 := by
    exact (Real.log_le_iff_le_exp (by positivity : 0 < 2 * π)).2 hexp2
  have hsmall : (1 / (8 * z) + 1 / (16 * z ^ 2) : ℝ) ≥ 0 := by positivity
  have hdiff : (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
      (z - Real.log (2 * π * z) / 2) =
      (1 / (8 * z) + 1 / (16 * z ^ 2)) := by ring
  rw [hdiff, abs_of_nonneg hsmall]
  have h8z : 128 ≤ 8 * z := by nlinarith
  have hle1 : (1 : ℝ) / (8 * z) ≤ 1 / 128 :=
    one_div_le_one_div_of_le (by norm_num) h8z
  have hzsq : 256 ≤ z ^ 2 := by nlinarith [sq_nonneg (z - 16)]
  have h16 : 4096 ≤ 16 * z ^ 2 := by nlinarith
  have hle2 : (1 : ℝ) / (16 * z ^ 2) ≤ 1 / 4096 :=
    one_div_le_one_div_of_le (by norm_num) h16
  norm_num at hle1 hle2 ⊢
  nlinarith

/-- Two-sided proved residual ≤ 2 at `z ≥ 16`, vastly tighter than the
earlier `≤ 8`. -/
theorem log_hairBesselI0_residual_sharp {z : ℝ} (hz : 16 ≤ z) :
    |Real.log (hairBesselI0 z) -
      (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤ (4 : ℝ) / 5 := by
  have hlow := log_hairBesselI0_laplace_lower_sharp (by linarith : 1 ≤ z)
  have hupp := log_hairBesselI0_upper_sharp hz
  have hshift0 := laplace_shift_le_one_sharp hz
  have hdiff : (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
      (z - Real.log (2 * π * z) / 2) =
      (1 / (8 * z) + 1 / (16 * z ^ 2)) := by ring
  have hsmall_nonneg : (0 : ℝ) ≤ 1 / (8 * z) + 1 / (16 * z ^ 2) := by positivity
  have hshift : (1 / (8 * z) + 1 / (16 * z ^ 2) : ℝ) ≤ (1 : ℝ) / 100 := by
    have h8z : 128 ≤ 8 * z := by nlinarith
    have hle1 : (1 : ℝ) / (8 * z) ≤ 1 / 128 :=
      one_div_le_one_div_of_le (by norm_num) h8z
    have hzsq : 256 ≤ z ^ 2 := by nlinarith [sq_nonneg (z - 16)]
    have h16 : 4096 ≤ 16 * z ^ 2 := by nlinarith
    have hle2 : (1 : ℝ) / (16 * z ^ 2) ≤ 1 / 4096 :=
      one_div_le_one_div_of_le (by norm_num) h16
    norm_num at hle1 hle2 ⊢
    nlinarith
  rw [abs_le]
  constructor
  · calc (-((4 : ℝ) / 5)) ≤ -((1 / (8 * z) + 1 / (16 * z ^ 2)) + (3 : ℝ) / 4) := by linarith
      _ ≤ Real.log (hairBesselI0 z) -
          (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) := by linarith
  · calc Real.log (hairBesselI0 z) -
          (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))
      ≤ 1 / 2 := by linarith
    _ ≤ (4 : ℝ) / 5 := by norm_num

end HairSpec
