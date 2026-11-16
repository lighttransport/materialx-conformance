import MtlxSpec.VerifiedSinCos
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace MtlxSpec.VerifiedTrig
open Real Set
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2048

noncomputable def hornerReal : List Rat → ℝ → ℝ
  | [], _ => 0
  | c::cs, z => (c:ℝ)+z*hornerReal cs z

/-- Sine's exact degree-13 Taylor polynomial is the chosen Horner polynomial. -/
theorem sine_taylor_identity (x : ℝ) (hx : x ≠ 0) :
    taylorWithinEval sin 13 (uIcc 0 x) 0 x=x*hornerReal sineCoefficients (x*x) := by
  have hi : ∀ n, iteratedDerivWithin n sin (uIcc 0 x) 0=iteratedDeriv n sin 0 := by
    intro n
    apply iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx))
      contDiff_sin.contDiffAt
    exact left_mem_uIcc
  norm_num [taylorWithinEval_succ, taylor_within_zero_eval, hi, hornerReal,sineCoefficients]
  ring

theorem cosine_taylor_identity (x : ℝ) (hx : x ≠ 0) :
    taylorWithinEval cos 14 (uIcc 0 x) 0 x=hornerReal cosineCoefficients (x*x) := by
  have hi : ∀ n, iteratedDerivWithin n cos (uIcc 0 x) 0=iteratedDeriv n cos 0 := by
    intro n
    apply iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx))
      contDiff_cos.contDiffAt
    exact left_mem_uIcc
  norm_num [taylorWithinEval_succ,taylor_within_zero_eval,hi,hornerReal,cosineCoefficients]
  ring

theorem sine_polynomial_error (x : ℝ) (hx : |x| ≤ 4/5) :
    |x*hornerReal sineCoefficients (x*x)-sin x| ≤ (2:ℝ)^(-24:Int)/1024 := by
  by_cases hz : x=0
  · norm_num [hz]
  · obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := sin) (n := 13) (x₀ := 0) (x := x) (Ne.symm hz) contDiff_sin.contDiffOn
    rw [sine_taylor_identity x hz] at he
    calc |x*hornerReal sineCoefficients (x*x)-sin x| = |sin x-x*hornerReal sineCoefficients (x*x)| := abs_sub_comm _ _
         _ = |iteratedDeriv 14 sin y*x^14/(14:Nat).factorial| := by simpa using congrArg abs he
         _ ≤ |x|^14/(14:Nat).factorial := by
           rw [abs_div,abs_mul,abs_pow,Nat.abs_cast]
           have hb := abs_iteratedDeriv_sin_le_one 14 y
           apply div_le_div_of_nonneg_right _ (by positivity)
           simpa using mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg x) 14)
         _ ≤ (4/5:ℝ)^14/(14:Nat).factorial := by gcongr
         _ ≤ (2:ℝ)^(-24:Int)/1024 := by norm_num

theorem cosine_polynomial_error (x : ℝ) (hx : |x| ≤ 4/5) :
    |hornerReal cosineCoefficients (x*x)-cos x| ≤ (2:ℝ)^(-24:Int)/1024 := by
  by_cases hz : x=0
  · norm_num [hz,hornerReal,cosineCoefficients]
  · obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := cos) (n := 14) (x₀ := 0) (x := x) (Ne.symm hz) contDiff_cos.contDiffOn
    rw [cosine_taylor_identity x hz] at he
    calc |hornerReal cosineCoefficients (x*x)-cos x| = |cos x-hornerReal cosineCoefficients (x*x)| := abs_sub_comm _ _
         _ = |iteratedDeriv 15 cos y*x^15/(15:Nat).factorial| := by simpa using congrArg abs he
         _ ≤ |x|^15/(15:Nat).factorial := by
           rw [abs_div,abs_mul,abs_pow,Nat.abs_cast]
           have hb := abs_iteratedDeriv_cos_le_one 15 y
           apply div_le_div_of_nonneg_right _ (by positivity)
           simpa using mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg x) 15)
         _ ≤ (4/5:ℝ)^15/(15:Nat).factorial := by gcongr
         _ ≤ (2:ℝ)^(-24:Int)/1024 := by norm_num

end MtlxSpec.VerifiedTrig
