import MtlxSpec.VerifiedPolynomial
import MtlxSpec.VerifiedReduction

namespace MtlxSpec.VerifiedTrig
open Binary32 Real
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- The complete reduced cosine path, including all range reduction errors. -/
theorem cosine_shifted_error (a : Rat) (ha : 0 ≤ a) (hmax : (a:ℝ) ≤ (2:ℝ)^128) :
    let r := (reduceMagnitude a).remainder
    |(value (horner (roundedCoefficients cosineCoefficients) (Binary32.mul r r).bits):ℝ)-
      cos ((a:ℝ)-(phaseInteger a:ℝ)*(π/2))| ≤ (2:ℝ)^(-20:Int) := by
  obtain ⟨hf,hr⟩ := reduceMagnitude_radius a
  have hp := cosine_reduced_error _ hf hr
  have he := reduceMagnitude_error a ha hmax
  have hl := abs_cos_sub_cos_le (value (reduceMagnitude a).remainder:ℝ)
    ((a:ℝ)-(phaseInteger a:ℝ)*(π/2))
  have ht := abs_add_le
    ((value (horner (roundedCoefficients cosineCoefficients)
      (Binary32.mul (reduceMagnitude a).remainder (reduceMagnitude a).remainder).bits):ℝ)-
      cos (value (reduceMagnitude a).remainder:ℝ))
    (cos (value (reduceMagnitude a).remainder:ℝ)-cos ((a:ℝ)-(phaseInteger a:ℝ)*(π/2)))
  rw [sub_add_sub_cancel] at ht
  dsimp
  norm_num at hp he ⊢
  linarith

/-- The complete reduced sine path, including all range reduction errors. -/
theorem sine_shifted_error (a : Rat) (ha : 0 ≤ a) (hmax : (a:ℝ) ≤ (2:ℝ)^128) :
    let r := (reduceMagnitude a).remainder
    |(value (Binary32.mul r (horner (roundedCoefficients sineCoefficients) (Binary32.mul r r).bits)).bits:ℝ)-
      sin ((a:ℝ)-(phaseInteger a:ℝ)*(π/2))| ≤ (2:ℝ)^(-20:Int) := by
  obtain ⟨hf,hr⟩ := reduceMagnitude_radius a
  have hp := sine_reduced_error _ hf hr
  have he := reduceMagnitude_error a ha hmax
  have hl := abs_sin_sub_sin_le (value (reduceMagnitude a).remainder:ℝ)
    ((a:ℝ)-(phaseInteger a:ℝ)*(π/2))
  have ht := abs_add_le
    ((value (Binary32.mul (reduceMagnitude a).remainder (horner (roundedCoefficients sineCoefficients)
      (Binary32.mul (reduceMagnitude a).remainder (reduceMagnitude a).remainder).bits)).bits:ℝ)-
      sin (value (reduceMagnitude a).remainder:ℝ))
    (sin (value (reduceMagnitude a).remainder:ℝ)-sin ((a:ℝ)-(phaseInteger a:ℝ)*(π/2)))
  rw [sub_add_sub_cancel] at ht
  dsimp
  norm_num at hp he ⊢
  linarith

end MtlxSpec.VerifiedTrig
