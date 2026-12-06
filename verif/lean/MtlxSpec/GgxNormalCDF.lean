import MtlxSpec.GgxNormalCertificate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Radial CDF transport for the normal-view certificate
The square substitution u=t² changes uniform radial-CDF measure du into 2t dt,
including both endpoints. The separate half-vector/solid-angle Jacobian and
reflection/transmission angular adapters are not supplied by this theorem.
-/
namespace MtlxSpec.Certified
open Real Set intervalIntegral Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem square_cdf_integral (power : ℝ → ℝ) :
    (∫ u in (0:ℝ)..1, power (sqrt u)) = ∫ t in (0:ℝ)..1, 2*t*power t := by
  have h := integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := 1) (f := fun t : ℝ => t^2) (f' := fun t => 2*t)
    (g := fun u => power (sqrt u)) (continuous_id.pow 2).continuousOn
    (by
      intro t ht
      convert (hasDerivAt_id t).pow 2 using 1 <;> first | rfl | simp [id_eq])
    (by intro t ht; simp only [min_eq_left zero_le_one,max_eq_right zero_le_one] at ht; linarith [ht.1])
  simp only [zero_pow (by decide : (2:Nat) ≠ 0),one_pow] at h
  rw [← h]
  apply integral_congr
  intro t ht
  have ht0 : 0 ≤ t := by simpa using (show t ∈ Icc (0:ℝ) 1 from by simpa using ht).1
  simp only [Function.comp_apply,sqrt_sq_eq_abs,abs_of_nonneg ht0]
  ring

theorem normalDensity_cdf_integral (alpha eta : ℝ) :
    (∫ u in (0:ℝ)..1, normalGgxJointPower alpha eta (sqrt u)) =
      ∫ t in (0:ℝ)..1, normalGgxJointDensity alpha eta t := by
  simpa only [normalGgxJointDensity] using square_cdf_integral (normalGgxJointPower alpha eta)

theorem normalAlbedoCertificate_cdf_sound (alpha eta : Bits) (stops : List Bits)
    (out : IntegralBounds) (hc : normalAlbedoCertificate alpha eta stops=some out) :
    out.Contains (∫ u in (0:ℝ)..1, normalGgxJointPower (value alpha) (value eta) (sqrt u)) ∧
    (out.upper:ℝ)-(out.lower:ℝ) ≤ (1:ℝ)/5000 := by
  rw [normalDensity_cdf_integral]
  exact normalAlbedoCertificate_sound alpha eta stops out hc

end MtlxSpec.Certified
