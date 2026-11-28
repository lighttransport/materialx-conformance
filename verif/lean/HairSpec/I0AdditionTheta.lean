import HairSpec.I0Addition

/-!
# The longitudinal kernel integral in angle form

The addition identity in the `s = sin θ` variable gives the angle form used by
the spec's longitudinal scattering function `M_p`:

    ∫_{−π/2}^{π/2} cos θ · exp(−sᵢ sin θ / v) · I₀(cᵢ cos θ / v) dθ
      = 2 v sinh(1/v)      (sᵢ² + cᵢ² = 1, v > 0).

This is the exact normalization of `hairMp` (with the `cos θ` solid-angle
Jacobian). No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory

set_option maxHeartbeats 2000000 in
theorem integral_cos_exp_sin_hairBesselI0 (v si ci : ℝ) (hv : 0 < v)
    (hsq : si ^ 2 + ci ^ 2 = 1) :
    (∫ θ in (-(π / 2))..(π / 2),
        cos θ * exp (-(si * sin θ) / v) * hairBesselI0 (ci * cos θ / v)) =
      2 * v * sinh (1 / v) := by
  have hvne : v ≠ 0 := hv.ne'
  set g : ℝ → ℝ := fun s => exp (-(si / v) * s) *
    hairBesselI0 ((ci / v) * Real.sqrt (1 - s ^ 2)) with hg
  have hgc : Continuous g := by
    apply Continuous.mul
    · fun_prop
    · exact continuous_hairBesselI0.comp (by fun_prop)
  have hchange := intervalIntegral.integral_comp_mul_deriv
    (f := sin) (f' := cos) (g := g) (a := -(π / 2)) (b := π / 2)
    (fun x _ => Real.hasDerivAt_sin x) continuousOn_cos hgc
  have h1 : sin (-(π / 2)) = -1 := by
    rw [Real.sin_neg, Real.sin_pi_div_two]
  have h2 : sin (π / 2) = 1 := Real.sin_pi_div_two
  rw [h1, h2] at hchange
  have hleft : (∫ θ in (-(π / 2))..(π / 2),
        cos θ * exp (-(si * sin θ) / v) * hairBesselI0 (ci * cos θ / v)) =
      ∫ θ in (-(π / 2))..(π / 2), (g ∘ sin) θ * cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hmem : θ ∈ Set.Icc (-(π / 2)) (π / 2) := by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2)] at hθ
      exact hθ
    have hcos : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc hmem
    have hsq' : 1 - sin θ ^ 2 = cos θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    simp only [Function.comp_apply, hg]
    rw [hsq', Real.sqrt_sq hcos,
      show -(si * sin θ) / v = -(si / v) * sin θ by field_simp,
      show ci * cos θ / v = ci / v * cos θ by field_simp]
    ring
  rw [hleft, hchange]
  have hF : (∫ x in (-1:ℝ)..1, g x) = hairAddF (si / v) (ci / v) := by
    unfold hairAddF
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hg]
  rw [hF]
  have hcsq : (si / v) ^ 2 + (ci / v) ^ 2 = (1 / v) ^ 2 := by
    rw [div_pow, div_pow, ← add_div, hsq]
    field_simp
  have hcpos : 0 < Real.sqrt ((si / v) ^ 2 + (ci / v) ^ 2) := by
    rw [hcsq]
    exact Real.sqrt_pos.mpr (by positivity)
  rw [hairAddF_eq_sqrt _ _ hcpos, hcsq, Real.sqrt_sq (by positivity)]
  field_simp

end HairSpec
