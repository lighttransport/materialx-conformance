import HairSpec.I0IntegralRepresentation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Bessel ODE and the `I₁` recurrence

Proves, from the integral representation `I₀(z) = (1/2π)∫ e^{z cos θ}`:

- `hasDerivAt_hairBesselI0`, `hasDerivAt_hairBesselI1`;
- `integral_exp_cos_ode` / `hairBesselI0_ode`: `I₀'' + I₀'/z = I₀`;
- `hairBesselI1`: a concrete model of `I₀'` with the recurrence
  `I₁'(u) = I₀(u) − I₁(u)/u`.

These are the analytic ingredients for the radial-PDE proof of the general
Bessel addition identity. No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory

set_option maxHeartbeats 2000000 in
theorem hasDerivAt_integral_exp_cos (z : ℝ) :
    HasDerivAt (fun z => ∫ θ in (-π)..π, exp (z * cos θ))
      (∫ θ in (-π)..π, cos θ * exp (z * cos θ)) z := by
  have hbdd : ∀ x ∈ Metric.ball z 1, ∀ θ : ℝ,
      ‖cos θ * exp (x * cos θ)‖ ≤ exp (|z| + 1) := by
    intro x hx θ
    have hx' : |x| ≤ |z| + 1 := by
      have hxz : |x - z| < 1 := by simpa [Real.dist_eq] using hx
      have h : |x| = |(x - z) + z| := by ring_nf
      calc |x| = |(x - z) + z| := h
        _ ≤ |x - z| + |z| := abs_add_le _ _
        _ ≤ 1 + |z| := by linarith
        _ = |z| + 1 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have harg : x * cos θ ≤ |x| := by
      calc x * cos θ ≤ |x * cos θ| := le_abs_self _
        _ = |x| * |cos θ| := by rw [abs_mul]
        _ ≤ |x| * 1 := by gcongr; exact Real.abs_cos_le_one θ
        _ = |x| := by ring
    calc |cos θ| * exp (x * cos θ) ≤ 1 * exp (|x|) := by
          apply mul_le_mul (Real.abs_cos_le_one θ) _ (Real.exp_pos _).le (by norm_num)
          rw [Real.exp_le_exp]
          exact harg
      _ ≤ exp (|z| + 1) := by
          rw [one_mul, Real.exp_le_exp]
          exact hx'
  have hmeas : ∀ᶠ x in nhds z, AEStronglyMeasurable (fun θ : ℝ => exp (x * cos θ))
      (volume.restrict (Set.uIoc (-π) π)) := by
    filter_upwards with x
    exact (by fun_prop : Continuous fun θ : ℝ => exp (x * cos θ)).aestronglyMeasurable
  have hInt : IntervalIntegrable (fun θ : ℝ => exp (z * cos θ)) volume (-π) π := by
    have hc : Continuous fun θ : ℝ => exp (z * cos θ) := by fun_prop
    exact hc.intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable (fun θ : ℝ => cos θ * exp (z * cos θ))
      (volume.restrict (Set.uIoc (-π) π)) := by
    have hc : Continuous fun θ : ℝ => cos θ * exp (z * cos θ) := by fun_prop
    exact hc.aestronglyMeasurable
  have hInt' : IntervalIntegrable (fun _ : ℝ => exp (|z| + 1)) volume (-π) π := by
    exact continuous_const.intervalIntegrable _ _
  have hdiff : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-π) π → ∀ x ∈ Metric.ball z 1,
      HasDerivAt (fun x : ℝ => exp (x * cos θ)) (cos θ * exp (x * cos θ)) x := by
    filter_upwards with θ _
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x * cos θ) (cos θ) x := by
      simpa using (hasDerivAt_id x).mul_const (cos θ)
    have h2 := (Real.hasDerivAt_exp (x * cos θ)).comp x h1
    simpa [Function.comp_def, mul_comm] using h2
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-π)) (b := π) (x₀ := z) (s := Metric.ball z 1)
    (F := fun z θ => exp (z * cos θ))
    (F' := fun z θ => cos θ * exp (z * cos θ))
    (bound := fun _ => exp (|z| + 1))
    (Metric.ball_mem_nhds z zero_lt_one) hmeas hInt hmeas'
    (by filter_upwards with t _; exact fun x hx => hbdd x hx t)
    hInt' hdiff).2



theorem hasDerivAt_integral_cos_exp_cos (z : ℝ) :
    HasDerivAt (fun z => ∫ θ in (-π)..π, cos θ * exp (z * cos θ))
      (∫ θ in (-π)..π, cos θ ^ 2 * exp (z * cos θ)) z := by
  have hbdd : ∀ x ∈ Metric.ball z 1, ∀ θ : ℝ,
      ‖cos θ ^ 2 * exp (x * cos θ)‖ ≤ exp (|z| + 1) := by
    intro x hx θ
    have hx' : |x| ≤ |z| + 1 := by
      have hxz : |x - z| < 1 := by simpa [Real.dist_eq] using hx
      have h : |x| = |(x - z) + z| := by ring_nf
      calc |x| = |(x - z) + z| := h
        _ ≤ |x - z| + |z| := abs_add_le _ _
        _ ≤ 1 + |z| := by linarith
        _ = |z| + 1 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hc2 : |cos θ ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.abs_cos_le_one θ, sq_abs (cos θ), abs_nonneg (cos θ)]
    have harg : x * cos θ ≤ |x| := by
      calc x * cos θ ≤ |x * cos θ| := le_abs_self _
        _ = |x| * |cos θ| := by rw [abs_mul]
        _ ≤ |x| * 1 := by gcongr; exact Real.abs_cos_le_one θ
        _ = |x| := by ring
    calc |cos θ ^ 2| * exp (x * cos θ) ≤ 1 * exp (|x|) := by
          apply mul_le_mul hc2 _ (Real.exp_pos _).le (by norm_num)
          rw [Real.exp_le_exp]
          exact harg
      _ ≤ exp (|z| + 1) := by
          rw [one_mul, Real.exp_le_exp]
          exact hx'
  have hmeas : ∀ᶠ x in nhds z, AEStronglyMeasurable
      (fun θ : ℝ => cos θ * exp (x * cos θ)) (volume.restrict (Set.uIoc (-π) π)) := by
    filter_upwards with x
    exact (by fun_prop : Continuous fun θ : ℝ => cos θ * exp (x * cos θ)).aestronglyMeasurable
  have hInt : IntervalIntegrable (fun θ : ℝ => cos θ * exp (z * cos θ)) volume (-π) π := by
    have hc : Continuous fun θ : ℝ => cos θ * exp (z * cos θ) := by fun_prop
    exact hc.intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable (fun θ : ℝ => cos θ ^ 2 * exp (z * cos θ))
      (volume.restrict (Set.uIoc (-π) π)) := by
    have hc : Continuous fun θ : ℝ => cos θ ^ 2 * exp (z * cos θ) := by fun_prop
    exact hc.aestronglyMeasurable
  have hInt' : IntervalIntegrable (fun _ : ℝ => exp (|z| + 1)) volume (-π) π :=
    continuous_const.intervalIntegrable _ _
  have hdiff : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-π) π → ∀ x ∈ Metric.ball z 1,
      HasDerivAt (fun x : ℝ => cos θ * exp (x * cos θ))
        (cos θ ^ 2 * exp (x * cos θ)) x := by
    filter_upwards with θ _
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x * cos θ) (cos θ) x := by
      simpa using (hasDerivAt_id x).mul_const (cos θ)
    have h2 := (Real.hasDerivAt_exp (x * cos θ)).comp x h1
    have h3 : HasDerivAt (fun x : ℝ => cos θ * exp (x * cos θ))
        (cos θ * (exp (x * cos θ) * cos θ)) x :=
      h2.const_mul (cos θ)
    convert h3 using 1
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-π)) (b := π) (x₀ := z) (s := Metric.ball z 1)
    (F := fun z θ => cos θ * exp (z * cos θ))
    (F' := fun z θ => cos θ ^ 2 * exp (z * cos θ))
    (bound := fun _ => exp (|z| + 1))
    (Metric.ball_mem_nhds z zero_lt_one) hmeas hInt hmeas'
    (by filter_upwards with t _; exact fun x hx => hbdd x hx t)
    hInt' hdiff).2



theorem integral_sin_sq_exp (z : ℝ) (hz : z ≠ 0) :
    (∫ θ in (-π)..π, sin θ ^ 2 * exp (z * cos θ)) =
      (1 / z) * ∫ θ in (-π)..π, cos θ * exp (z * cos θ) := by
  have hv : ∀ θ ∈ Set.uIcc (-π) π,
      HasDerivAt (fun θ : ℝ => -exp (z * cos θ) / z) (sin θ * exp (z * cos θ)) θ := by
    intro θ _
    have hc : HasDerivAt (fun θ : ℝ => cos θ) (-sin θ) θ := Real.hasDerivAt_cos θ
    have h1 : HasDerivAt (fun θ : ℝ => z * cos θ) (-z * sin θ) θ := by
      simpa [mul_comm] using hc.const_mul z
    have h2 := (Real.hasDerivAt_exp (z * cos θ)).comp θ h1
    have h3 : HasDerivAt (fun θ => exp (z * cos θ)) (exp (z * cos θ) * (-z * sin θ)) θ := by
      simpa [Function.comp_def] using h2
    have h4 := h3.neg.div_const z
    have h5 : -(exp (z * cos θ) * (-z * sin θ)) / z = sin θ * exp (z * cos θ) := by
      field_simp [hz]
    rw [h5] at h4
    simpa [neg_div] using h4
  have hu : ∀ θ ∈ Set.uIcc (-π) π,
      HasDerivAt (fun θ : ℝ => sin θ) (cos θ) θ := fun θ _ => Real.hasDerivAt_sin θ
  have hu' : IntervalIntegrable (fun θ : ℝ => cos θ) volume (-π) π :=
    Real.continuous_cos.intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun θ : ℝ => sin θ * exp (z * cos θ)) volume (-π) π := by
    have hc : Continuous fun θ : ℝ => sin θ * exp (z * cos θ) := by fun_prop
    exact hc.intervalIntegrable _ _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-π)) (b := π)
    (u := fun θ : ℝ => sin θ) (u' := fun θ : ℝ => cos θ)
    (v := fun θ : ℝ => -exp (z * cos θ) / z)
    (v' := fun θ : ℝ => sin θ * exp (z * cos θ)) hu hv hu' hv'
  -- h : ∫ sin * (sin*exp) = sin π * v π - sin (-π) * v (-π) - ∫ cos * v
  have hzero : sin π * (-exp (z * cos π) / z) - sin (-π) * (-exp (z * cos (-π)) / z) = 0 := by
    rw [Real.sin_pi, Real.sin_neg, Real.sin_pi]
    ring
  rw [hzero, zero_sub] at h
  -- h : ∫ sin * (sin*exp) = -∫ cos * (-exp/z)
  have hneg : (∫ θ in (-π)..π, cos θ * (-exp (z * cos θ) / z)) =
      -(1 / z) * ∫ θ in (-π)..π, cos θ * exp (z * cos θ) := by
    rw [show (fun θ : ℝ => cos θ * (-exp (z * cos θ) / z)) =
        fun θ => -(1 / z) * (cos θ * exp (z * cos θ)) by
      funext θ; ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hneg] at h
  rw [show (fun θ : ℝ => sin θ * (sin θ * exp (z * cos θ))) =
      fun θ => sin θ ^ 2 * exp (z * cos θ) by
    funext θ; ring] at h
  rw [h]
  ring



theorem integral_cos_sq_exp (z : ℝ) :
    (∫ θ in (-π)..π, cos θ ^ 2 * exp (z * cos θ)) =
      (∫ θ in (-π)..π, exp (z * cos θ)) -
        (∫ θ in (-π)..π, sin θ ^ 2 * exp (z * cos θ)) := by
  have hcongr : (fun θ : ℝ => cos θ ^ 2 * exp (z * cos θ)) =
      fun θ => exp (z * cos θ) - sin θ ^ 2 * exp (z * cos θ) := by
    funext θ
    have h : cos θ ^ 2 = 1 - sin θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      linarith
    rw [h]
    ring
  rw [hcongr, intervalIntegral.integral_sub]
  · exact ((by fun_prop : Continuous fun θ : ℝ => exp (z * cos θ))).intervalIntegrable _ _
  · exact ((by fun_prop : Continuous fun θ : ℝ => sin θ ^ 2 * exp (z * cos θ))).intervalIntegrable _ _

theorem integral_exp_cos_ode (z : ℝ) (hz : z ≠ 0) :
    (∫ θ in (-π)..π, cos θ ^ 2 * exp (z * cos θ)) +
      (1 / z) * (∫ θ in (-π)..π, cos θ * exp (z * cos θ)) =
    ∫ θ in (-π)..π, exp (z * cos θ) := by
  rw [integral_cos_sq_exp, integral_sin_sq_exp z hz]
  ring

theorem hairBesselI0_ode (z : ℝ) (hz : z ≠ 0) :
    (1 / (2 * π)) * (∫ θ in (-π)..π, cos θ ^ 2 * exp (z * cos θ)) +
      (1 / z) * ((1 / (2 * π)) * (∫ θ in (-π)..π, cos θ * exp (z * cos θ))) =
    hairBesselI0 z := by
  have hI0 : hairBesselI0 z = (1 / (2 * π)) * ∫ θ in (-π)..π, exp (z * cos θ) := by
    rw [integral_exp_cos_eq]
    field_simp
  rw [hI0, ← integral_exp_cos_ode z hz]
  ring

/-- A concrete model of `I₁ = I₀'` via the integral representation. -/
noncomputable def hairBesselI1 (z : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ θ in (-π)..π, cos θ * exp (z * cos θ)

theorem hasDerivAt_hairBesselI0 (z : ℝ) :
    HasDerivAt hairBesselI0 (hairBesselI1 z) z := by
  have h := hasDerivAt_integral_exp_cos z
  have h2 : HasDerivAt (fun z => (1 / (2 * π)) * ∫ θ in (-π)..π, exp (z * cos θ))
      ((1 / (2 * π)) * ∫ θ in (-π)..π, cos θ * exp (z * cos θ)) z :=
    h.const_mul (1 / (2 * π))
  have hI0 : (fun z => (1 / (2 * π)) * ∫ θ in (-π)..π, exp (z * cos θ)) = hairBesselI0 := by
    funext y
    rw [integral_exp_cos_eq]
    field_simp
  rw [hI0] at h2
  simpa [hairBesselI1] using h2

theorem hasDerivAt_hairBesselI1 (z : ℝ) (hz : z ≠ 0) :
    HasDerivAt hairBesselI1 (hairBesselI0 z - hairBesselI1 z / z) z := by
  have h := hasDerivAt_integral_cos_exp_cos z
  have h2 : HasDerivAt (fun z => (1 / (2 * π)) * ∫ θ in (-π)..π, cos θ * exp (z * cos θ))
      ((1 / (2 * π)) * ∫ θ in (-π)..π, cos θ ^ 2 * exp (z * cos θ)) z :=
    h.const_mul (1 / (2 * π))
  have hode := hairBesselI0_ode z hz
  -- h2 : HasDerivAt I1 (∫cos²/(2π)) z; need derivative = I0 - I1/z
  have hderiv_eq : (1 / (2 * π)) * (∫ θ in (-π)..π, cos θ ^ 2 * exp (z * cos θ)) =
      hairBesselI0 z - hairBesselI1 z / z := by
    have h' := hode
    unfold hairBesselI1
    have hrw : (1 / z) * ((1 / (2 * π)) * ∫ θ in (-π)..π, cos θ * exp (z * cos θ)) =
        ((1 / (2 * π)) * ∫ θ in (-π)..π, cos θ * exp (z * cos θ)) / z := by ring
    rw [hrw] at h'
    linarith
  rw [hderiv_eq] at h2
  unfold hairBesselI1
  exact h2

end HairSpec
