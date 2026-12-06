import HairSpec.I0IntegralRepresentation
import Mathlib

/-!
# Laplace-method facts for `I₀` used by the Riccati limit

`J(z) = I₀(z)·√(2πz)·e^{-z}` and the `z`-uniform upper/lower cores
(`hairI0LaplaceJ_upper_core`, `hairI0LaplaceJ_lower_core`) that drive
`tendsto_hairI0LaplaceJ` in `I0RiccatiLimit`. Consolidated from the former
`I0LaplaceGaussian*` chain: only the declarations the Riccati proof needs remain.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory Filter
open scoped Topology

theorem cos_le_one_sub_sq_div_two_add_pow_four {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have ht0 : 0 ≤ x / 2 := by linarith
  have hsq1 : (x / 2) ^ 2 ≤ 1 := by nlinarith
  have ha0 : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by nlinarith
  have hsin : x / 2 - (x / 2) ^ 3 / 6 ≤ Real.sin (x / 2) := Real.sin_ge_sub_cube ht0
  have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
    pow_le_pow_left₀ ha0 hsin 2
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    linarith
  have hkey : 2 * (x / 2 - (x / 2) ^ 3 / 6) ^ 2
      = x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 1152 := by ring
  have hx6 : 0 ≤ x ^ 6 / 1152 := by positivity
  nlinarith [hsq, hcos, hkey, hx6]

noncomputable def hairI0LaplaceJ (z : ℝ) : ℝ :=
  Real.sqrt (z / (2 * π)) * ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ))

theorem hairI0LaplaceJ_pos {z : ℝ} (hz : 0 < z) : 0 < hairI0LaplaceJ z := by
  have hsqrt : 0 < Real.sqrt (z / (2 * π)) := by positivity
  have hint : 0 < ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ)) := by
    apply intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (by fun_prop : ContinuousOn (fun θ : ℝ => Real.exp (-z * (1 - Real.cos θ))) (Set.Icc (-π) π))
      (fun θ _ => (Real.exp_pos _).le)
      ⟨0, by constructor <;> linarith [Real.pi_pos], Real.exp_pos _⟩
  exact mul_pos hsqrt hint

theorem log_hairBesselI0_eq_logJ {z : ℝ} (hz : 0 < z) :
    Real.log (hairBesselI0 z) = z - Real.log (2 * π * z) / 2 + Real.log (hairI0LaplaceJ z) := by
  have hrep := integral_exp_cos_eq z
  have hsplit : ∫ θ in (-π)..π, Real.exp (z * Real.cos θ) =
      Real.exp z * ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ)) := by
    have hpoint : ∀ θ, Real.exp (z * Real.cos θ) = Real.exp z * Real.exp (-z * (1 - Real.cos θ)) := by
      intro θ
      have hexp : z * Real.cos θ = z + (-z * (1 - Real.cos θ)) := by ring
      rw [hexp, Real.exp_add]
    rw [intervalIntegral.integral_congr (fun θ _ => hpoint θ)]
    rw [intervalIntegral.integral_const_mul]
  have hmulpos : 0 < Real.sqrt (z / (2 * π)) := by positivity
  have hJdef : hairI0LaplaceJ z = Real.sqrt (z / (2 * π)) *
      ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ)) := rfl
  have h2piI0 : 2 * π * hairBesselI0 z =
      Real.exp z * (hairI0LaplaceJ z / Real.sqrt (z / (2 * π))) := by
    rw [← hrep]
    rw [hsplit]
    rw [hJdef]
    field_simp [hmulpos.ne']
  have hI0pos : 0 < hairBesselI0 z := hairBesselI0_pos z
  have hI0ne : hairBesselI0 z ≠ 0 := hI0pos.ne'
  have hlog2piI0 : Real.log (2 * π * hairBesselI0 z) =
      z + Real.log (hairI0LaplaceJ z) - Real.log (Real.sqrt (z / (2 * π))) := by
    rw [h2piI0]
    rw [Real.log_mul (Real.exp_pos z).ne' (ne_of_gt (div_pos (hairI0LaplaceJ_pos hz) (Real.sqrt_pos.2 (by positivity : 0 < z/(2*π)))))]
    rw [Real.log_exp]
    rw [Real.log_div (hairI0LaplaceJ_pos hz).ne' (by positivity : Real.sqrt (z/(2*π)) ≠ 0)]
    ring
  have hlog2pi : Real.log (2 * π * hairBesselI0 z) = Real.log (2 * π) + Real.log (hairBesselI0 z) := by
    rw [Real.log_mul (by positivity : (2:ℝ)*π ≠ 0) hI0ne]
  rw [hlog2pi] at hlog2piI0
  have hlogsqrt : Real.log (Real.sqrt (z / (2 * π))) = Real.log (2 * π * z) / 2 - Real.log (2 * π) := by
    rw [Real.log_sqrt (by positivity : 0 ≤ z/(2*π))]
    rw [Real.log_div (by positivity : z ≠ 0) (by positivity : (2:ℝ)*π ≠ 0)]
    have hmul : Real.log (2 * π * z) = Real.log (2 * π) + Real.log z := by
      rw [Real.log_mul (by positivity : (2:ℝ)*π ≠ 0) (by positivity : z ≠ 0)]
    linarith [hmul]
  linarith [hlog2piI0, hlogsqrt, hlog2pi]

/-! ## Lower bound: J ≥ 99/100 -/

/-- Tangent line at `x = 1`: valid on `[1, π/2]`, where `cos` is concave. -/
theorem one_sub_cos_ge_tangent {θ : ℝ} (hθ : θ ∈ Set.Icc 1 (π / 2)) :
    (1 - Real.cos 1) + Real.sin 1 * (θ - 1) ≤ 1 - Real.cos θ := by
  set H : ℝ → ℝ := fun t => (1 - Real.cos t) - ((1 - Real.cos 1) + Real.sin 1 * (t - 1)) with hH
  have hderiv : ∀ x : ℝ, deriv H x = Real.sin x - Real.sin 1 := by
    intro x
    have hA : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x := by
      simpa using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)
    have hB : HasDerivAt (fun t : ℝ => (1 - Real.cos 1) + Real.sin 1 * (t - 1)) (Real.sin 1) x := by
      have hlin : HasDerivAt (fun t : ℝ => Real.sin 1 * (t - 1)) (Real.sin 1) x := by
        have h := (hasDerivAt_id x).sub_const (1 : ℝ)
        simpa using h.const_mul (Real.sin 1)
      simpa using hlin.const_add (1 - Real.cos 1)
    exact (hA.sub hB).deriv
  have hmono : MonotoneOn H (Set.Icc 1 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 (π / 2)) (by fun_prop) (by fun_prop) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [hderiv x]
    have hsin : Real.sin 1 ≤ Real.sin x := by
      have h := Real.strictMonoOn_sin
        (show (1 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) by constructor <;> linarith [Real.pi_gt_three])
        (show x ∈ Set.Icc (-(π / 2)) (π / 2) by
          constructor <;> linarith [Real.pi_gt_three, hx.1, hx.2]) hx.1
      exact h.le
    linarith
  have h1 : H 1 = 0 := by simp [hH]
  have hle : H 1 ≤ H θ :=
    hmono (by constructor <;> linarith [Real.pi_gt_three]) hθ hθ.1
  have h0 : 0 ≤ H θ := by simpa [h1] using hle
  simp only [hH] at h0
  linarith

/-- On `[π/2, π]` we have `cos ≤ 0`, hence `1 - cos ≥ 1`. -/
theorem one_sub_cos_ge_one {θ : ℝ} (hθ : θ ∈ Set.Icc (π / 2) π) :
    (1 : ℝ) ≤ 1 - Real.cos θ := by
  have hcos : Real.cos θ ≤ Real.cos (π / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ.2 hθ.1
  have hπ2 : Real.cos (π / 2) = 0 := Real.cos_pi_div_two
  linarith

/-! ## Tail bound -/

/-- The exponential integral `∫₁^{π/2} exp(-c(x-1)) dx` equals
`(1 - exp(-c(π/2-1)))/c`. -/
theorem integral_exp_neg_mul_sub_one {c : ℝ} (hc : 0 < c) :
    ∫ θ in (1 : ℝ)..(π / 2), Real.exp (-c * (θ - 1)) =
      (1 - Real.exp (-c * (π / 2 - 1))) / c := by
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) (π / 2),
      HasDerivAt (fun t : ℝ => -(1 / c) * Real.exp (-c * (t - 1)))
        (Real.exp (-c * (x - 1))) x := by
    intro x _
    have hinner : HasDerivAt (fun t : ℝ => -c * (t - 1)) (-c) x := by
      have h := ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul (-c)
      simpa using h
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-c * (t - 1)))
        (Real.exp (-c * (x - 1)) * (-c)) x := hinner.exp
    have hmul := hexp.const_mul (-(1 / c))
    convert hmul using 1
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-c * (t - 1)))).intervalIntegrable 1 (π / 2))
  rw [h]
  have hf1 : -(1 / c) * Real.exp (-c * (1 - 1)) = -(1 / c) := by simp
  rw [hf1]
  ring

/-- Tail estimate on `[1, π]`: the tangent bound on `[1, π/2]` and the
constant bound on `[π/2, π]`. -/
theorem exp_neg_one_sub_cos_tail {z : ℝ} (hz : 0 < z) :
    ∫ θ in (1 : ℝ)..π, Real.exp (-z * (1 - Real.cos θ)) ≤
      Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) + (π / 2) * Real.exp (-z) := by
  have hpi2 : (1 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
  have hpi2le : (π / 2 : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hsin1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hcpos : 0 < z * Real.sin 1 := mul_pos hz hsin1
  have hcont : Continuous (fun θ : ℝ => Real.exp (-z * (1 - Real.cos θ))) := by fun_prop
  have hsplit : (∫ θ in (1 : ℝ)..π, Real.exp (-z * (1 - Real.cos θ))) =
      (∫ θ in (1 : ℝ)..(π / 2), Real.exp (-z * (1 - Real.cos θ))) +
      (∫ θ in (π / 2)..π, Real.exp (-z * (1 - Real.cos θ))) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 1 (π / 2)) (hcont.intervalIntegrable (π / 2) π)
    exact h.symm
  rw [hsplit]
  have hpiece1 : (∫ θ in (1 : ℝ)..(π / 2), Real.exp (-z * (1 - Real.cos θ))) ≤
      Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) := by
    have hmono : (∫ θ in (1 : ℝ)..(π / 2), Real.exp (-z * (1 - Real.cos θ))) ≤
        ∫ θ in (1 : ℝ)..(π / 2),
          Real.exp (-z * (1 - Real.cos 1)) * Real.exp (-(z * Real.sin 1) * (θ - 1)) := by
      apply intervalIntegral.integral_mono_on hpi2
      · exact hcont.intervalIntegrable 1 (π / 2)
      · exact (by fun_prop : Continuous (fun θ : ℝ =>
          Real.exp (-z * (1 - Real.cos 1)) * Real.exp (-(z * Real.sin 1) * (θ - 1)))).intervalIntegrable 1 (π / 2)
      · intro θ hθ
        have htan := one_sub_cos_ge_tangent hθ
        have h1 : -z * (1 - Real.cos θ) ≤ -z * ((1 - Real.cos 1) + Real.sin 1 * (θ - 1)) := by
          nlinarith [hz, htan]
        calc Real.exp (-z * (1 - Real.cos θ))
            ≤ Real.exp (-z * ((1 - Real.cos 1) + Real.sin 1 * (θ - 1))) := Real.exp_le_exp.2 h1
          _ = Real.exp (-z * (1 - Real.cos 1)) * Real.exp (-(z * Real.sin 1) * (θ - 1)) := by
              rw [← Real.exp_add]
              congr 1
              ring
    have hval := integral_exp_neg_mul_sub_one (c := z * Real.sin 1) hcpos
    have hle : (∫ θ in (1 : ℝ)..(π / 2), Real.exp (-(z * Real.sin 1) * (θ - 1))) ≤
        1 / (z * Real.sin 1) := by
      rw [hval]
      rw [div_le_div_iff_of_pos_right hcpos]
      have hnonneg : 0 ≤ Real.exp (-(z * Real.sin 1) * (π / 2 - 1)) := (Real.exp_pos _).le
      nlinarith [hnonneg]
    calc (∫ θ in (1 : ℝ)..(π / 2), Real.exp (-z * (1 - Real.cos θ)))
        ≤ ∫ θ in (1 : ℝ)..(π / 2),
            Real.exp (-z * (1 - Real.cos 1)) * Real.exp (-(z * Real.sin 1) * (θ - 1)) := hmono
      _ = Real.exp (-z * (1 - Real.cos 1)) *
            ∫ θ in (1 : ℝ)..(π / 2), Real.exp (-(z * Real.sin 1) * (θ - 1)) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ Real.exp (-z * (1 - Real.cos 1)) * (1 / (z * Real.sin 1)) := by
          apply mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) := by ring
  have hpiece2 : (∫ θ in (π / 2)..π, Real.exp (-z * (1 - Real.cos θ))) ≤ (π / 2) * Real.exp (-z) := by
    have hmono : (∫ θ in (π / 2)..π, Real.exp (-z * (1 - Real.cos θ))) ≤
        ∫ θ in (π / 2)..π, Real.exp (-z) := by
      apply intervalIntegral.integral_mono_on hpi2le
      · exact hcont.intervalIntegrable (π / 2) π
      · exact intervalIntegrable_const
      · intro θ hθ
        have h := one_sub_cos_ge_one hθ
        have h1 : -z * (1 - Real.cos θ) ≤ -z := by nlinarith [hz, h]
        exact Real.exp_le_exp.2 h1
    have hval : (∫ θ in (π / 2)..π, Real.exp (-z)) = (π - π / 2) * Real.exp (-z) := by
      rw [intervalIntegral.integral_const]
      simp
    have heq : (π - π / 2) * Real.exp (-z) = (π / 2) * Real.exp (-z) := by ring
    calc (∫ θ in (π / 2)..π, Real.exp (-z * (1 - Real.cos θ))) ≤ (π - π / 2) * Real.exp (-z) := by
          rw [hval] at hmono
          exact hmono
      _ = (π / 2) * Real.exp (-z) := heq
  linarith [hpiece1, hpiece2]

/-! ## Small-exponential constants -/

/-- `x ^ (2n) exp(-b x²) → 0` at `+∞`. -/
theorem tendsto_pow_mul_exp_neg_mul_sq_even {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ (2 * n) * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  have hb2 : Tendsto (fun x : ℝ => b * x ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop hb (tendsto_pow_atTop (α := ℝ) (by norm_num : (2 : ℕ) ≠ 0))
  have hcomp : Tendsto (fun x : ℝ => (b * x ^ 2) ^ n * Real.exp (-(b * x ^ 2))) atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hb2
  have heq : (fun x : ℝ => (b * x ^ 2) ^ n * Real.exp (-(b * x ^ 2))) =
      fun x => b ^ n * (x ^ (2 * n) * Real.exp (-b * x ^ 2)) := by
    funext x
    rw [mul_pow, pow_mul]
    ring
  rw [heq] at hcomp
  have hbn : (0 : ℝ) < b ^ n := pow_pos hb n
  have := hcomp.const_mul ((b ^ n)⁻¹)
  rw [show (fun x : ℝ => (b ^ n)⁻¹ * (b ^ n * (x ^ (2 * n) * Real.exp (-b * x ^ 2)))) =
        (fun x : ℝ => x ^ (2 * n) * Real.exp (-b * x ^ 2)) from by
    funext x
    rw [← mul_assoc, inv_mul_cancel₀ hbn.ne', one_mul]] at this
  simpa using this

/-- `x ^ (2n+1) exp(-b x²) → 0` at `+∞`. -/
theorem tendsto_pow_mul_exp_neg_mul_sq_odd {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ (2 * n + 1) * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  have heven2 : Tendsto (fun x : ℝ => x ^ (2 * n + 2) * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
    have := tendsto_pow_mul_exp_neg_mul_sq_even hb (n + 1)
    simpa [show 2 * (n + 1) = 2 * n + 2 from by ring] using this
  have hexp : Tendsto (fun x : ℝ => Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
    have hb2 : Tendsto (fun x : ℝ => b * x ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hb (tendsto_pow_atTop (α := ℝ) (by norm_num : (2 : ℕ) ≠ 0))
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp hb2
    simpa [Function.comp_def] using this
  have hsum : Tendsto (fun x : ℝ => x ^ (2 * n + 2) * Real.exp (-b * x ^ 2) + Real.exp (-b * x ^ 2))
      atTop (𝓝 0) := by simpa using heven2.add hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    show (0 : ℝ) ≤ x ^ (2 * n + 1) * Real.exp (-b * x ^ 2)
    exact mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hbound : x ^ (2 * n + 1) ≤ x ^ (2 * n + 2) + 1 := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have : x ^ (2 * n + 1) ≤ 1 := pow_le_one₀ hx hx1
        linarith [pow_nonneg hx (2 * n + 2)]
      · have : x ^ (2 * n + 1) ≤ x ^ (2 * n + 2) :=
          pow_le_pow_right₀ hx1.le (by omega)
        linarith
    calc x ^ (2 * n + 1) * Real.exp (-b * x ^ 2)
        ≤ (x ^ (2 * n + 2) + 1) * Real.exp (-b * x ^ 2) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = x ^ (2 * n + 2) * Real.exp (-b * x ^ 2) + Real.exp (-b * x ^ 2) := by ring

/-! ## Gaussian fourth moment -/

/-- `d/dx (x^m exp(-b x²))`. -/
theorem hasDerivAt_pow_mul_exp_neg_mul_sq (b : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ m * Real.exp (-b * t ^ 2))
      ((m : ℝ) * x ^ (m - 1) * Real.exp (-b * x ^ 2) -
        2 * b * x ^ (m + 1) * Real.exp (-b * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * x ^ (m - 1)) x := hasDerivAt_pow m x
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2))
      (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
    have h3 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * x)) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (-b)
      simpa [mul_comm, mul_assoc, mul_left_comm, pow_two] using h
    exact h3.exp
  convert h1.mul h2 using 1
  ring

/-- `∫_0^∞ x² exp(-b x²) dx = √(π/b)/(4b)`. -/
theorem integral_Ioi_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (π / b) / (4 * b) := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 / (2 * b)) * (t ^ 1 * Real.exp (-b * t ^ 2)))
        (x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2)) x := by
    intro x _
    have hbase := hasDerivAt_pow_mul_exp_neg_mul_sq b 1 x
    have h := hbase.const_mul (-(1 / (2 * b)))
    have hval : -(1 / (2 * b)) * (((1 : ℕ) : ℝ) * x ^ ((1 : ℕ) - 1) * Real.exp (-b * x ^ 2) -
        2 * b * x ^ ((1 : ℕ) + 1) * Real.exp (-b * x ^ 2)) =
        x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2) := by
      push_cast
      simp
      field_simp
      ring
    exact h.congr_deriv hval
  have h1 : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) (Set.Ioi (0 : ℝ)) := by
    simpa [Real.rpow_natCast] using
      (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (2 : ℝ)) (by norm_num))
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-b * x ^ 2)) (Set.Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have hint : IntegrableOn
      (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2))
      (Set.Ioi (0 : ℝ)) := h1.sub (h2.const_mul _)
  have hlim : Tendsto (fun t : ℝ => -(1 / (2 * b)) * (t ^ 1 * Real.exp (-b * t ^ 2)))
      atTop (𝓝 0) := by
    have hx : Tendsto (fun t : ℝ => t ^ 1 * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
      simpa using tendsto_pow_mul_exp_neg_mul_sq_odd hb 0
    simpa using hx.const_mul (-(1 / (2 * b)))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have hzero : (0 : ℝ) - (-(1 / (2 * b)) * (0 ^ 1 * Real.exp (-b * 0 ^ 2))) = 0 := by norm_num
  rw [hzero] at h
  have hI0 := integral_gaussian_Ioi b
  rw [integral_sub h1 (h2.const_mul (1 / (2 * b))), integral_const_mul, hI0] at h
  have key : (1 / (2 * b)) * (Real.sqrt (π / b) / 2) = Real.sqrt (π / b) / (4 * b) := by
    field_simp
    ring
  linarith [h, key]

/-- Recurrence `∫ x^{2k} e^{-bx²} = ((2k-1)/(2b)) ∫ x^{2k-2} e^{-bx²}`. -/
theorem integral_Ioi_pow_even_mul_exp_neg_mul_sq_rec {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-b * x ^ 2) =
      ((2 * k - 1 : ℕ) : ℝ) / (2 * b) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * (k - 1)) * Real.exp (-b * x ^ 2) := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 / (2 * b)) * (t ^ (2 * k - 1) * Real.exp (-b * t ^ 2)))
        (x ^ (2 * k) * Real.exp (-b * x ^ 2) -
          ((2 * k - 1 : ℕ) : ℝ) / (2 * b) * (x ^ (2 * (k - 1)) * Real.exp (-b * x ^ 2))) x := by
    intro x _
    have hbase := hasDerivAt_pow_mul_exp_neg_mul_sq b (2 * k - 1) x
    have h := hbase.const_mul (-(1 / (2 * b)))
    have hexp1 : (2 * k - 1 : ℕ) + 1 = 2 * k := by omega
    have hexp2 : (2 * k - 1 : ℕ) - 1 = 2 * (k - 1) := by omega
    have hval : -(1 / (2 * b)) *
        (((2 * k - 1 : ℕ) : ℝ) * x ^ ((2 * k - 1 : ℕ) - 1) * Real.exp (-b * x ^ 2) -
          2 * b * x ^ ((2 * k - 1 : ℕ) + 1) * Real.exp (-b * x ^ 2)) =
        x ^ (2 * k) * Real.exp (-b * x ^ 2) -
          ((2 * k - 1 : ℕ) : ℝ) / (2 * b) * (x ^ (2 * (k - 1)) * Real.exp (-b * x ^ 2)) := by
      rw [hexp1, hexp2]
      field_simp
      ring
    exact h.congr_deriv hval
  have h1 : IntegrableOn (fun x : ℝ => x ^ (2 * k) * Real.exp (-b * x ^ 2)) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := ((2 * k : ℕ) : ℝ))
      (by have h : (0:ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    simpa only [show (2 * (k:ℝ)) = ((2 * k : ℕ) : ℝ) from by push_cast; ring, Real.rpow_natCast] using h
  have h2 : IntegrableOn (fun x : ℝ => x ^ (2 * (k - 1)) * Real.exp (-b * x ^ 2))
      (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := ((2 * (k - 1) : ℕ) : ℝ))
      (by have h : (0:ℝ) ≤ ((2 * (k - 1) : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    simpa only [show (2 * ((k-1:ℕ):ℝ)) = ((2 * (k-1) : ℕ) : ℝ) from by push_cast; ring, Real.rpow_natCast] using h
  have hint : IntegrableOn
      (fun x : ℝ => x ^ (2 * k) * Real.exp (-b * x ^ 2) -
        ((2 * k - 1 : ℕ) : ℝ) / (2 * b) * (x ^ (2 * (k - 1)) * Real.exp (-b * x ^ 2)))
      (Set.Ioi (0 : ℝ)) := h1.sub (h2.const_mul _)
  have hlim : Tendsto
      (fun t : ℝ => -(1 / (2 * b)) * (t ^ (2 * k - 1) * Real.exp (-b * t ^ 2))) atTop (𝓝 0) := by
    have hx : Tendsto (fun t : ℝ => t ^ (2 * k - 1) * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
      have h := tendsto_pow_mul_exp_neg_mul_sq_odd hb (k - 1)
      simpa [show 2 * (k - 1) + 1 = 2 * k - 1 from by omega] using h
    simpa using hx.const_mul (-(1 / (2 * b)))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have h' : ∫ x in Set.Ioi (0 : ℝ),
      (x ^ (2 * k) * Real.exp (-b * x ^ 2) -
        ((2 * k - 1 : ℕ) : ℝ) / (2 * b) * (x ^ (2 * (k - 1)) * Real.exp (-b * x ^ 2))) = 0 := by
    rw [h]
    simp [zero_pow (by omega : 2 * k - 1 ≠ 0)]
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul] at h'
  linarith [h']

theorem integral_Ioi_pow4_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-b * x ^ 2) = 3 * Real.sqrt (π / b) / (8 * b ^ 2) := by
  have hrec := integral_Ioi_pow_even_mul_exp_neg_mul_sq_rec hb (k := 2) (by norm_num)
  rw [integral_Ioi_sq_mul_exp_neg_mul_sq hb] at hrec
  rw [hrec]
  field_simp
  ring

theorem integral_Ioi_pow8_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 8 * Real.exp (-b * x ^ 2) = 105 * Real.sqrt (π / b) / (32 * b ^ 4) := by
  have h6 := integral_Ioi_pow_even_mul_exp_neg_mul_sq_rec hb (k := 3) (by norm_num)
  have h4 := integral_Ioi_pow4_mul_exp_neg_mul_sq hb
  rw [h4] at h6
  have h8 := integral_Ioi_pow_even_mul_exp_neg_mul_sq_rec hb (k := 4) (by norm_num)
  rw [show (2 * 4 - 1 : ℕ) = 7 from rfl, show (2 * (4 - 1) : ℕ) = 6 from rfl] at h8
  have h6' : ∫ x in Set.Ioi (0 : ℝ), x ^ 6 * Real.exp (-b * x ^ 2) =
      15 * Real.sqrt (π / b) / (16 * b ^ 3) := by
    rw [h6]
    field_simp
    ring
  rw [h6'] at h8
  rw [h8]
  field_simp
  ring

/-- Quartic lower bound for `1 - cos` on `[-1,1]`. -/
theorem one_sub_cos_ge_quartic {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - Real.cos θ := by
  have hcos : Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
    have h := cos_le_one_sub_sq_div_two_add_pow_four (abs_nonneg θ) (by
      have h := abs_le.2 hθ
      linarith)
    rw [Real.cos_abs] at h
    have h2 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    have h4 : |θ| ^ 4 = θ ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rwa [h2, h4] at h
  linarith

/-- `exp u ≤ 1 + u + (u²/2) exp u` for `u ≥ 0`. -/
theorem exp_le_one_add_add_sq_mul_exp {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) * Real.exp u := by
  have hderiv : ∀ x : ℝ, deriv (fun t : ℝ => Real.exp (-t) * (1 + t) + t ^ 2 / 2 - 1) x =
      x * (1 - Real.exp (-x)) := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      have h := (hasDerivAt_id x).neg.exp
      simpa using h
    have h2 : HasDerivAt (fun t : ℝ => (1 + t)) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have h3 := h1.mul h2
    have h4 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const 2
      convert h using 1
      ring
    have h5 := (h3.add h4).sub_const 1
    have hval : -Real.exp (-x) * (1 + x) + Real.exp (-x) * 1 + x = x * (1 - Real.exp (-x)) := by
      ring
    exact (h5.congr_deriv hval).deriv
  have hmono : MonotoneOn (fun t : ℝ => Real.exp (-t) * (1 + t) + t ^ 2 / 2 - 1) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : (0 : ℝ) < x := Set.mem_Ioi.mp hx
    rw [hderiv x]
    have hexp : Real.exp (-x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    nlinarith
  have h0 : (fun t : ℝ => Real.exp (-t) * (1 + t) + t ^ 2 / 2 - 1) 0 = 0 := by norm_num
  have hle : 0 ≤ Real.exp (-u) * (1 + u) + u ^ 2 / 2 - 1 := by
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    simpa [h0] using this
  have hmul : 0 ≤ Real.exp u * (Real.exp (-u) * (1 + u) + u ^ 2 / 2 - 1) :=
    mul_nonneg (Real.exp_pos u).le hle
  have he : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith [hmul, he]

/-- For even continuous `f`, the integral over `[-1,1]` is twice that over `[0,1]`. -/
theorem integral_neg_one_one_eq_two_mul {f : ℝ → ℝ} (hc : Continuous f)
    (hfe : ∀ x, f (-x) = f x) :
    ∫ x in (-1 : ℝ)..1, f x = 2 * ∫ x in (0 : ℝ)..1, f x := by
  have hcomp : (∫ x in (0 : ℝ)..1, f (-x)) = ∫ x in (-1 : ℝ)..(0 : ℝ), f x := by
    have h := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := 1)
    simpa only [neg_zero] using h
  rw [show (fun x : ℝ => f (-x)) = f from funext hfe] at hcomp
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-1 : ℝ) 0) (hc.intervalIntegrable (0 : ℝ) 1)
  linarith [hadj, hcomp]

/-- `∫₀¹ f ≤ ∫_{(0,∞)} f` for nonnegative integrable `f`. -/
theorem integral_zero_one_le_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi (0 : ℝ)))
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x) :
    ∫ x in (0 : ℝ)..1, f x ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply setIntegral_mono_set (t := Set.Ioi (0 : ℝ)) hf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpos x hx
  · filter_upwards with x hx
    exact hx.1

/-- `∫_{(0,∞)} e^{-z x²/2} = √(2π/z)/2`. -/
theorem gaussian_Ioi_form {z : ℝ} (hz : 0 < z) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-z * x ^ 2 / 2) = Real.sqrt (2 * π / z) / 2 := by
  have h := integral_gaussian_Ioi (z / 2)
  have h1 : (fun x : ℝ => Real.exp (-(z / 2) * x ^ 2)) = (fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) := by
    funext x
    congr 1
    ring
  rw [h1] at h
  have h2 : Real.sqrt (π / (z / 2)) = Real.sqrt (2 * π / z) := by
    congr 1
    field_simp
  rw [h2] at h
  exact h

/-- `∫_{(0,∞)} x⁴ e^{-z x²/2} = 3√(2π/z)/(2z²)`. -/
theorem gaussian_Ioi_pow4_form {z : ℝ} (hz : 0 < z) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) =
      3 * Real.sqrt (2 * π / z) / (2 * z ^ 2) := by
  have h := integral_Ioi_pow4_mul_exp_neg_mul_sq (b := z / 2) (by positivity)
  have h1 : (fun x : ℝ => x ^ 4 * Real.exp (-(z / 2) * x ^ 2)) =
      (fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) := by
    funext x
    congr 1
    congr 1
    ring
  rw [h1] at h
  have h2 : 3 * Real.sqrt (π / (z / 2)) / (8 * (z / 2) ^ 2) = 3 * Real.sqrt (2 * π / z) / (2 * z ^ 2) := by
    have h3 : Real.sqrt (π / (z / 2)) = Real.sqrt (2 * π / z) := by
      congr 1
      field_simp
    rw [h3]
    field_simp
    ring
  rw [h2] at h
  exact h

/-- `∫_{(0,∞)} x⁸ e^{-a x²} = 105√(π/a)/(32a⁴)` (kept in template form). -/
theorem gaussian_Ioi_pow8_form {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 8 * Real.exp (-a * x ^ 2) =
      105 * Real.sqrt (π / a) / (32 * a ^ 4) :=
  integral_Ioi_pow8_mul_exp_neg_mul_sq ha

/-- `√(π/a) √(z/2π) = √(12/11)` for `a = 11z/24`. -/
theorem sqrt_pi_div_mul_sqrt {z : ℝ} (hz : 0 < z) :
    Real.sqrt (π / (11 * z / 24)) * Real.sqrt (z / (2 * π)) = Real.sqrt (12 / 11) := by
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ π / (11 * z / 24)) (z / (2 * π))]
  congr 1
  field_simp
  ring

/-- The second-order term is at most `1/(5z²)`. -/
theorem second_order_term_le {z : ℝ} (hzpos : 0 < z) :
    Real.sqrt (z / (2 * π)) *
        ((1 / 2) * (z / 24) ^ 2 * (2 * (105 * Real.sqrt (π / (11 * z / 24)) /
          (32 * (11 * z / 24) ^ 4)))) ≤ 1 / (5 * z ^ 2) := by
  have hsp := sqrt_pi_div_mul_sqrt hzpos
  have heq : Real.sqrt (z / (2 * π)) *
      ((1 / 2) * (z / 24) ^ 2 * (2 * (105 * Real.sqrt (π / (11 * z / 24)) /
        (32 * (11 * z / 24) ^ 4)))) =
      ((1 / 2) * (z / 24) ^ 2 * (2 * (105 / (32 * (11 * z / 24) ^ 4)))) *
        Real.sqrt (12 / 11) := by
    rw [show Real.sqrt (z / (2 * π)) *
        ((1 / 2) * (z / 24) ^ 2 * (2 * (105 * Real.sqrt (π / (11 * z / 24)) /
          (32 * (11 * z / 24) ^ 4)))) =
        ((1 / 2) * (z / 24) ^ 2 * (2 * (105 / (32 * (11 * z / 24) ^ 4)))) *
          (Real.sqrt (π / (11 * z / 24)) * Real.sqrt (z / (2 * π))) from by ring]
    rw [hsp]
  rw [heq]
  have hsqrt : Real.sqrt (12 / 11 : ℝ) ≤ 21 / 20 := by
    apply Real.sqrt_le_iff.2
    constructor <;> norm_num
  have hstep : ((1 / 2) * (z / 24) ^ 2 * (2 * (105 / (32 * (11 * z / 24) ^ 4)))) *
      Real.sqrt (12 / 11) ≤
      ((1 / 2) * (z / 24) ^ 2 * (2 * (105 / (32 * (11 * z / 24) ^ 4)))) * (21 / 20) := by
    apply mul_le_mul_of_nonneg_left hsqrt (by positivity)
  refine hstep.trans ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * z ^ 2)]
  field_simp
  nlinarith [sq_nonneg z, hzpos]

/-- Upper bound for the middle piece of `J`. -/
theorem hairI0LaplaceJ_middle_upper {z : ℝ} (hzpos : 0 < z) :
    Real.sqrt (z / (2 * π)) * (∫ x in (-1 : ℝ)..1, Real.exp (-z * (1 - Real.cos x))) ≤
      1 + 1 / (8 * z) + 1 / (5 * z ^ 2) := by
  -- pointwise bound on [0,1]
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.exp (-z * (1 - Real.cos x)) ≤
      Real.exp (-z * x ^ 2 / 2) + (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
        (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)) := by
    intro x hx
    have hq := one_sub_cos_ge_quartic (θ := x) (by constructor <;> linarith [hx.1, hx.2])
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.2, hx.1]
    have hx8 : (0 : ℝ) ≤ x ^ 8 := by positivity
    have hu : (0 : ℝ) ≤ z * (x ^ 4 / 24) := by positivity
    have hE1 : Real.exp (-z * (1 - Real.cos x)) ≤ Real.exp (-z * x ^ 2 / 2 + z * (x ^ 4 / 24)) := by
      apply Real.exp_le_exp.2
      nlinarith [hq, hzpos]
    have hE3 : Real.exp (-z * x ^ 2 / 2 + z * (x ^ 4 / 24)) =
        Real.exp (-z * x ^ 2 / 2) * Real.exp (z * (x ^ 4 / 24)) := by
      rw [← Real.exp_add]
    have hE5 := exp_le_one_add_add_sq_mul_exp hu
    have hE4 : Real.exp (-z * x ^ 2 / 2 + z * (x ^ 4 / 24)) ≤ Real.exp (-(11 * z / 24) * x ^ 2) := by
      apply Real.exp_le_exp.2
      have hx4 : x ^ 4 ≤ x ^ 2 := by nlinarith [hx2, sq_nonneg x]
      nlinarith [hx4, hzpos]
    calc Real.exp (-z * (1 - Real.cos x))
        ≤ Real.exp (-z * x ^ 2 / 2 + z * (x ^ 4 / 24)) := hE1
      _ = Real.exp (-z * x ^ 2 / 2) * Real.exp (z * (x ^ 4 / 24)) := hE3
      _ ≤ Real.exp (-z * x ^ 2 / 2) *
            (1 + z * (x ^ 4 / 24) + ((z * (x ^ 4 / 24)) ^ 2 / 2) * Real.exp (z * (x ^ 4 / 24))) := by
          exact mul_le_mul_of_nonneg_left hE5 (Real.exp_pos _).le
      _ = Real.exp (-z * x ^ 2 / 2) + (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
            (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * (Real.exp (-z * x ^ 2 / 2) * Real.exp (z * (x ^ 4 / 24)))) := by
          ring
      _ = Real.exp (-z * x ^ 2 / 2) + (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
            (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-z * x ^ 2 / 2 + z * (x ^ 4 / 24))) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp (-z * x ^ 2 / 2) + (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
            (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)) := by
          have hnn : (0 : ℝ) ≤ (1 / 2) * (z / 24) ^ 2 * x ^ 8 := by positivity
          have hle := mul_le_mul_of_nonneg_left hE4 hnn
          linarith [hle]
  -- integrate over [0,1]
  have hint : (∫ x in (0 : ℝ)..1, Real.exp (-z * (1 - Real.cos x))) ≤
      (∫ x in (0 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) +
        (z / 24) * (∫ x in (0 : ℝ)..1, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
        (1 / 2) * (z / 24) ^ 2 * (∫ x in (0 : ℝ)..1, x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)) := by
    have hmono : (∫ x in (0 : ℝ)..1, Real.exp (-z * (1 - Real.cos x))) ≤
        ∫ x in (0 : ℝ)..1, (Real.exp (-z * x ^ 2 / 2) +
          (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
          (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2))) := by
      apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-z * (1 - Real.cos x)))).intervalIntegrable 0 1
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-z * x ^ 2 / 2) +
          (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
          (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)))).intervalIntegrable 0 1
      · intro x hx
        exact hpoint x hx
    have hsplit : (∫ x in (0 : ℝ)..1, (Real.exp (-z * x ^ 2 / 2) +
          (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
          (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)))) =
        (∫ x in (0 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) +
        (z / 24) * (∫ x in (0 : ℝ)..1, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
        (1 / 2) * (z / 24) ^ 2 * (∫ x in (0 : ℝ)..1, x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)) := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-z * x ^ 2 / 2))).intervalIntegrable 0 1
      · exact (by fun_prop : Continuous (fun x : ℝ => (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)))).intervalIntegrable 0 1
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-z * x ^ 2 / 2) +
          (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)))).intervalIntegrable 0 1
      · exact (by fun_prop : Continuous (fun x : ℝ => (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)))).intervalIntegrable 0 1
    rw [hsplit] at hmono
    exact hmono
  -- the three pieces
  have hI0 : (∫ x in (0 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) ≤ Real.sqrt (2 * π / z) / 2 := by
    refine (integral_zero_one_le_Ioi (f := fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) ?_
      (fun x _ => (Real.exp_pos _).le)).trans ?_
    · have h := integrable_exp_neg_mul_sq (b := z / 2) (by positivity : 0 < z / 2)
      have h1 : (fun x : ℝ => Real.exp (-(z / 2) * x ^ 2)) =
          (fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) := by
        funext x
        congr 1
        ring
      rw [h1] at h
      exact h.integrableOn
    · exact le_of_eq (gaussian_Ioi_form hzpos)
  have hI4 : (∫ x in (0 : ℝ)..1, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ≤
      3 * Real.sqrt (2 * π / z) / (2 * z ^ 2) := by
    refine (integral_zero_one_le_Ioi (f := fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ?_
      (fun x _ => mul_nonneg (by positivity) (Real.exp_pos _).le)).trans ?_
    · have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := z / 2) (by positivity : 0 < z / 2)
        (s := (4 : ℝ)) (by norm_num)
      have h1 : (fun x : ℝ => x ^ (4 : ℝ) * Real.exp (-(z / 2) * x ^ 2)) =
          (fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) := by
        funext x
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
        congr 1
        ring
      rw [h1] at h
      exact h
    · exact le_of_eq (gaussian_Ioi_pow4_form hzpos)
  have hI8 : (∫ x in (0 : ℝ)..1, x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)) ≤
      105 * Real.sqrt (π / (11 * z / 24)) / (32 * (11 * z / 24) ^ 4) := by
    have ha : 0 < 11 * z / 24 := by positivity
    refine (integral_zero_one_le_Ioi (f := fun x : ℝ => x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)) ?_
      (fun x _ => mul_nonneg (by positivity) (Real.exp_pos _).le)).trans ?_
    · have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 11 * z / 24) ha (s := (8 : ℝ)) (by norm_num)
      have h1 : (fun x : ℝ => x ^ (8 : ℝ) * Real.exp (-(11 * z / 24) * x ^ 2)) =
          (fun x : ℝ => x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)) := by
        funext x
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
      rw [h1] at h
      exact h
    · exact le_of_eq (gaussian_Ioi_pow8_form ha)
  -- evenness and scaling
  have heven := integral_neg_one_one_eq_two_mul
    (f := fun x : ℝ => Real.exp (-z * (1 - Real.cos x))) (by fun_prop)
    (fun x => by simp [Real.cos_neg])
  rw [heven]
  have h2 := mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 2)
  -- scale
  have hstep : Real.sqrt (z / (2 * π)) * (2 * (∫ x in (0 : ℝ)..1, Real.exp (-z * (1 - Real.cos x)))) ≤
      Real.sqrt (z / (2 * π)) * (2 * ((∫ x in (0 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) +
        (z / 24) * (∫ x in (0 : ℝ)..1, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
        (1 / 2) * (z / 24) ^ 2 * (∫ x in (0 : ℝ)..1, x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)))) := by
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 2))
    positivity
  refine hstep.trans ?_
  -- evaluate the three scaled terms
  have hsq : Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z) = 1 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ z / (2 * π)) (2 * π / z)]
    rw [show (z / (2 * π)) * (2 * π / z) = 1 by field_simp, Real.sqrt_one]
  have h3 := second_order_term_le hzpos
  have h1le : Real.sqrt (z / (2 * π)) * (2 * (Real.sqrt (2 * π / z) / 2)) ≤ 1 := by
    rw [show Real.sqrt (z / (2 * π)) * (2 * (Real.sqrt (2 * π / z) / 2)) =
        Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z) by ring]
    rw [hsq]
  have h2le : Real.sqrt (z / (2 * π)) *
      (2 * ((z / 24) * (3 * Real.sqrt (2 * π / z) / (2 * z ^ 2)))) = 1 / (8 * z) := by
    rw [show Real.sqrt (z / (2 * π)) * (2 * ((z / 24) * (3 * Real.sqrt (2 * π / z) / (2 * z ^ 2)))) =
        (3 * (z / 24) / z ^ 2) * (Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z)) by ring]
    rw [hsq]
    field_simp
    ring
  have hmid : (∫ x in (0 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) +
        (z / 24) * (∫ x in (0 : ℝ)..1, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
        (1 / 2) * (z / 24) ^ 2 * (∫ x in (0 : ℝ)..1, x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2)) ≤
      Real.sqrt (2 * π / z) / 2 + (z / 24) * (3 * Real.sqrt (2 * π / z) / (2 * z ^ 2)) +
        (1 / 2) * (z / 24) ^ 2 * (105 * Real.sqrt (π / (11 * z / 24)) / (32 * (11 * z / 24) ^ 4)) := by
    have hz24 : (0 : ℝ) ≤ z / 24 := by positivity
    nlinarith [hI0, hI4, hI8, sq_nonneg (z / 24), hz24]
  calc Real.sqrt (z / (2 * π)) *
        (2 * ((∫ x in (0 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) +
          (z / 24) * (∫ x in (0 : ℝ)..1, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
          (1 / 2) * (z / 24) ^ 2 * (∫ x in (0 : ℝ)..1, x ^ 8 * Real.exp (-(11 * z / 24) * x ^ 2))))
      ≤ Real.sqrt (z / (2 * π)) * (2 * (Real.sqrt (2 * π / z) / 2 +
          (z / 24) * (3 * Real.sqrt (2 * π / z) / (2 * z ^ 2)) +
          (1 / 2) * (z / 24) ^ 2 * (105 * Real.sqrt (π / (11 * z / 24)) / (32 * (11 * z / 24) ^ 4)))) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by norm_num : (0 : ℝ) ≤ 2))
        positivity
    _ = Real.sqrt (z / (2 * π)) * (2 * (Real.sqrt (2 * π / z) / 2)) +
          Real.sqrt (z / (2 * π)) * (2 * ((z / 24) * (3 * Real.sqrt (2 * π / z) / (2 * z ^ 2)))) +
          Real.sqrt (z / (2 * π)) * ((1 / 2) * (z / 24) ^ 2 * (2 * (105 * Real.sqrt (π / (11 * z / 24)) / (32 * (11 * z / 24) ^ 4)))) := by ring
    _ ≤ 1 + 1 / (8 * z) + 1 / (5 * z ^ 2) := by
        linarith [h1le, h2le, h3]

/-- Upper bound core: any tail estimate `ε` for `[1,π]` gives `J ≤ 1 + 1/(8z) + 1/(5z²) + ε`. -/
theorem hairI0LaplaceJ_upper_core {z ε : ℝ} (hzpos : 0 < z)
    (htail2 : 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) +
      (π / 2) * Real.exp (-z))) ≤ ε) :
    hairI0LaplaceJ z ≤ 1 + 1 / (8 * z) + 1 / (5 * z ^ 2) + ε := by
  have hJdef : hairI0LaplaceJ z = Real.sqrt (z / (2 * π)) *
      ∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x)) := rfl
  have hcont : Continuous (fun x : ℝ => Real.exp (-z * (1 - Real.cos x))) := by fun_prop
  have hsplit : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) =
      (∫ x in (-π)..(-1), Real.exp (-z * (1 - Real.cos x))) +
      (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) +
      (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-π) (-1)) (hcont.intervalIntegrable (-1) 1)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-π) 1) (hcont.intervalIntegrable 1 π)
    have H1 : (∫ x in (-π)..1, Real.exp (-z * (1 - Real.cos x))) =
        (∫ x in (-π)..(-1), Real.exp (-z * (1 - Real.cos x))) +
        (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) := h1.symm
    have H2 : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) =
        (∫ x in (-π)..1, Real.exp (-z * (1 - Real.cos x))) +
        (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) := h2.symm
    rw [H2, H1]
  have hleft : (∫ x in (-π)..(-1), Real.exp (-z * (1 - Real.cos x))) =
      (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) := by
    have hcomp : (∫ x in 1..π, Real.exp (-z * (1 - Real.cos (-x)))) =
        ∫ x in (-π)..(-1), Real.exp (-z * (1 - Real.cos x)) :=
      intervalIntegral.integral_comp_neg (fun x => Real.exp (-z * (1 - Real.cos x)))
        (a := (1 : ℝ)) (b := π)
    have heven : (∫ x in 1..π, Real.exp (-z * (1 - Real.cos (-x)))) =
        (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp [Real.cos_neg]
    calc (∫ x in (-π)..(-1), Real.exp (-z * (1 - Real.cos x)))
        = (∫ x in 1..π, Real.exp (-z * (1 - Real.cos (-x)))) := hcomp.symm
      _ = (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) := heven
  have htail := exp_neg_one_sub_cos_tail hzpos
  have hmid := hairI0LaplaceJ_middle_upper hzpos
  have hint : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) ≤
      (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) +
        2 * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) + (π / 2) * Real.exp (-z)) := by
    rw [hsplit, hleft]
    linarith [htail]
  rw [hJdef]
  have h1 := mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg (z / (2 * π)))
  have h2 : Real.sqrt (z / (2 * π)) *
      ((∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) +
        2 * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) + (π / 2) * Real.exp (-z))) =
      Real.sqrt (z / (2 * π)) * (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) +
        2 * (Real.sqrt (z / (2 * π)) *
          (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) + (π / 2) * Real.exp (-z))) := by
    ring
  linarith [h1, h2, hmid, htail2]

/-- `∫₁^∞ e^{-zθ²/2} ≤ (2/z) e^{-z/2}`. -/
theorem integral_Ioi_one_exp_le {z : ℝ} (hz : 0 < z) :
    ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2) ≤ (2 / z) * Real.exp (-z / 2) := by
  have hmono : ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2) ≤
      ∫ x in Set.Ioi (1 : ℝ), Real.exp (-(z / 2) * x) := by
    apply setIntegral_mono_on
    · have h := integrable_exp_neg_mul_sq (b := z / 2) (by positivity : 0 < z / 2)
      have h1 : (fun x : ℝ => Real.exp (-(z / 2) * x ^ 2)) =
          (fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) := by
        funext x
        congr 1
        ring
      rw [h1] at h
      exact h.integrableOn
    · exact exp_neg_integrableOn_Ioi 1 (by positivity : 0 < z / 2)
    · exact measurableSet_Ioi
    · intro x hx
      have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ x - 1), hz]
  have hval := integral_exp_mul_Ioi (a := -(z / 2)) (by linarith) 1
  rw [hval] at hmono
  calc ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2) ≤ -Real.exp (-(z / 2) * 1) / -(z / 2) := hmono
    _ = (2 / z) * Real.exp (-z / 2) := by field_simp

/-- `∫₁^∞ x⁴ e^{-zθ²/2} ≤ e^{-4} (4/z) e^{-z/4}`. -/
theorem integral_Ioi_one_pow4_le {z : ℝ} (hz : 16 ≤ z) :
    ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
      Real.exp (-4) * ((4 / z) * Real.exp (-z / 4)) := by
  have hzpos : 0 < z := by linarith
  have hpoint : ∀ x ∈ Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
      Real.exp (-4) * Real.exp (-(z / 4) * x) := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hx0 : 0 < x := by linarith
    have hlog : Real.log x ≤ x ^ 2 - 1 := by
      have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
      nlinarith [hx1, sq_nonneg x]
    -- `x ^ 4 ≤ exp (4 x ^ 2 - 4)`
    have hx4 : x ^ 4 ≤ Real.exp (4 * x ^ 2 - 4) := by
      have h4 : Real.log (x ^ 4) = 4 * Real.log x := by
        rw [Real.log_pow]
        push_cast
        ring
      rw [← Real.log_le_iff_le_exp (by positivity : (0 : ℝ) < x ^ 4)]
      rw [h4]
      nlinarith [hlog]
    -- `x ^ 4 * exp (-z x²/4) ≤ exp (-4)`
    have hmain : x ^ 4 * Real.exp (-z * x ^ 2 / 4) ≤ Real.exp (-4) := by
      have hb : Real.exp (-z * x ^ 2 / 4) ≤ Real.exp (-4 * x ^ 2) := by
        apply Real.exp_le_exp.2
        nlinarith [hz, sq_nonneg x]
      calc x ^ 4 * Real.exp (-z * x ^ 2 / 4)
          ≤ Real.exp (4 * x ^ 2 - 4) * Real.exp (-4 * x ^ 2) :=
            mul_le_mul hx4 hb (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-4) := by
            rw [← Real.exp_add]
            ring_nf
    calc x ^ 4 * Real.exp (-z * x ^ 2 / 2)
        = (x ^ 4 * Real.exp (-z * x ^ 2 / 4)) * Real.exp (-z * x ^ 2 / 4) := by
            rw [show Real.exp (-z * x ^ 2 / 2) =
              Real.exp (-z * x ^ 2 / 4) * Real.exp (-z * x ^ 2 / 4) by
                rw [← Real.exp_add]
                ring_nf]
            ring_nf
      _ ≤ Real.exp (-4) * Real.exp (-z * x ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
      _ ≤ Real.exp (-4) * Real.exp (-(z / 4) * x) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply Real.exp_le_exp.2
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ x - 1), hz]
  have hf : IntegrableOn (fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) (Set.Ioi (1 : ℝ)) := by
    have h0 : IntegrableOn (fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) (Set.Ioi (0 : ℝ)) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := z / 2) (by positivity : 0 < z / 2)
        (s := (4 : ℝ)) (by norm_num)
      have h1 : (fun x : ℝ => x ^ (4 : ℝ) * Real.exp (-(z / 2) * x ^ 2)) =
          (fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) := by
        funext x
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
        congr 1
        ring
      rw [h1] at h
      exact h
    exact h0.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hmono : ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
      ∫ x in Set.Ioi (1 : ℝ), Real.exp (-4) * Real.exp (-(z / 4) * x) := by
    apply setIntegral_mono_on hf
    · exact (exp_neg_integrableOn_Ioi 1 (by positivity : 0 < z / 4)).const_mul _
    · exact measurableSet_Ioi
    · intro x hx
      exact hpoint x hx
  have hval := integral_exp_mul_Ioi (a := -(z / 4)) (by linarith) 1
  have hconst : ∫ x in Set.Ioi (1 : ℝ), Real.exp (-4) * Real.exp (-(z / 4) * x) =
      Real.exp (-4) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-(z / 4) * x) :=
    integral_const_mul _ _
  rw [hconst, hval] at hmono
  calc ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
        Real.exp (-4) * (-Real.exp (-(z / 4) * 1) / -(z / 4)) := hmono
    _ = Real.exp (-4) * ((4 / z) * Real.exp (-z / 4)) := by
        field_simp

/-- `exp(-8) ≤ 1/2980`. -/
theorem exp_neg_eight_le : Real.exp (-8 : ℝ) ≤ 1 / 2980 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h8 : (2980 : ℝ) ≤ Real.exp 8 := by
    have h : Real.exp 8 = Real.exp 1 ^ 8 := by
      rw [← Real.exp_nat_mul 1 8]
      norm_num
    rw [h]
    have : (2980 : ℝ) ≤ (2.7182818283 : ℝ) ^ 8 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 8)
  rw [show (-8 : ℝ) = -(8 : ℝ) by norm_num, Real.exp_neg]
  simpa [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2980)).mpr h8

/-- Monotone-derivative helper on `[0,2]`. -/
theorem nonneg_of_deriv_Icc {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) 2, 0 ≤ f' x) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    exact hf' y ⟨hy.1.le, hy.2.le⟩
  have := hmono ⟨le_rfl, by norm_num⟩ hx hx.1
  rwa [h0] at this

/-- `sin x ≤ x - x³/6 + x⁵/120` on `[0,2]`. -/
theorem sin_le_quintic {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
    intro t
    have h := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
    exact h.congr_deriv (by simp; ring)
  have h := nonneg_of_deriv_Icc hd (by simp) (fun y hy => by
    have := cos_le_one_sub_sq_div_two_add_pow_four hy.1 hy.2
    linarith) hx
  beta_reduce at h
  linarith

/-- `1 - x²/2 + x⁴/24 - x⁶/720 ≤ cos x` on `[0,2]`. -/
theorem cos_ge_sextic {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (-Real.sin t + t - t ^ 3 / 6 + t ^ 5 / 120) t := by
    intro t
    have h := (Real.hasDerivAt_cos t).sub
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
    exact h.congr_deriv (by simp; ring)
  have h := nonneg_of_deriv_Icc hd (by simp) (fun y hy => by
    have := sin_le_quintic hy
    linarith) hx
  beta_reduce at h
  linarith

/-- `1 - cos x ≤ x²/2 - x⁴/24 + x⁶/720` on `[-1,1]`. -/
theorem one_sub_cos_le_sextic {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    1 - Real.cos x ≤ x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 := by
  have habs := abs_le.2 hx
  have h := cos_ge_sextic (x := |x|) ⟨abs_nonneg x, by linarith⟩
  rw [Real.cos_abs] at h
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h4 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have h6 : |x| ^ 6 = x ^ 6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [h2, h4, h6] at h
  linarith

/-- `∫_{(0,∞)} x⁸ e^{-z x²/2} = 105√(2π/z)/(2z⁴)`. -/
theorem gaussian_Ioi_pow8_form' {z : ℝ} (hz : 0 < z) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 8 * Real.exp (-z * x ^ 2 / 2) =
      105 * Real.sqrt (2 * π / z) / (2 * z ^ 4) := by
  have h := gaussian_Ioi_pow8_form (a := z / 2) (by positivity)
  have h1 : (fun x : ℝ => x ^ 8 * Real.exp (-(z / 2) * x ^ 2)) =
      (fun x : ℝ => x ^ 8 * Real.exp (-z * x ^ 2 / 2)) := by
    funext x
    congr 1
    congr 1
    ring
  rw [h1] at h
  have h2 : 105 * Real.sqrt (π / (z / 2)) / (32 * (z / 2) ^ 4) =
      105 * Real.sqrt (2 * π / z) / (2 * z ^ 4) := by
    have h3 : Real.sqrt (π / (z / 2)) = Real.sqrt (2 * π / z) := by
      congr 1
      field_simp
    rw [h3]
    field_simp
    ring
  rw [h2] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- Lower bound core: tail/moment error estimates `e1,e4,a,b` give
`1 + 1/(8z) - (e1+e4+a+b) ≤ J(z)`. -/
theorem hairI0LaplaceJ_lower_core {z e1 e4 a b : ℝ} (hzpos : 0 < z)
    (hErr1 : 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2)) ≤ e1)
    (hErr4 : (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
      ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ≤ e4)
    (hsmall1 : 1 / (480 * z) ≤ a) (hsmall2 : 7 / (96 * z ^ 3) ≤ b) :
    1 + 1 / (8 * z) - (e1 + e4 + a + b) ≤ hairI0LaplaceJ z := by
  have hJdef : hairI0LaplaceJ z = Real.sqrt (z / (2 * π)) *
      ∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x)) := rfl
  have hcont : Continuous (fun x : ℝ => Real.exp (-z * (1 - Real.cos x))) := by fun_prop
  have hpoint : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Real.exp (-z * x ^ 2 / 2) + (59 * z / 1440) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) -
        (z / 1440) * (x ^ 8 * Real.exp (-z * x ^ 2 / 2)) ≤
        Real.exp (-z * (1 - Real.cos x)) := by
    intro x hx
    have hq := one_sub_cos_le_sextic hx
    have h6 : x ^ 6 ≤ (x ^ 4 + x ^ 8) / 2 := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4) (sq_nonneg (1 - x ^ 2))]
    have hzq := mul_le_mul_of_nonneg_left hq hzpos.le
    have hz6 := mul_le_mul_of_nonneg_left h6 hzpos.le
    have h1 : -z * x ^ 2 / 2 + (59 * z / 1440 * x ^ 4 - z / 1440 * x ^ 8) ≤
        -z * (1 - Real.cos x) := by
      nlinarith [hzq, hz6]
    have h2 := Real.exp_le_exp.2 h1
    have h3 := Real.add_one_le_exp (59 * z / 1440 * x ^ 4 - z / 1440 * x ^ 8)
    rw [Real.exp_add] at h2
    have h4 : Real.exp (-z * x ^ 2 / 2) * (59 * z / 1440 * x ^ 4 - z / 1440 * x ^ 8 + 1) ≤
        Real.exp (-z * x ^ 2 / 2) * Real.exp (59 * z / 1440 * x ^ 4 - z / 1440 * x ^ 8) :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    nlinarith [h2, h4]
  have hg : Continuous (fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) := by fun_prop
  have hg4 : Continuous (fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) := by fun_prop
  have hg8 : Continuous (fun x : ℝ => x ^ 8 * Real.exp (-z * x ^ 2 / 2)) := by fun_prop
  have hmid : (∫ x in (-1 : ℝ)..1,
      (Real.exp (-z * x ^ 2 / 2) + (59 * z / 1440) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) -
        (z / 1440) * (x ^ 8 * Real.exp (-z * x ^ 2 / 2)))) ≤
      (∫ x in (-1 : ℝ)..1, Real.exp (-z * (1 - Real.cos x))) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    · exact ((hg.add (hg4.const_mul (59 * z / 1440))).sub
        (hg8.const_mul (z / 1440))).intervalIntegrable (-1) 1
    · exact hcont.intervalIntegrable (-1) 1
    · intro x hx
      exact hpoint x hx
  have hsplit : (∫ x in (-1 : ℝ)..1,
      (Real.exp (-z * x ^ 2 / 2) + (59 * z / 1440) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) -
        (z / 1440) * (x ^ 8 * Real.exp (-z * x ^ 2 / 2)))) =
      (∫ x in (-1 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) +
        (59 * z / 1440) * (∫ x in (-1 : ℝ)..1, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) -
        (z / 1440) * ∫ x in (-1 : ℝ)..1, x ^ 8 * Real.exp (-z * x ^ 2 / 2) := by
    rw [intervalIntegral.integral_sub
      (f := fun x : ℝ => Real.exp (-z * x ^ 2 / 2) +
        (59 * z / 1440) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)))
      (g := fun x : ℝ => (z / 1440) * (x ^ 8 * Real.exp (-z * x ^ 2 / 2)))
      ((hg.add (hg4.const_mul (59 * z / 1440))).intervalIntegrable _ _)
      ((hg8.const_mul (z / 1440)).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _)
      ((hg4.const_mul (59 * z / 1440)).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have htailpos : (∫ x in (-1 : ℝ)..1, Real.exp (-z * (1 - Real.cos x))) ≤
      ∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x)) := by
    have hpos : ∀ x : ℝ, 0 ≤ Real.exp (-z * (1 - Real.cos x)) := fun x => (Real.exp_pos _).le
    have hsub : (∫ x in (-1 : ℝ)..1, Real.exp (-z * (1 - Real.cos x))) =
        ∫ x in Set.Ioc (-1) 1, Real.exp (-z * (1 - Real.cos x)) :=
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    have hsub2 : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) =
        ∫ x in Set.Ioc (-π) π, Real.exp (-z * (1 - Real.cos x)) :=
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (-π : ℝ) ≤ π)
    rw [hsub, hsub2]
    apply setIntegral_mono_set (t := Set.Ioc (-π) π)
      (((hcont.intervalIntegrable (-π) π)).1)
    · filter_upwards with x
      exact hpos x
    · filter_upwards with x hx
      exact ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_gt_three]⟩
  -- integrability on `Ioi 0`
  have hf0 : IntegrableOn (fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) (Set.Ioi (0 : ℝ)) := by
    have h := integrable_exp_neg_mul_sq (b := z / 2) (by positivity : 0 < z / 2)
    have h1 : (fun x : ℝ => Real.exp (-(z / 2) * x ^ 2)) =
        (fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) := by
      funext x
      congr 1
      ring
    rw [h1] at h
    exact h.integrableOn
  have hfk : ∀ k : ℕ, IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-z * x ^ 2 / 2))
      (Set.Ioi (0 : ℝ)) := by
    intro k
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := z / 2) (by positivity : 0 < z / 2)
      (s := (k : ℝ)) (by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith)
    have h1 : (fun x : ℝ => x ^ (k : ℝ) * Real.exp (-(z / 2) * x ^ 2)) =
        (fun x : ℝ => x ^ k * Real.exp (-z * x ^ 2 / 2)) := by
      funext x
      rw [Real.rpow_natCast]
      congr 1
      congr 1
      ring
    rw [h1] at h
    exact h
  have hf4 := hfk 4
  have hf8 := hfk 8
  have hioi1 := intervalIntegral.integral_Ioi_sub_Ioi (f := fun x : ℝ => Real.exp (-z * x ^ 2 / 2))
    hf0 (by norm_num : (0 : ℝ) ≤ 1)
  have hioi4 := intervalIntegral.integral_Ioi_sub_Ioi
    (f := fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) hf4 (by norm_num : (0 : ℝ) ≤ 1)
  have heven1 : (∫ x in (-1 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) =
      2 * ∫ x in (0 : ℝ)..1, Real.exp (-z * x ^ 2 / 2) :=
    integral_neg_one_one_eq_two_mul (f := fun x : ℝ => Real.exp (-z * x ^ 2 / 2))
      hg (fun x => by simp [sq])
  have heven4 : (∫ x in (-1 : ℝ)..1, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) =
      2 * ∫ x in (0 : ℝ)..1, x ^ 4 * Real.exp (-z * x ^ 2 / 2) :=
    integral_neg_one_one_eq_two_mul (f := fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2))
      hg4 (fun x => by
        have : (-x) ^ 4 = x ^ 4 := by ring
        simp [sq, this])
  have heven8 : (∫ x in (-1 : ℝ)..1, x ^ 8 * Real.exp (-z * x ^ 2 / 2)) =
      2 * ∫ x in (0 : ℝ)..1, x ^ 8 * Real.exp (-z * x ^ 2 / 2) :=
    integral_neg_one_one_eq_two_mul (f := fun x : ℝ => x ^ 8 * Real.exp (-z * x ^ 2 / 2))
      hg8 (fun x => by
        have : (-x) ^ 8 = x ^ 8 := by ring
        simp [sq, this])
  have hle8 : (∫ x in (-1 : ℝ)..1, x ^ 8 * Real.exp (-z * x ^ 2 / 2)) ≤
      2 * (105 * Real.sqrt (2 * π / z) / (2 * z ^ 4)) := by
    rw [heven8, ← gaussian_Ioi_pow8_form' hzpos]
    have := integral_zero_one_le_Ioi hf8 (fun x _ => by positivity)
    linarith
  have hval0 := gaussian_Ioi_form hzpos
  have hval4 := gaussian_Ioi_pow4_form hzpos
  have hmidval1 : (∫ x in (-1 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) =
      Real.sqrt (2 * π / z) - 2 * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2) := by
    rw [heven1, ← hioi1, hval0]
    ring
  have hmidval4 : (∫ x in (-1 : ℝ)..1, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) =
      3 * Real.sqrt (2 * π / z) / z ^ 2 -
        2 * ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) := by
    rw [heven4, ← hioi4, hval4]
    field_simp
  have hsq : Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z) = 1 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ z / (2 * π)) (2 * π / z)]
    rw [show (z / (2 * π)) * (2 * π / z) = 1 by field_simp, Real.sqrt_one]
  have hA : Real.sqrt (z / (2 * π)) * ((59 * z / 1440) * (3 * Real.sqrt (2 * π / z) / z ^ 2)) =
      1 / (8 * z) - 1 / (480 * z) := by
    calc Real.sqrt (z / (2 * π)) * ((59 * z / 1440) * (3 * Real.sqrt (2 * π / z) / z ^ 2))
        = (Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z)) * (59 / (480 * z)) := by
          field_simp
          ring
      _ = 1 / (8 * z) - 1 / (480 * z) := by
          rw [hsq]
          field_simp
          ring
  have hB : Real.sqrt (z / (2 * π)) * ((z / 1440) *
      (2 * (105 * Real.sqrt (2 * π / z) / (2 * z ^ 4)))) = 7 / (96 * z ^ 3) := by
    calc Real.sqrt (z / (2 * π)) * ((z / 1440) *
          (2 * (105 * Real.sqrt (2 * π / z) / (2 * z ^ 4))))
        = (Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z)) * (7 / (96 * z ^ 3)) := by
          field_simp
          ring
      _ = 7 / (96 * z ^ 3) := by rw [hsq]; ring
  have hmain : 1 + 1 / (8 * z) - (e1 + e4 + a + b) ≤
      Real.sqrt (z / (2 * π)) * (∫ x in (-1 : ℝ)..1, Real.exp (-z * (1 - Real.cos x))) := by
    have h2 := mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg (z / (2 * π)))
    rw [hsplit, hmidval1, hmidval4] at h2
    have hS0 := Real.sqrt_nonneg (z / (2 * π))
    have hz1440 : (0 : ℝ) ≤ z / 1440 := by positivity
    have h8' := mul_le_mul_of_nonneg_left hle8 (mul_nonneg hS0 hz1440)
    have h3 : Real.sqrt (z / (2 * π)) *
        ((Real.sqrt (2 * π / z) - 2 * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2)) +
          (59 * z / 1440) * (3 * Real.sqrt (2 * π / z) / z ^ 2 -
            2 * ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) -
          (z / 1440) * ∫ x in (-1 : ℝ)..1, x ^ 8 * Real.exp (-z * x ^ 2 / 2)) =
        (Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z)) -
          2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2)) +
          Real.sqrt (z / (2 * π)) * ((59 * z / 1440) * (3 * Real.sqrt (2 * π / z) / z ^ 2)) -
          2 * ((59 * z / 1440) * (Real.sqrt (z / (2 * π)) *
            ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2))) -
          (Real.sqrt (z / (2 * π)) * (z / 1440)) *
            ∫ x in (-1 : ℝ)..1, x ^ 8 * Real.exp (-z * x ^ 2 / 2) := by
      ring
    have h4 : 2 * ((59 * z / 1440) * (Real.sqrt (z / (2 * π)) *
        ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2))) =
        (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
          ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) := by ring
    have h5 : (Real.sqrt (z / (2 * π)) * (z / 1440)) *
        (2 * (105 * Real.sqrt (2 * π / z) / (2 * z ^ 4))) =
        Real.sqrt (z / (2 * π)) * ((z / 1440) *
          (2 * (105 * Real.sqrt (2 * π / z) / (2 * z ^ 4)))) := by ring
    linarith [h2, h3, h4, h5, hsq, hA, hB, hErr1, hErr4, hsmall1, hsmall2, h8']
  have hS : (0 : ℝ) ≤ Real.sqrt (z / (2 * π)) := Real.sqrt_nonneg _
  rw [hJdef]
  have := mul_le_mul_of_nonneg_left htailpos hS
  linarith [hmain, this]

end HairSpec
