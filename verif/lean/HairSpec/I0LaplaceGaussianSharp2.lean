import HairSpec.I0LaplaceGaussianSharp

/-!
# First-order corrected two-sided residual for `log I₀`

Combines the quartic expansion `1 - cos θ ≥ θ²/2 - θ⁴/24` with the exact
Gaussian moments from `I0LaplaceGaussianSharp` to prove, for `z ≥ 16`,

    1 + 1/(8z) - 1/1500 ≤ J(z) ≤ 1 + 1/(8z) + 1/(5z²) + 1/5000,

and hence

    |log I₀(z) - (z - log(2πz)/2 + 1/(8z) + 1/(16z²))| ≤ 1/100.

No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory Filter
open scoped Topology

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

/-- `exp(-22/3) ≤ 1/1400`. -/
theorem exp_neg_22_3_le : Real.exp (-(22 / 3 : ℝ)) ≤ 1 / 1400 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h7 : (1096 : ℝ) ≤ Real.exp 7 := by
    have h : Real.exp 7 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul 1 7]
      norm_num
    rw [h]
    have : (1096 : ℝ) ≤ (2.7182818283 : ℝ) ^ 7 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 7)
  have h13 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by
    have h := Real.add_one_le_exp (1 / 3 : ℝ)
    linarith
  have hprod : Real.exp (22 / 3 : ℝ) = Real.exp 7 * Real.exp (1 / 3) := by
    rw [← Real.exp_add]
    norm_num
  have hge : (1400 : ℝ) ≤ Real.exp (22 / 3 : ℝ) := by
    rw [hprod]
    have hnum : (1400 : ℝ) ≤ 1096 * (4 / 3) := by norm_num
    exact hnum.trans (mul_le_mul h7 h13 (by norm_num) (by positivity))
  rw [show -(22 / 3 : ℝ) = -(22 / 3) by rfl, Real.exp_neg]
  have hle : (Real.exp (22 / 3 : ℝ))⁻¹ ≤ ((1400 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hge
  simpa [one_div] using hle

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

/-- The two tail pieces of `[1, π]` are at most `1/5000` after scaling. -/
theorem hairI0LaplaceJ_tail_le {z : ℝ} (hz : 16 ≤ z) :
    2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) +
      (π / 2) * Real.exp (-z))) ≤ 1 / 5000 := by
  have hzpos : 0 < z := by linarith
  have ha : (11 / 24 : ℝ) ≤ 1 - Real.cos 1 := one_sub_cos_one_ge
  have hsin : (5 / 6 : ℝ) ≤ Real.sin 1 := sin_one_ge
  have hsinpos : 0 < Real.sin 1 := sin_one_pos
  -- exponential decay of the `A` piece
  have hA : Real.exp (-z * (1 - Real.cos 1)) ≤ 1 / 1400 := by
    have h1 : (22 / 3 : ℝ) ≤ z * (1 - Real.cos 1) := by
      have h := mul_le_mul hz ha (by norm_num) (by linarith : (0 : ℝ) ≤ z)
      linarith
    rw [show -z * (1 - Real.cos 1) = -(z * (1 - Real.cos 1)) by ring]
    exact (Real.exp_le_exp.2 (by linarith)).trans exp_neg_22_3_le
  -- `z e^{-z} ≤ 16 e^{-16}`
  have hze : z * Real.exp (-z) ≤ 16 * Real.exp (-16) := by
    have h1 : z - 15 ≤ Real.exp (z - 16) := by
      have h := Real.add_one_le_exp (z - 16)
      linarith
    have h2 : z ≤ 16 * Real.exp (z - 16) := by linarith
    have h3 : z * Real.exp (-(z - 16)) ≤ 16 := by
      calc z * Real.exp (-(z - 16)) ≤ (16 * Real.exp (z - 16)) * Real.exp (-(z - 16)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 16 * (Real.exp (z - 16) * Real.exp (-(z - 16))) := by ring
        _ = 16 * Real.exp ((z - 16) + -(z - 16)) := by rw [Real.exp_add]
        _ = 16 := by simp
    calc z * Real.exp (-z) = Real.exp (-16) * (z * Real.exp (-(z - 16))) := by
          rw [show -z = -16 + -(z - 16) by ring, Real.exp_add]
          ring
      _ ≤ Real.exp (-16) * 16 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = 16 * Real.exp (-16) := by ring
  have hexp16 : Real.exp (-16 : ℝ) ≤ 1 / 8000000 := by
    have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
    have h16 : (8000000 : ℝ) ≤ Real.exp 16 := by
      have h : Real.exp 16 = Real.exp 1 ^ 16 := by
        rw [← Real.exp_nat_mul 1 16]
        norm_num
      rw [h]
      have : (8000000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 := by norm_num
      exact this.trans (pow_le_pow_left₀ (by positivity) he1 16)
    rw [show (-16 : ℝ) = -(16 : ℝ) by norm_num, Real.exp_neg]
    have hle : (Real.exp 16)⁻¹ ≤ ((8000000 : ℝ))⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h16
    simpa [one_div] using hle
  -- bound each piece
  have h1 : 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1))) ≤
      1 / 5700 := by
    have hsqrt : Real.sqrt (z / (2 * π)) / z ≤ 1 / 10 := by
      have hsz : Real.sqrt (2 * π * z) ≥ 10 := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [hz, Real.pi_gt_d2]
      have hid : Real.sqrt (z / (2 * π)) / z = 1 / Real.sqrt (2 * π * z) := by
        have h := sqrt_div_two_pi_div (z := z) (s := (1 : ℝ)) hzpos (by norm_num)
        simpa using h
      rw [hid]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) hsz
    have hstep : 2 * (Real.sqrt (z / (2 * π)) *
        (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1))) ≤
        2 * ((Real.sqrt (z / (2 * π)) / z) * (1 / (5 / 6)) * (1 / 1400)) := by
      have : Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) ≤
          (1 / 1400) / (z * (5 / 6)) := by
        apply div_le_div₀ (by norm_num) hA (by positivity) _
        · nlinarith [hzpos, hsin]
      calc 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1)))
          ≤ 2 * (Real.sqrt (z / (2 * π)) * ((1 / 1400) / (z * (5 / 6)))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
        _ = 2 * ((Real.sqrt (z / (2 * π)) / z) * (1 / (5 / 6)) * (1 / 1400)) := by
            field_simp
    refine hstep.trans ?_
    have hsq10 : Real.sqrt (z / (2 * π)) / z ≤ 1 / 10 := hsqrt
    nlinarith [hsq10]
  have h2 : 2 * (Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z))) ≤ 1 / 50000 := by
    have hsqrt : Real.sqrt (z / (2 * π)) ≤ z / 4 := by
      apply Real.sqrt_le_iff.2
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
        nlinarith [hz, Real.pi_gt_three, sq_nonneg z]
    have hpi : (π / 2) ≤ (63 : ℝ) / 40 := by
      have h := Real.pi_lt_d2
      linarith
    calc 2 * (Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z)))
        ≤ 2 * ((z / 4) * ((63 / 40) * (16 * Real.exp (-16) / z))) := by
          have hz4 : Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z)) ≤
              (z / 4) * ((63 / 40) * (16 * Real.exp (-16) / z)) := by
            apply mul_le_mul hsqrt _ (by positivity) (by positivity)
            apply mul_le_mul hpi _ (Real.exp_pos _).le (by norm_num)
            rw [le_div_iff₀ hzpos]
            linarith [hze]
          exact mul_le_mul_of_nonneg_left hz4 (by norm_num)
      _ = 8 * (63 / 40) * Real.exp (-16) := by
          field_simp [hzpos.ne']
          ring
      _ ≤ 8 * (63 / 40) * (1 / 8000000) := by
          have := mul_le_mul_of_nonneg_left hexp16 (by norm_num : (0 : ℝ) ≤ 8 * (63 / 40))
          linarith [this]
      _ ≤ 1 / 50000 := by norm_num
  have hdist : 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) +
      (π / 2) * Real.exp (-z))) =
      2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1))) +
      2 * (Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z))) := by ring
  linarith [h1, h2, hdist]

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

/-- Assembled upper bound: `J(z) ≤ 1 + 1/(8z) + 1/(5z²) + 1/5000` for `z ≥ 16`. -/
theorem hairI0LaplaceJ_upper_sharp {z : ℝ} (hz : 16 ≤ z) :
    hairI0LaplaceJ z ≤ 1 + 1 / (8 * z) + 1 / (5 * z ^ 2) + 1 / 5000 :=
  hairI0LaplaceJ_upper_core (by linarith) (hairI0LaplaceJ_tail_le hz)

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

/-- Cheap lower bound from the even Gaussian only: `1 - 1/4000 ≤ J(z)` for `z ≥ 16`. -/
theorem hairI0LaplaceJ_lower_cheap {z : ℝ} (hz : 16 ≤ z) :
    1 - 1 / 4000 ≤ hairI0LaplaceJ z := by
  have hzpos : 0 < z := by linarith
  have hJdef : hairI0LaplaceJ z = Real.sqrt (z / (2 * π)) *
      ∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x)) := rfl
  have hcont : Continuous (fun x : ℝ => Real.exp (-z * (1 - Real.cos x))) := by fun_prop
  -- lower bound on `[-1,1]` by the plain Gaussian
  have hpoint : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Real.exp (-z * x ^ 2 / 2) ≤ Real.exp (-z * (1 - Real.cos x)) := by
    intro x _
    apply Real.exp_le_exp.2
    have := one_sub_cos_le_sq_div_two x
    nlinarith [hzpos]
  have hmid : (∫ x in (-1 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) ≤
      (∫ x in (-1 : ℝ)..1, Real.exp (-z * (1 - Real.cos x))) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-z * x ^ 2 / 2))).intervalIntegrable (-1) 1
    · exact hcont.intervalIntegrable (-1) 1
    · intro x hx
      exact hpoint x hx
  -- the tails are positive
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
  -- evaluate `∫_{-1}^1 e^{-zx²/2}`
  have heven1 : (∫ x in (-1 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) =
      2 * ∫ x in (0 : ℝ)..1, Real.exp (-z * x ^ 2 / 2) :=
    integral_neg_one_one_eq_two_mul (f := fun x : ℝ => Real.exp (-z * x ^ 2 / 2))
      (by fun_prop) (fun x => by simp [sq])
  have hf0 : IntegrableOn (fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) (Set.Ioi (0 : ℝ)) := by
    have h := integrable_exp_neg_mul_sq (b := z / 2) (by positivity : 0 < z / 2)
    have h1 : (fun x : ℝ => Real.exp (-(z / 2) * x ^ 2)) =
        (fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) := by
      funext x
      congr 1
      ring
    rw [h1] at h
    exact h.integrableOn
  have hioi1 := intervalIntegral.integral_Ioi_sub_Ioi (f := fun x : ℝ => Real.exp (-z * x ^ 2 / 2))
    hf0 (by norm_num : (0 : ℝ) ≤ 1)
  have hval0 := gaussian_Ioi_form hzpos
  have hT1 := integral_Ioi_one_exp_le hzpos
  have hmidval : (∫ x in (-1 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) =
      Real.sqrt (2 * π / z) - 2 * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2) := by
    rw [heven1]
    rw [← hioi1]
    rw [hval0]
    ring
  have hsq : Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z) = 1 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ z / (2 * π)) (2 * π / z)]
    rw [show (z / (2 * π)) * (2 * π / z) = 1 by field_simp, Real.sqrt_one]
  -- the error term
  have hErr : 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2)) ≤
      1 / 4000 := by
    have hsq10 : Real.sqrt (z / (2 * π)) / z ≤ 1 / 10 := by
      have hsz : Real.sqrt (2 * π * z) ≥ 10 := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [hz, Real.pi_gt_d2]
      have hid : Real.sqrt (z / (2 * π)) / z = 1 / Real.sqrt (2 * π * z) := by
        have h := sqrt_div_two_pi_div (z := z) (s := (1 : ℝ)) hzpos (by norm_num)
        simpa using h
      rw [hid]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) hsz
    have hexp8 : Real.exp (-z / 2) ≤ Real.exp (-8) := by
      apply Real.exp_le_exp.2
      linarith
    calc 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2))
        ≤ 2 * (Real.sqrt (z / (2 * π)) * ((2 / z) * Real.exp (-z / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hT1 (Real.sqrt_nonneg _)
      _ = 4 * ((Real.sqrt (z / (2 * π)) / z) * Real.exp (-z / 2)) := by ring
      _ ≤ 4 * ((1 / 10) * Real.exp (-8)) := by
          have hnn : (0 : ℝ) ≤ Real.exp (-z / 2) := (Real.exp_pos _).le
          have h1 : Real.sqrt (z / (2 * π)) / z * Real.exp (-z / 2) ≤
              (1 / 10) * Real.exp (-z / 2) :=
            mul_le_mul_of_nonneg_right hsq10 hnn
          have h2 : (1 / 10) * Real.exp (-z / 2) ≤ (1 / 10) * Real.exp (-8) := by
            apply mul_le_mul_of_nonneg_left hexp8 (by norm_num)
          nlinarith [h1, h2]
      _ ≤ 1 / 4000 := by
          have he8 : Real.exp (-8 : ℝ) ≤ 1 / 2000 := by
            have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
            have h8 : (2000 : ℝ) ≤ Real.exp 8 := by
              have h : Real.exp 8 = Real.exp 1 ^ 8 := by
                rw [← Real.exp_nat_mul 1 8]
                norm_num
              rw [h]
              have : (2000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 8 := by norm_num
              exact this.trans (pow_le_pow_left₀ (by positivity) he1 8)
            rw [show (-8 : ℝ) = -(8 : ℝ) by norm_num, Real.exp_neg]
            simpa [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2000)).mpr h8
          nlinarith [he8]
  have hmain : (1 : ℝ) - 1 / 4000 ≤
      Real.sqrt (z / (2 * π)) * (∫ x in (-1 : ℝ)..1, Real.exp (-z * (1 - Real.cos x))) := by
    have h1 : (1 : ℝ) - 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2)) ≤
        Real.sqrt (z / (2 * π)) * (∫ x in (-1 : ℝ)..1, Real.exp (-z * (1 - Real.cos x))) := by
      have h2 := mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg (z / (2 * π)))
      have h3 : Real.sqrt (z / (2 * π)) *
          (∫ x in (-1 : ℝ)..1, Real.exp (-z * x ^ 2 / 2)) =
          Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z) -
            2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2)) := by
        rw [hmidval]
        ring
      linarith [h2, h3, hsq]
    linarith [h1, hErr]
  have hS : (0 : ℝ) ≤ Real.sqrt (z / (2 * π)) := Real.sqrt_nonneg _
  rw [hJdef]
  have := mul_le_mul_of_nonneg_left htailpos hS
  linarith [hmain, this]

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

/-- `z e^{-z/4} ≤ 16 e^{-4}` for `z ≥ 16`. -/
theorem mul_exp_neg_quarter_le {z : ℝ} (hz : 16 ≤ z) :
    z * Real.exp (-z / 4) ≤ 16 * Real.exp (-4) := by
  have hF := Real.add_one_le_exp ((z - 16) / 4)
  have hEF : Real.exp (-z / 4) * Real.exp ((z - 16) / 4) = Real.exp (-4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : 0 < Real.exp (-z / 4) := Real.exp_pos _
  rw [← hEF]
  have : 0 ≤ Real.exp (-z / 4) * (16 * Real.exp ((z - 16) / 4) - z) :=
    mul_nonneg hE.le (by linarith)
  nlinarith [this]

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

/-- Two-sided `log I₀` residual `≤ 1/100` for `z ≥ 16` (plain asymptote). -/
theorem log_hairBesselI0_residual_gaussian_tight {z : ℝ} (hz : 16 ≤ z) :
    |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| ≤ (1 : ℝ) / 100 := by
  have hzpos : 0 < z := by linarith
  have hlogJ := log_hairBesselI0_eq_logJ hzpos
  have hlow := hairI0LaplaceJ_lower_cheap hz
  have hupp := hairI0LaplaceJ_upper_sharp hz
  have hJpos := hairI0LaplaceJ_pos hzpos
  have hloglow : -(1 : ℝ) / 100 ≤ Real.log (hairI0LaplaceJ z) := by
    have h1 : Real.log (1 - 1 / 4000) ≤ Real.log (hairI0LaplaceJ z) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 1 - 1 / 4000) hlow
    have h2 : -(1 : ℝ) / 100 ≤ Real.log (1 - 1 / 4000) := by
      have h := Real.one_sub_inv_le_log_of_pos (x := (1 - 1 / 4000 : ℝ)) (by norm_num)
      have h6 : (1 : ℝ) - (1 - 1 / 4000)⁻¹ = -(1 / 3999) := by norm_num
      rw [h6] at h
      linarith
    linarith [h1, h2]
  have hlogupp : Real.log (hairI0LaplaceJ z) ≤ (1 : ℝ) / 100 := by
    have h1 : Real.log (hairI0LaplaceJ z) ≤ hairI0LaplaceJ z - 1 :=
      Real.log_le_sub_one_of_pos hJpos
    have h2 : 1 / (8 * z) ≤ (1 : ℝ) / 128 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * z)]
      nlinarith
    have h3 : 1 / (5 * z ^ 2) ≤ (1 : ℝ) / 1280 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * z ^ 2)]
      nlinarith [sq_nonneg z]
    linarith [h1, hupp, h2, h3]
  have habs : |Real.log (hairI0LaplaceJ z)| ≤ (1 : ℝ) / 100 := by
    rw [abs_le]
    constructor <;> linarith
  have hfinal : |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| =
      |Real.log (hairI0LaplaceJ z)| := by
    rw [hlogJ]
    ring_nf
  rw [hfinal]
  exact habs

set_option maxHeartbeats 1600000 in
/-- Sixth-order-corrected lower bound: `1 + 1/(8z) - 1/1500 ≤ J(z)` for `z ≥ 16`. -/
theorem hairI0LaplaceJ_lower_sharp {z : ℝ} (hz : 16 ≤ z) :
    1 + 1 / (8 * z) - 1 / 1500 ≤ hairI0LaplaceJ z := by
  have hzpos : 0 < z := by linarith
  have hT1 := integral_Ioi_one_exp_le hzpos
  have hT4 := integral_Ioi_one_pow4_le hz
  have hsq10 : Real.sqrt (z / (2 * π)) / z ≤ 1 / 10 := by
    have hsz : Real.sqrt (2 * π * z) ≥ 10 := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [hz, Real.pi_gt_d2]
    have hid : Real.sqrt (z / (2 * π)) / z = 1 / Real.sqrt (2 * π * z) := by
      have h := sqrt_div_two_pi_div (z := z) (s := (1 : ℝ)) hzpos (by norm_num)
      simpa using h
    rw [hid]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) hsz
  have hSle : Real.sqrt (z / (2 * π)) ≤ z / 10 := by
    have := (div_le_iff₀ hzpos).1 hsq10
    linarith
  have he8 := exp_neg_eight_le
  have hErr1 : 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2)) ≤
      1 / 7000 := by
    have hexp8 : Real.exp (-z / 2) ≤ Real.exp (-8) := by
      apply Real.exp_le_exp.2
      linarith
    calc 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2))
        ≤ 2 * (Real.sqrt (z / (2 * π)) * ((2 / z) * Real.exp (-z / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hT1 (Real.sqrt_nonneg _)
      _ = 4 * ((Real.sqrt (z / (2 * π)) / z) * Real.exp (-z / 2)) := by ring
      _ ≤ 4 * ((1 / 10) * Real.exp (-8)) := by
          have hnn : (0 : ℝ) ≤ Real.exp (-z / 2) := (Real.exp_pos _).le
          have h1 : Real.sqrt (z / (2 * π)) / z * Real.exp (-z / 2) ≤
              (1 / 10) * Real.exp (-z / 2) :=
            mul_le_mul_of_nonneg_right hsq10 hnn
          have h2 : (1 / 10) * Real.exp (-z / 2) ≤ (1 / 10) * Real.exp (-8) := by
            apply mul_le_mul_of_nonneg_left hexp8 (by norm_num)
          nlinarith [h1, h2]
      _ ≤ 1 / 7000 := by nlinarith [he8]
  have hErr4 : (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
      ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ≤ 1 / 5500 := by
    have hS0 := Real.sqrt_nonneg (z / (2 * π))
    have hze := mul_exp_neg_quarter_le hz
    have hc : Real.exp (-4) * Real.exp (-4) = Real.exp (-8) := by
      rw [← Real.exp_add]
      norm_num
    have hc0 : 0 < Real.exp (-4) := Real.exp_pos _
    have hE0 : 0 < Real.exp (-z / 4) := Real.exp_pos _
    calc (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
          ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2))
        ≤ (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
            (Real.exp (-4) * ((4 / z) * Real.exp (-z / 4)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hT4 hS0
      _ = (59 / 180) * (Real.sqrt (z / (2 * π)) * (Real.exp (-4) * Real.exp (-z / 4))) := by
          field_simp
          norm_num
      _ ≤ (59 / 180) * ((z / 10) * (Real.exp (-4) * Real.exp (-z / 4))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hSle (by positivity)
      _ = (59 / 1800) * Real.exp (-4) * (z * Real.exp (-z / 4)) := by ring
      _ ≤ (59 / 1800) * Real.exp (-4) * (16 * Real.exp (-4)) := by
          apply mul_le_mul_of_nonneg_left hze (by positivity)
      _ = (944 / 1800) * Real.exp (-8) := by rw [← hc]; ring
      _ ≤ 1 / 5500 := by nlinarith [he8]
  have hsmall1 : 1 / (480 * z) ≤ 1 / 7680 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsmall2 : 7 / (96 * z ^ 3) ≤ 1 / 56000 := by
    have h3 : (16 : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hz 3
    have h16 : (16 : ℝ) ^ 3 = 4096 := by norm_num
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [h3, h16]
  have hc := hairI0LaplaceJ_lower_core hzpos hErr1 hErr4 hsmall1 hsmall2
  have hnum : (1 / 7000 + 1 / 5500 + 1 / 7680 + 1 / 56000 : ℝ) ≤ 1 / 1500 := by norm_num
  linarith

/-- Corrected two-sided `log I₀` residual `≤ 1/1000` for `z ≥ 16`. -/
theorem log_hairBesselI0_residual_gaussian_corrected {z : ℝ} (hz : 16 ≤ z) :
    |Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤ 1 / 1000 := by
  have hzpos : 0 < z := by linarith
  have hlogJ := log_hairBesselI0_eq_logJ hzpos
  have hlow := hairI0LaplaceJ_lower_sharp hz
  have hupp := hairI0LaplaceJ_upper_sharp hz
  have hJpos := hairI0LaplaceJ_pos hzpos
  have ht : 1 / (8 * z) ≤ (1 : ℝ) / 128 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * z)]
    nlinarith
  have ht0 : (0 : ℝ) ≤ 1 / (8 * z) := by positivity
  have hq : 1 / (16 * z ^ 2) ≤ (1 : ℝ) / 4096 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * z ^ 2)]
    nlinarith [sq_nonneg z]
  have hq' : 1 / (5 * z ^ 2) - 1 / (16 * z ^ 2) ≤ (1 : ℝ) / 1800 := by
    have h : 1 / (5 * z ^ 2) - 1 / (16 * z ^ 2) = 11 / (80 * z ^ 2) := by
      field_simp
      ring
    rw [h, div_le_iff₀ (by positivity : (0 : ℝ) < 80 * z ^ 2)]
    nlinarith [sq_nonneg z]
  -- lower bound for log J
  set t : ℝ := 1 / (8 * z) - 1 / 1500 with htdef
  have htpos : 0 < 1 + t := by
    have : (0 : ℝ) ≤ 1 / (8 * z) := ht0
    rw [htdef]
    linarith
  have hlogJlow : t - (11 / 10) * t ^ 2 ≤ Real.log (hairI0LaplaceJ z) := by
    have h1 : Real.log (1 + t) ≤ Real.log (hairI0LaplaceJ z) :=
      Real.log_le_log htpos (by rw [htdef]; linarith)
    have h2 := Real.one_sub_inv_le_log_of_pos htpos
    have h3 : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      field_simp
      ring
    have htabs : |t| ≤ 1 / 128 := by
      rw [abs_le, htdef]
      constructor <;> linarith
    have h4 : t - (11 / 10) * t ^ 2 ≤ t / (1 + t) := by
      rw [le_div_iff₀ htpos]
      have h0 : -(1 / 1500 : ℝ) ≤ t := by rw [htdef]; linarith
      nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 1 / 10 + 11 / 10 * t)]
    rw [h3] at h2
    linarith
  have hlogJupp : Real.log (hairI0LaplaceJ z) ≤ 1 / (8 * z) + 1 / (5 * z ^ 2) + 1 / 5000 := by
    have h1 : Real.log (hairI0LaplaceJ z) ≤ hairI0LaplaceJ z - 1 :=
      Real.log_le_sub_one_of_pos hJpos
    linarith [h1, hupp]
  have hfinal : Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) =
      Real.log (hairI0LaplaceJ z) - (1 / (8 * z) + 1 / (16 * z ^ 2)) := by
    rw [hlogJ]
    ring
  rw [hfinal, abs_le]
  have ht2 : (11 / 10) * t ^ 2 ≤ (1 : ℝ) / 17000 := by
    have h1 : t ≤ 1 / 128 - 1 / 1500 := by rw [htdef]; linarith
    have h0 : -(1 / 1500 : ℝ) ≤ t := by rw [htdef]; linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 128 - 1 / 1500 - t)
      (by linarith : (0 : ℝ) ≤ t + 1 / 1500)]
  constructor
  · rw [htdef] at hlogJlow ht2
    linarith
  · linarith

/-- `z`-dependent corrected residual: `≤ 1/1400 + 1/(5z²)` for `z ≥ 16`. -/
theorem log_hairBesselI0_residual_gaussian_corrected_decay {z : ℝ} (hz : 16 ≤ z) :
    |Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤
      1 / 1400 + 1 / (5 * z ^ 2) := by
  have hzpos : 0 < z := by linarith
  have hlogJ := log_hairBesselI0_eq_logJ hzpos
  have hlow := hairI0LaplaceJ_lower_sharp hz
  have hupp := hairI0LaplaceJ_upper_sharp hz
  have hJpos := hairI0LaplaceJ_pos hzpos
  have hu0 : 0 < 1 / (8 * z) := by positivity
  have hu128 : 1 / (8 * z) ≤ (1 : ℝ) / 128 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * z)]
    nlinarith
  have hu2 : (1 / (8 * z)) ^ 2 = 1 / (64 * z ^ 2) := by
    field_simp
    norm_num
  have hq : 1 / (16 * z ^ 2) = 4 * (1 / (8 * z)) ^ 2 := by
    rw [hu2]; field_simp; ring
  have hq5 : 1 / (5 * z ^ 2) = (64 / 5) * (1 / (8 * z)) ^ 2 := by
    rw [hu2]; field_simp
  set u : ℝ := 1 / (8 * z) with hu
  set t : ℝ := u - 1 / 1500 with htdef
  have htpos : 0 < 1 + t := by rw [htdef]; linarith
  have hlogJlow : t - (11 / 10) * t ^ 2 ≤ Real.log (hairI0LaplaceJ z) := by
    have h1 : Real.log (1 + t) ≤ Real.log (hairI0LaplaceJ z) :=
      Real.log_le_log htpos (by rw [htdef]; linarith)
    have h2 := Real.one_sub_inv_le_log_of_pos htpos
    have h3 : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      field_simp
      ring
    have h4 : t - (11 / 10) * t ^ 2 ≤ t / (1 + t) := by
      rw [le_div_iff₀ htpos]
      have h0 : -(1 / 1500 : ℝ) ≤ t := by rw [htdef]; linarith
      nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 1 / 10 + 11 / 10 * t)]
    rw [h3] at h2
    linarith
  have hlogJupp : Real.log (hairI0LaplaceJ z) ≤ u + 1 / (5 * z ^ 2) + 1 / 5000 := by
    have h1 : Real.log (hairI0LaplaceJ z) ≤ hairI0LaplaceJ z - 1 :=
      Real.log_le_sub_one_of_pos hJpos
    linarith [h1, hupp]
  have hfinal : Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + u + 1 / (16 * z ^ 2)) =
      Real.log (hairI0LaplaceJ z) - (u + 1 / (16 * z ^ 2)) := by
    rw [hlogJ]
    ring
  have ht2 : t ^ 2 ≤ u ^ 2 + 1 / 1500 ^ 2 := by
    rw [htdef]; nlinarith [hu0]
  have hc : (1 / 1500 : ℝ) + 11 / 10 * (1 / 1500 ^ 2) ≤ 1 / 1400 := by norm_num
  rw [hfinal, abs_le]
  constructor
  · -- lower side
    have : 5.1 * u ^ 2 ≤ 1 / (5 * z ^ 2) := by rw [hq5]; nlinarith [sq_nonneg u]
    rw [htdef] at hlogJlow ht2
    rw [hq]
    nlinarith [hlogJlow, ht2, this, sq_nonneg u]
  · -- upper side
    have : 1 / (5 * z ^ 2) - 1 / (16 * z ^ 2) ≤ 1 / (5 * z ^ 2) := by
      have : (0 : ℝ) ≤ 1 / (16 * z ^ 2) := by positivity
      linarith
    have h5 : (1 : ℝ) / 5000 ≤ 1 / 1400 := by norm_num
    linarith [hlogJupp, this, h5]
/-- `∫₁^∞ x⁴ e^{-zθ²/2} ≤ e^{-2} (4/z) e^{-z/4}` for `z ≥ 8`. -/
theorem integral_Ioi_one_pow4_le_eight {z : ℝ} (hz : 8 ≤ z) :
    ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
      Real.exp (-2) * ((4 / z) * Real.exp (-z / 4)) := by
  have hzpos : 0 < z := by linarith
  have hpoint : ∀ x ∈ Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
      Real.exp (-2) * Real.exp (-(z / 4) * x) := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hx0 : 0 < x := by linarith
    have hlog : Real.log x ≤ (x ^ 2 - 1) / 2 := by
      have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
      nlinarith [sq_nonneg (x - 1)]
    -- `x ^ 4 ≤ exp (2 x ^ 2 - 2)`
    have hx4 : x ^ 4 ≤ Real.exp (2 * x ^ 2 - 2) := by
      have h4 : Real.log (x ^ 4) = 4 * Real.log x := by
        rw [Real.log_pow]
        push_cast
        ring
      rw [← Real.log_le_iff_le_exp (by positivity : (0 : ℝ) < x ^ 4)]
      rw [h4]
      nlinarith [hlog]
    -- `x ^ 4 * exp (-z x²/4) ≤ exp (-2)`
    have hmain : x ^ 4 * Real.exp (-z * x ^ 2 / 4) ≤ Real.exp (-2) := by
      have hb : Real.exp (-z * x ^ 2 / 4) ≤ Real.exp (-2 * x ^ 2) := by
        apply Real.exp_le_exp.2
        nlinarith [hz, sq_nonneg x]
      calc x ^ 4 * Real.exp (-z * x ^ 2 / 4)
          ≤ Real.exp (2 * x ^ 2 - 2) * Real.exp (-2 * x ^ 2) :=
            mul_le_mul hx4 hb (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-2) := by
            rw [← Real.exp_add]
            ring_nf
    calc x ^ 4 * Real.exp (-z * x ^ 2 / 2)
        = (x ^ 4 * Real.exp (-z * x ^ 2 / 4)) * Real.exp (-z * x ^ 2 / 4) := by
            rw [show Real.exp (-z * x ^ 2 / 2) =
              Real.exp (-z * x ^ 2 / 4) * Real.exp (-z * x ^ 2 / 4) by
                rw [← Real.exp_add]
                ring_nf]
            ring_nf
      _ ≤ Real.exp (-2) * Real.exp (-z * x ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
      _ ≤ Real.exp (-2) * Real.exp (-(z / 4) * x) := by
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
      ∫ x in Set.Ioi (1 : ℝ), Real.exp (-2) * Real.exp (-(z / 4) * x) := by
    apply setIntegral_mono_on hf
    · exact (exp_neg_integrableOn_Ioi 1 (by positivity : 0 < z / 4)).const_mul _
    · exact measurableSet_Ioi
    · intro x hx
      exact hpoint x hx
  have hval := integral_exp_mul_Ioi (a := -(z / 4)) (by linarith) 1
  have hconst : ∫ x in Set.Ioi (1 : ℝ), Real.exp (-2) * Real.exp (-(z / 4) * x) =
      Real.exp (-2) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-(z / 4) * x) :=
    integral_const_mul _ _
  rw [hconst, hval] at hmono
  calc ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
        Real.exp (-2) * (-Real.exp (-(z / 4) * 1) / -(z / 4)) := hmono
    _ = Real.exp (-2) * ((4 / z) * Real.exp (-z / 4)) := by
        field_simp


/-- `exp(-11/3) ≤ 1/30`. -/
theorem exp_neg_11_3_le : Real.exp (-(11 / 3 : ℝ)) ≤ 1 / 30 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have h : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul 1 3]
      norm_num
    rw [h]
    have : (20 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 3)
  have h23 : (5 / 3 : ℝ) ≤ Real.exp (2 / 3) := by
    have h := Real.add_one_le_exp (2 / 3 : ℝ)
    linarith
  have hprod : Real.exp (11 / 3 : ℝ) = Real.exp 3 * Real.exp (2 / 3) := by
    rw [← Real.exp_add]
    norm_num
  have hge : (30 : ℝ) ≤ Real.exp (11 / 3 : ℝ) := by
    rw [hprod]
    have hnum : (30 : ℝ) ≤ 20 * (5 / 3) := by norm_num
    exact hnum.trans (mul_le_mul h3 h23 (by norm_num) (by positivity))
  rw [Real.exp_neg]
  have hle : (Real.exp (11 / 3 : ℝ))⁻¹ ≤ ((30 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hge
  simpa [one_div] using hle

/-- `z e^{-z/4} ≤ 8 e^{-2}` for `z ≥ 8`. -/
theorem mul_exp_neg_quarter_le_eight {z : ℝ} (hz : 8 ≤ z) :
    z * Real.exp (-z / 4) ≤ 8 * Real.exp (-2) := by
  have hF := Real.add_one_le_exp ((z - 8) / 4)
  have hEF : Real.exp (-z / 4) * Real.exp ((z - 8) / 4) = Real.exp (-2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : 0 < Real.exp (-z / 4) := Real.exp_pos _
  rw [← hEF]
  have : 0 ≤ Real.exp (-z / 4) * (8 * Real.exp ((z - 8) / 4) - z) :=
    mul_nonneg hE.le (by linarith)
  nlinarith [this]

/-- Tail estimate for `z ≥ 8`: the `[1,π]` pieces are at most `1/70` after scaling. -/
theorem hairI0LaplaceJ_tail_le_eight {z : ℝ} (hz : 8 ≤ z) :
    2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) +
      (π / 2) * Real.exp (-z))) ≤ 1 / 70 := by
  have hzpos : 0 < z := by linarith
  have ha : (11 / 24 : ℝ) ≤ 1 - Real.cos 1 := one_sub_cos_one_ge
  have hsin : (5 / 6 : ℝ) ≤ Real.sin 1 := sin_one_ge
  have hsinpos : 0 < Real.sin 1 := sin_one_pos
  have hA : Real.exp (-z * (1 - Real.cos 1)) ≤ 1 / 30 := by
    have h1 : (11 / 3 : ℝ) ≤ z * (1 - Real.cos 1) := by
      have h := mul_le_mul hz ha (by norm_num) (by linarith : (0 : ℝ) ≤ z)
      linarith
    rw [show -z * (1 - Real.cos 1) = -(z * (1 - Real.cos 1)) by ring]
    exact (Real.exp_le_exp.2 (by linarith)).trans exp_neg_11_3_le
  have hze : z * Real.exp (-z) ≤ 8 * Real.exp (-8) := by
    have h1 : z - 7 ≤ Real.exp (z - 8) := by
      have h := Real.add_one_le_exp (z - 8)
      linarith
    have h2 : z ≤ 8 * Real.exp (z - 8) := by linarith
    have h3 : z * Real.exp (-(z - 8)) ≤ 8 := by
      calc z * Real.exp (-(z - 8)) ≤ (8 * Real.exp (z - 8)) * Real.exp (-(z - 8)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 8 * (Real.exp (z - 8) * Real.exp (-(z - 8))) := by ring
        _ = 8 * Real.exp ((z - 8) + -(z - 8)) := by rw [Real.exp_add]
        _ = 8 := by simp
    calc z * Real.exp (-z) = Real.exp (-8) * (z * Real.exp (-(z - 8))) := by
          rw [show -z = -8 + -(z - 8) by ring, Real.exp_add]
          ring
      _ ≤ Real.exp (-8) * 8 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = 8 * Real.exp (-8) := by ring
  have hsqrt : Real.sqrt (z / (2 * π)) / z ≤ 1 / 7 := by
    have hsz : Real.sqrt (2 * π * z) ≥ 7 := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [hz, Real.pi_gt_d2]
    have hid : Real.sqrt (z / (2 * π)) / z = 1 / Real.sqrt (2 * π * z) := by
      have h := sqrt_div_two_pi_div (z := z) (s := (1 : ℝ)) hzpos (by norm_num)
      simpa using h
    rw [hid]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) hsz
  have h1 : 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1))) ≤
      1 / 87 := by
    have hstep : 2 * (Real.sqrt (z / (2 * π)) *
        (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1))) ≤
        2 * ((Real.sqrt (z / (2 * π)) / z) * (1 / (5 / 6)) * (1 / 30)) := by
      have : Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) ≤
          (1 / 30) / (z * (5 / 6)) := by
        apply div_le_div₀ (by norm_num) hA (by positivity) _
        · nlinarith [hzpos, hsin]
      calc 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1)))
          ≤ 2 * (Real.sqrt (z / (2 * π)) * ((1 / 30) / (z * (5 / 6)))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
        _ = 2 * ((Real.sqrt (z / (2 * π)) / z) * (1 / (5 / 6)) * (1 / 30)) := by
            field_simp
    refine hstep.trans ?_
    nlinarith [hsqrt]
  have h2 : 2 * (Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z))) ≤ 1 / 450 := by
    have hsq4 : Real.sqrt (z / (2 * π)) ≤ z / 4 := by
      apply Real.sqrt_le_iff.2
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
        nlinarith [hz, Real.pi_gt_three, sq_nonneg z]
    have hpi : (π / 2) ≤ (63 : ℝ) / 40 := by
      have h := Real.pi_lt_d2
      linarith
    have he8 := exp_neg_eight_le
    calc 2 * (Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z)))
        ≤ 2 * ((z / 4) * ((63 / 40) * (8 * Real.exp (-8) / z))) := by
          have hz4 : Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z)) ≤
              (z / 4) * ((63 / 40) * (8 * Real.exp (-8) / z)) := by
            apply mul_le_mul hsq4 _ (by positivity) (by positivity)
            apply mul_le_mul hpi _ (Real.exp_pos _).le (by norm_num)
            rw [le_div_iff₀ hzpos]
            linarith [hze]
          exact mul_le_mul_of_nonneg_left hz4 (by norm_num)
      _ = 4 * (63 / 40) * Real.exp (-8) := by
          field_simp [hzpos.ne']
          ring
      _ ≤ 4 * (63 / 40) * (1 / 2980) := by
          have := mul_le_mul_of_nonneg_left he8 (by norm_num : (0 : ℝ) ≤ 4 * (63 / 40))
          linarith [this]
      _ ≤ 1 / 450 := by norm_num
  have hdist : 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) +
      (π / 2) * Real.exp (-z))) =
      2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1))) +
      2 * (Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z))) := by ring
  linarith [h1, h2, hdist]

/-- Upper bound for `z ≥ 8`: `J(z) ≤ 1 + 1/(8z) + 1/(5z²) + 1/70`. -/
theorem hairI0LaplaceJ_upper_sharp_eight {z : ℝ} (hz : 8 ≤ z) :
    hairI0LaplaceJ z ≤ 1 + 1 / (8 * z) + 1 / (5 * z ^ 2) + 1 / 70 :=
  hairI0LaplaceJ_upper_core (by linarith) (hairI0LaplaceJ_tail_le_eight hz)

/-- Lower bound for `z ≥ 8`: `1 + 1/(8z) - 1/50 ≤ J(z)`. -/
theorem hairI0LaplaceJ_lower_sharp_eight {z : ℝ} (hz : 8 ≤ z) :
    1 + 1 / (8 * z) - 1 / 50 ≤ hairI0LaplaceJ z := by
  have hzpos : 0 < z := by linarith
  have hT1 := integral_Ioi_one_exp_le hzpos
  have hT4 := integral_Ioi_one_pow4_le_eight hz
  have hsq10 : Real.sqrt (z / (2 * π)) / z ≤ 1 / 7 := by
    have hsz : Real.sqrt (2 * π * z) ≥ 7 := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [hz, Real.pi_gt_d2]
    have hid : Real.sqrt (z / (2 * π)) / z = 1 / Real.sqrt (2 * π * z) := by
      have h := sqrt_div_two_pi_div (z := z) (s := (1 : ℝ)) hzpos (by norm_num)
      simpa using h
    rw [hid]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) hsz
  have hSle : Real.sqrt (z / (2 * π)) ≤ z / 7 := by
    have := (div_le_iff₀ hzpos).1 hsq10
    linarith
  have he4 := exp_neg_four_le
  have hErr1 : 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2)) ≤
      1 / 90 := by
    have hexp4 : Real.exp (-z / 2) ≤ Real.exp (-4) := by
      apply Real.exp_le_exp.2
      linarith
    calc 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2))
        ≤ 2 * (Real.sqrt (z / (2 * π)) * ((2 / z) * Real.exp (-z / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hT1 (Real.sqrt_nonneg _)
      _ = 4 * ((Real.sqrt (z / (2 * π)) / z) * Real.exp (-z / 2)) := by ring
      _ ≤ 4 * ((1 / 7) * Real.exp (-4)) := by
          have hnn : (0 : ℝ) ≤ Real.exp (-z / 2) := (Real.exp_pos _).le
          have h1 : Real.sqrt (z / (2 * π)) / z * Real.exp (-z / 2) ≤
              (1 / 7) * Real.exp (-z / 2) :=
            mul_le_mul_of_nonneg_right hsq10 hnn
          have h2 : (1 / 7) * Real.exp (-z / 2) ≤ (1 / 7) * Real.exp (-4) := by
            apply mul_le_mul_of_nonneg_left hexp4 (by norm_num)
          nlinarith [h1, h2]
      _ ≤ 1 / 90 := by nlinarith [he4]
  have hErr4 : (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
      ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ≤ 1 / 140 := by
    have hS0 := Real.sqrt_nonneg (z / (2 * π))
    have hze := mul_exp_neg_quarter_le_eight hz
    have hc : Real.exp (-2) * Real.exp (-2) = Real.exp (-4) := by
      rw [← Real.exp_add]
      norm_num
    have hc0 : 0 < Real.exp (-2) := Real.exp_pos _
    have hE0 : 0 < Real.exp (-z / 4) := Real.exp_pos _
    calc (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
          ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2))
        ≤ (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
            (Real.exp (-2) * ((4 / z) * Real.exp (-z / 4)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hT4 hS0
      _ = (59 / 180) * (Real.sqrt (z / (2 * π)) * (Real.exp (-2) * Real.exp (-z / 4))) := by
          field_simp
          norm_num
      _ ≤ (59 / 180) * ((z / 7) * (Real.exp (-2) * Real.exp (-z / 4))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hSle (by positivity)
      _ = (59 / 1260) * Real.exp (-2) * (z * Real.exp (-z / 4)) := by ring
      _ ≤ (59 / 1260) * Real.exp (-2) * (8 * Real.exp (-2)) := by
          apply mul_le_mul_of_nonneg_left hze (by positivity)
      _ = (472 / 1260) * Real.exp (-4) := by rw [← hc]; ring
      _ ≤ 1 / 140 := by nlinarith [he4]
  have hsmall1 : 1 / (480 * z) ≤ 1 / 3840 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsmall2 : 7 / (96 * z ^ 3) ≤ 1 / 7000 := by
    have h3 : (8 : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hz 3
    have h8 : (8 : ℝ) ^ 3 = 512 := by norm_num
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [h3, h8]
  have hc := hairI0LaplaceJ_lower_core hzpos hErr1 hErr4 hsmall1 hsmall2
  have hnum : (1 / 90 + 1 / 140 + 1 / 3840 + 1 / 7000 : ℝ) ≤ 1 / 50 := by norm_num
  linarith

/-- Corrected two-sided `log I₀` residual `≤ 1/40` for `z ≥ 8`. -/
theorem log_hairBesselI0_residual_gaussian_corrected_eight {z : ℝ} (hz : 8 ≤ z) :
    |Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤ 1 / 40 := by
  have hzpos : 0 < z := by linarith
  have hlogJ := log_hairBesselI0_eq_logJ hzpos
  have hlow := hairI0LaplaceJ_lower_sharp_eight hz
  have hupp := hairI0LaplaceJ_upper_sharp_eight hz
  have hJpos := hairI0LaplaceJ_pos hzpos
  have hu0 : 0 < 1 / (8 * z) := by positivity
  have hu64 : 1 / (8 * z) ≤ (1 : ℝ) / 64 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * z)]
    nlinarith
  have hw0 : (0 : ℝ) ≤ 1 / (16 * z ^ 2) := by positivity
  have hq : 1 / (16 * z ^ 2) ≤ (1 : ℝ) / 1024 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * z ^ 2)]
    nlinarith [hz, sq_nonneg z]
  have hq5 : 1 / (5 * z ^ 2) ≤ (1 : ℝ) / 320 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * z ^ 2)]
    nlinarith [hz, sq_nonneg z]
  set t : ℝ := 1 / (8 * z) - 1 / 50 with htdef
  have h0 : -(1 / 50 : ℝ) ≤ t := by rw [htdef]; linarith
  have htpos : 0 < 1 + t := by linarith
  have hlogJlow : t - (11 / 10) * t ^ 2 ≤ Real.log (hairI0LaplaceJ z) := by
    have h1 : Real.log (1 + t) ≤ Real.log (hairI0LaplaceJ z) :=
      Real.log_le_log htpos (by rw [htdef]; linarith)
    have h2 := Real.one_sub_inv_le_log_of_pos htpos
    have h3 : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      field_simp
      ring
    have h4 : t - (11 / 10) * t ^ 2 ≤ t / (1 + t) := by
      rw [le_div_iff₀ htpos]
      nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 1 / 10 + 11 / 10 * t)]
    rw [h3] at h2
    linarith
  have hlogJupp : Real.log (hairI0LaplaceJ z) ≤ 1 / (8 * z) + 1 / (5 * z ^ 2) + 1 / 70 := by
    have h1 : Real.log (hairI0LaplaceJ z) ≤ hairI0LaplaceJ z - 1 :=
      Real.log_le_sub_one_of_pos hJpos
    linarith [h1, hupp]
  have hfinal : Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) =
      Real.log (hairI0LaplaceJ z) - (1 / (8 * z) + 1 / (16 * z ^ 2)) := by
    rw [hlogJ]
    ring
  have ht2 : t ^ 2 ≤ 1 / 2500 := by
    have h1 : t ≤ 1 / 64 - 1 / 50 := by rw [htdef]; linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t + 1 / 50)
      (by linarith : (0 : ℝ) ≤ 1 / 50 - t)]
  rw [hfinal, abs_le]
  constructor
  · rw [htdef] at hlogJlow ht2
    linarith
  · linarith

/-- Plain `log I₀` residual `≤ 1/20` for `z ≥ 8` (previously `z ≥ 11`). -/
theorem log_hairBesselI0_residual_gaussian_eight {z : ℝ} (hz : 8 ≤ z) :
    |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| ≤ (1 : ℝ) / 20 := by
  have hzpos : 0 < z := by linarith
  have hc := log_hairBesselI0_residual_gaussian_corrected_eight hz
  have hu64 : 1 / (8 * z) ≤ (1 : ℝ) / 64 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * z)]
    nlinarith
  have hq : 1 / (16 * z ^ 2) ≤ (1 : ℝ) / 1024 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * z ^ 2)]
    nlinarith [hz, sq_nonneg z]
  have hu0 : 0 < 1 / (8 * z) := by positivity
  have hw0 : (0 : ℝ) ≤ 1 / (16 * z ^ 2) := by positivity
  rw [abs_le] at hc ⊢
  constructor <;> linarith [hc.1, hc.2]
