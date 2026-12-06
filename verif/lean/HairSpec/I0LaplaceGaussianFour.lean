import HairSpec.I0LaplaceGaussianSharp2

/-!
# Corrected `log I₀` residual down to `z ≥ 4`

Widens the Gaussian window from `[-1,1]` to `[-2,2]` (the quartic/sextic cosine
bounds are valid on `[0,2]`), so the truncation tails decay like `e^{-2z}` instead of
`e^{-z/2}`:

* `J(z) ≥ 1 + 1/(8z) - 1/300` for `z ≥ 4`;
* `J(z) ≤ 1 + 1/(8z) + 3/(5z²) + 1/90` for `z ≥ 4`;
* `|log I₀(z) - (z - log(2πz)/2 + 1/(8z) + 1/(16z²))| ≤ 1/20` for `z ≥ 4`;
* the plain residual `≤ 1/11` for `z ≥ 4` (previously `1/5`).

No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory Filter
open scoped Topology

/-- `√(π/(z/3)) √(z/2π) = √(3/2)`. -/
theorem sqrt_pi_div_mul_sqrt_three {z : ℝ} (hz : 0 < z) :
    Real.sqrt (π / (z / 3)) * Real.sqrt (z / (2 * π)) = Real.sqrt (3 / 2) := by
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ π / (z / 3)) (z / (2 * π))]
  congr 1
  field_simp

/-- `1 - cos x ≤ x²/2 - x⁴/24 + x⁶/720` on `[-2,2]`. -/
theorem one_sub_cos_le_sextic_two {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    1 - Real.cos x ≤ x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 := by
  have habs := abs_le.2 hx
  have h := cos_ge_sextic (x := |x|) ⟨abs_nonneg x, by linarith⟩
  rw [Real.cos_abs] at h
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h4 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have h6 : |x| ^ 6 = x ^ 6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [h2, h4, h6] at h
  linarith

/-- `cos 2 ≤ -2/5`. -/
theorem cos_two_le : Real.cos 2 ≤ -2 / 5 := by
  have h1 := cos_le_one_sub_sq_div_two_add_pow_four (x := 1) (by norm_num) (by norm_num)
  have hpos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have h := Real.cos_two_mul (1 : ℝ)
  have e : (2 : ℝ) * 1 = 2 := by norm_num
  rw [e] at h
  nlinarith [h1, hpos]

/-- Tail estimate on `[2, π]`: `∫₂^π e^{-z(1-cos θ)} ≤ (π-2) e^{-7z/5}`. -/
theorem exp_neg_two_sub_cos_tail {z : ℝ} (hz : 0 < z) :
    ∫ θ in (2 : ℝ)..π, Real.exp (-z * (1 - Real.cos θ)) ≤
      (π - 2) * Real.exp (-(7 * z / 5)) := by
  have hle : (2 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hcont : Continuous (fun θ : ℝ => Real.exp (-z * (1 - Real.cos θ))) := by fun_prop
  have hmono : (∫ θ in (2 : ℝ)..π, Real.exp (-z * (1 - Real.cos θ))) ≤
      ∫ θ in (2 : ℝ)..π, Real.exp (-(7 * z / 5)) := by
    apply intervalIntegral.integral_mono_on hle
    · exact hcont.intervalIntegrable 2 π
    · exact intervalIntegrable_const
    · intro θ hθ
      have hc : Real.cos θ ≤ Real.cos 2 :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hθ.2 hθ.1
      have := cos_two_le
      apply Real.exp_le_exp.2
      nlinarith [hz, hc, this]
  have hval : (∫ θ in (2 : ℝ)..π, Real.exp (-(7 * z / 5))) = (π - 2) * Real.exp (-(7 * z / 5)) := by
    rw [intervalIntegral.integral_const]
    simp
  linarith [hmono, hval]

/-- `exp(-6) ≤ 1/400`. -/
theorem exp_neg_six_le : Real.exp (-6 : ℝ) ≤ 1 / 400 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h6 : (400 : ℝ) ≤ Real.exp 6 := by
    have h : Real.exp 6 = Real.exp 1 ^ 6 := by
      rw [← Real.exp_nat_mul 1 6]
      norm_num
    rw [h]
    have : (400 : ℝ) ≤ (2.7182818283 : ℝ) ^ 6 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 6)
  rw [show (-6 : ℝ) = -(6 : ℝ) by norm_num, Real.exp_neg]
  simpa [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 400)).mpr h6

/-- `exp(-28/5) ≤ 1/230`. -/
theorem exp_neg_28_5_le : Real.exp (-(28 / 5 : ℝ)) ≤ 1 / 230 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h5 : (148 : ℝ) ≤ Real.exp 5 := by
    have h : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul 1 5]
      norm_num
    rw [h]
    have : (148 : ℝ) ≤ (2.7182818283 : ℝ) ^ 5 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 5)
  have h35 : (8 / 5 : ℝ) ≤ Real.exp (3 / 5) := by
    have h := Real.add_one_le_exp (3 / 5 : ℝ)
    linarith
  have hprod : Real.exp (28 / 5 : ℝ) = Real.exp 5 * Real.exp (3 / 5) := by
    rw [← Real.exp_add]
    norm_num
  have hge : (230 : ℝ) ≤ Real.exp (28 / 5 : ℝ) := by
    rw [hprod]
    have hnum : (230 : ℝ) ≤ 148 * (8 / 5) := by norm_num
    exact hnum.trans (mul_le_mul h5 h35 (by norm_num) (by positivity))
  rw [Real.exp_neg]
  have hle : (Real.exp (28 / 5 : ℝ))⁻¹ ≤ ((230 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hge
  simpa [one_div] using hle

/-- `z e^{-z} ≤ 4 e^{-4}` for `z ≥ 4`. -/
theorem mul_exp_neg_le_four {z : ℝ} (hz : 4 ≤ z) :
    z * Real.exp (-z) ≤ 4 * Real.exp (-4) := by
  have hF := Real.add_one_le_exp (z - 4)
  have hEF : Real.exp (-z) * Real.exp (z - 4) = Real.exp (-4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : 0 < Real.exp (-z) := Real.exp_pos _
  rw [← hEF]
  have : 0 ≤ Real.exp (-z) * (4 * Real.exp (z - 4) - z) :=
    mul_nonneg hE.le (by linarith)
  nlinarith [this]

/-- `z e^{-7z/5} ≤ 4 e^{-28/5}` for `z ≥ 4`. -/
theorem mul_exp_neg_seven_fifths_le {z : ℝ} (hz : 4 ≤ z) :
    z * Real.exp (-(7 * z / 5)) ≤ 4 * Real.exp (-(28 / 5)) := by
  have hF := Real.add_one_le_exp (7 * (z - 4) / 5)
  have hEF : Real.exp (-(7 * z / 5)) * Real.exp (7 * (z - 4) / 5) = Real.exp (-(28 / 5)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : 0 < Real.exp (-(7 * z / 5)) := Real.exp_pos _
  rw [← hEF]
  have : 0 ≤ Real.exp (-(7 * z / 5)) * (4 * Real.exp (7 * (z - 4) / 5) - z) :=
    mul_nonneg hE.le (by linarith)
  nlinarith [this]

/-- `∫₂^∞ e^{-zx²/2} ≤ e^{-2z}/z`. -/
theorem integral_Ioi_two_exp_le {z : ℝ} (hz : 0 < z) :
    ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x ^ 2 / 2) ≤ Real.exp (-2 * z) / z := by
  have hf0 : IntegrableOn (fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) (Set.Ioi (0 : ℝ)) := by
    have h := integrable_exp_neg_mul_sq (b := z / 2) (by positivity : 0 < z / 2)
    have h1 : (fun x : ℝ => Real.exp (-(z / 2) * x ^ 2)) =
        (fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) := by
      funext x
      congr 1
      ring
    rw [h1] at h
    exact h.integrableOn
  have hmono : ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x ^ 2 / 2) ≤
      ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x) := by
    apply setIntegral_mono_on
    · exact hf0.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))
    · exact exp_neg_integrableOn_Ioi 2 hz
    · exact measurableSet_Ioi
    · intro x hx
      have hx2 : (2 : ℝ) ≤ x := le_of_lt hx
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ x - 2), hz]
  have hval := integral_exp_mul_Ioi (a := -z) (by linarith) 2
  rw [hval] at hmono
  have : -Real.exp (-z * 2) / -z = Real.exp (-2 * z) / z := by
    rw [neg_div_neg_eq, show -z * 2 = -2 * z by ring]
  linarith

/-- `∫₂^∞ x⁴ e^{-zx²/2} ≤ 4 e^{-2} (2/z) e^{-z}` for `z ≥ 4`. -/
theorem integral_Ioi_two_pow4_le {z : ℝ} (hz : 4 ≤ z) :
    ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
      4 * Real.exp (-2) * ((2 / z) * Real.exp (-z)) := by
  have hzpos : 0 < z := by linarith
  have hpoint : ∀ x ∈ Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
      4 * Real.exp (-2) * Real.exp (-(z / 2) * x) := by
    intro x hx
    have hx2 : (2 : ℝ) ≤ x := le_of_lt hx
    have hy : x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2 - 1) := by
      have h := Real.add_one_le_exp (x ^ 2 / 2 - 1)
      linarith
    have hy2 : (x ^ 2 / 2) ^ 2 ≤ Real.exp (x ^ 2 / 2 - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hy 2
    have hx4 : x ^ 4 ≤ 4 * Real.exp (x ^ 2 - 2) := by
      have h : Real.exp (x ^ 2 / 2 - 1) ^ 2 = Real.exp (x ^ 2 - 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h] at hy2
      nlinarith [hy2]
    have hexp : Real.exp (x ^ 2 - 2) * Real.exp (-z * x ^ 2 / 2) ≤
        Real.exp (-2) * Real.exp (-(z / 2) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z - 4)
          (mul_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ x - 1)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ x - 2)]
    have hE := Real.exp_pos (-z * x ^ 2 / 2)
    calc x ^ 4 * Real.exp (-z * x ^ 2 / 2)
        ≤ (4 * Real.exp (x ^ 2 - 2)) * Real.exp (-z * x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hx4 hE.le
      _ = 4 * (Real.exp (x ^ 2 - 2) * Real.exp (-z * x ^ 2 / 2)) := by ring
      _ ≤ 4 * (Real.exp (-2) * Real.exp (-(z / 2) * x)) :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = 4 * Real.exp (-2) * Real.exp (-(z / 2) * x) := by ring
  have hf4 : IntegrableOn (fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) (Set.Ioi (2 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := z / 2) (by positivity : 0 < z / 2)
      (s := (4 : ℝ)) (by norm_num)
    have h1 : (fun x : ℝ => x ^ (4 : ℝ) * Real.exp (-(z / 2) * x ^ 2)) =
        (fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) := by
      funext x
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
      congr 1
      ring
    rw [h1] at h
    exact h.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))
  have hmono : ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
      ∫ x in Set.Ioi (2 : ℝ), 4 * Real.exp (-2) * Real.exp (-(z / 2) * x) := by
    apply setIntegral_mono_on hf4
    · exact (exp_neg_integrableOn_Ioi 2 (by positivity : 0 < z / 2)).const_mul _
    · exact measurableSet_Ioi
    · intro x hx
      exact hpoint x hx
  have hval := integral_exp_mul_Ioi (a := -(z / 2)) (by linarith) 2
  have hconst : ∫ x in Set.Ioi (2 : ℝ), 4 * Real.exp (-2) * Real.exp (-(z / 2) * x) =
      4 * Real.exp (-2) * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-(z / 2) * x) :=
    integral_const_mul _ _
  rw [hconst, hval] at hmono
  have e1 : -(z / 2) * 2 = -z := by ring
  rw [e1] at hmono
  calc ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
        4 * Real.exp (-2) * (-Real.exp (-z) / -(z / 2)) := hmono
    _ = 4 * Real.exp (-2) * ((2 / z) * Real.exp (-z)) := by
        field_simp

/-- For even continuous `f`, the integral over `[-2,2]` is twice that over `[0,2]`. -/
theorem integral_neg_two_two_eq_two_mul {f : ℝ → ℝ} (hc : Continuous f)
    (hfe : ∀ x, f (-x) = f x) :
    ∫ x in (-2 : ℝ)..2, f x = 2 * ∫ x in (0 : ℝ)..2, f x := by
  have hcomp : (∫ x in (0 : ℝ)..2, f (-x)) = ∫ x in (-2 : ℝ)..(0 : ℝ), f x := by
    have h := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := 2)
    simpa only [neg_zero] using h
  rw [show (fun x : ℝ => f (-x)) = f from funext hfe] at hcomp
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-2 : ℝ) 0) (hc.intervalIntegrable (0 : ℝ) 2)
  linarith [hadj, hcomp]


/-- `∫₀¹ f ≤ ∫_{(0,∞)} f` for nonnegative integrable `f`. -/
theorem integral_zero_two_le_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi (0 : ℝ)))
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x) :
    ∫ x in (0 : ℝ)..2, f x ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  apply setIntegral_mono_set (t := Set.Ioi (0 : ℝ)) hf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpos x hx
  · filter_upwards with x hx
    exact hx.1


/-- The second-order term is at most `3/(5z²)`. -/
theorem second_order_term_le_three {z : ℝ} (hzpos : 0 < z) :
    Real.sqrt (z / (2 * π)) *
        ((1 / 2) * (z / 24) ^ 2 * (2 * (105 * Real.sqrt (π / (z / 3)) /
          (32 * (z / 3) ^ 4)))) ≤ 3 / (5 * z ^ 2) := by
  have hsp := sqrt_pi_div_mul_sqrt_three hzpos
  have heq : Real.sqrt (z / (2 * π)) *
      ((1 / 2) * (z / 24) ^ 2 * (2 * (105 * Real.sqrt (π / (z / 3)) /
        (32 * (z / 3) ^ 4)))) =
      ((1 / 2) * (z / 24) ^ 2 * (2 * (105 / (32 * (z / 3) ^ 4)))) *
        Real.sqrt (3 / 2) := by
    rw [show Real.sqrt (z / (2 * π)) *
        ((1 / 2) * (z / 24) ^ 2 * (2 * (105 * Real.sqrt (π / (z / 3)) /
          (32 * (z / 3) ^ 4)))) =
        ((1 / 2) * (z / 24) ^ 2 * (2 * (105 / (32 * (z / 3) ^ 4)))) *
          (Real.sqrt (π / (z / 3)) * Real.sqrt (z / (2 * π))) from by ring]
    rw [hsp]
  rw [heq]
  have hsqrt : Real.sqrt (3 / 2 : ℝ) ≤ 5 / 4 := by
    apply Real.sqrt_le_iff.2
    constructor <;> norm_num
  have hstep : ((1 / 2) * (z / 24) ^ 2 * (2 * (105 / (32 * (z / 3) ^ 4)))) *
      Real.sqrt (3 / 2) ≤
      ((1 / 2) * (z / 24) ^ 2 * (2 * (105 / (32 * (z / 3) ^ 4)))) * (5 / 4) := by
    apply mul_le_mul_of_nonneg_left hsqrt (by positivity)
  refine hstep.trans ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * z ^ 2)]
  field_simp
  nlinarith [sq_nonneg z, hzpos]


/-- Upper bound for the middle piece of `J`. -/
theorem hairI0LaplaceJ_middle_upper_two {z : ℝ} (hzpos : 0 < z) :
    Real.sqrt (z / (2 * π)) * (∫ x in (-2 : ℝ)..2, Real.exp (-z * (1 - Real.cos x))) ≤
      1 + 1 / (8 * z) + 3 / (5 * z ^ 2) := by
  -- pointwise bound on [0,1]
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 2, Real.exp (-z * (1 - Real.cos x)) ≤
      Real.exp (-z * x ^ 2 / 2) + (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
        (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(z / 3) * x ^ 2)) := by
    intro x hx
    have hq : x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by
      have := cos_le_one_sub_sq_div_two_add_pow_four hx.1 hx.2
      linarith
    have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx.2, hx.1]
    have hx8 : (0 : ℝ) ≤ x ^ 8 := by positivity
    have hu : (0 : ℝ) ≤ z * (x ^ 4 / 24) := by positivity
    have hE1 : Real.exp (-z * (1 - Real.cos x)) ≤ Real.exp (-z * x ^ 2 / 2 + z * (x ^ 4 / 24)) := by
      apply Real.exp_le_exp.2
      nlinarith [hq, hzpos]
    have hE3 : Real.exp (-z * x ^ 2 / 2 + z * (x ^ 4 / 24)) =
        Real.exp (-z * x ^ 2 / 2) * Real.exp (z * (x ^ 4 / 24)) := by
      rw [← Real.exp_add]
    have hE5 := exp_le_one_add_add_sq_mul_exp hu
    have hE4 : Real.exp (-z * x ^ 2 / 2 + z * (x ^ 4 / 24)) ≤ Real.exp (-(z / 3) * x ^ 2) := by
      apply Real.exp_le_exp.2
      have hx4 : x ^ 4 ≤ 4 * x ^ 2 := by nlinarith [hx2, sq_nonneg x]
      nlinarith [mul_le_mul_of_nonneg_left hx4 hzpos.le, hzpos]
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
            (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(z / 3) * x ^ 2)) := by
          have hnn : (0 : ℝ) ≤ (1 / 2) * (z / 24) ^ 2 * x ^ 8 := by positivity
          have hle := mul_le_mul_of_nonneg_left hE4 hnn
          linarith [hle]
  -- integrate over [0,1]
  have hint : (∫ x in (0 : ℝ)..2, Real.exp (-z * (1 - Real.cos x))) ≤
      (∫ x in (0 : ℝ)..2, Real.exp (-z * x ^ 2 / 2)) +
        (z / 24) * (∫ x in (0 : ℝ)..2, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
        (1 / 2) * (z / 24) ^ 2 * (∫ x in (0 : ℝ)..2, x ^ 8 * Real.exp (-(z / 3) * x ^ 2)) := by
    have hmono : (∫ x in (0 : ℝ)..2, Real.exp (-z * (1 - Real.cos x))) ≤
        ∫ x in (0 : ℝ)..2, (Real.exp (-z * x ^ 2 / 2) +
          (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
          (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(z / 3) * x ^ 2))) := by
      apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2)
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-z * (1 - Real.cos x)))).intervalIntegrable 0 2
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-z * x ^ 2 / 2) +
          (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
          (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(z / 3) * x ^ 2)))).intervalIntegrable 0 2
      · intro x hx
        exact hpoint x hx
    have hsplit : (∫ x in (0 : ℝ)..2, (Real.exp (-z * x ^ 2 / 2) +
          (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
          (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(z / 3) * x ^ 2)))) =
        (∫ x in (0 : ℝ)..2, Real.exp (-z * x ^ 2 / 2)) +
        (z / 24) * (∫ x in (0 : ℝ)..2, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
        (1 / 2) * (z / 24) ^ 2 * (∫ x in (0 : ℝ)..2, x ^ 8 * Real.exp (-(z / 3) * x ^ 2)) := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-z * x ^ 2 / 2))).intervalIntegrable 0 2
      · exact (by fun_prop : Continuous (fun x : ℝ => (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)))).intervalIntegrable 0 2
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-z * x ^ 2 / 2) +
          (z / 24) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)))).intervalIntegrable 0 2
      · exact (by fun_prop : Continuous (fun x : ℝ => (1 / 2) * (z / 24) ^ 2 * (x ^ 8 * Real.exp (-(z / 3) * x ^ 2)))).intervalIntegrable 0 2
    rw [hsplit] at hmono
    exact hmono
  -- the three pieces
  have hI0 : (∫ x in (0 : ℝ)..2, Real.exp (-z * x ^ 2 / 2)) ≤ Real.sqrt (2 * π / z) / 2 := by
    refine (integral_zero_two_le_Ioi (f := fun x : ℝ => Real.exp (-z * x ^ 2 / 2)) ?_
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
  have hI4 : (∫ x in (0 : ℝ)..2, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ≤
      3 * Real.sqrt (2 * π / z) / (2 * z ^ 2) := by
    refine (integral_zero_two_le_Ioi (f := fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ?_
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
  have hI8 : (∫ x in (0 : ℝ)..2, x ^ 8 * Real.exp (-(z / 3) * x ^ 2)) ≤
      105 * Real.sqrt (π / (z / 3)) / (32 * (z / 3) ^ 4) := by
    have ha : 0 < z / 3 := by positivity
    refine (integral_zero_two_le_Ioi (f := fun x : ℝ => x ^ 8 * Real.exp (-(z / 3) * x ^ 2)) ?_
      (fun x _ => mul_nonneg (by positivity) (Real.exp_pos _).le)).trans ?_
    · have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := z / 3) ha (s := (8 : ℝ)) (by norm_num)
      have h1 : (fun x : ℝ => x ^ (8 : ℝ) * Real.exp (-(z / 3) * x ^ 2)) =
          (fun x : ℝ => x ^ 8 * Real.exp (-(z / 3) * x ^ 2)) := by
        funext x
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
      rw [h1] at h
      exact h
    · exact le_of_eq (gaussian_Ioi_pow8_form ha)
  -- evenness and scaling
  have heven := integral_neg_two_two_eq_two_mul
    (f := fun x : ℝ => Real.exp (-z * (1 - Real.cos x))) (by fun_prop)
    (fun x => by simp [Real.cos_neg])
  rw [heven]
  have h2 := mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 2)
  -- scale
  have hstep : Real.sqrt (z / (2 * π)) * (2 * (∫ x in (0 : ℝ)..2, Real.exp (-z * (1 - Real.cos x)))) ≤
      Real.sqrt (z / (2 * π)) * (2 * ((∫ x in (0 : ℝ)..2, Real.exp (-z * x ^ 2 / 2)) +
        (z / 24) * (∫ x in (0 : ℝ)..2, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
        (1 / 2) * (z / 24) ^ 2 * (∫ x in (0 : ℝ)..2, x ^ 8 * Real.exp (-(z / 3) * x ^ 2)))) := by
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 2))
    positivity
  refine hstep.trans ?_
  -- evaluate the three scaled terms
  have hsq : Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z) = 1 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ z / (2 * π)) (2 * π / z)]
    rw [show (z / (2 * π)) * (2 * π / z) = 1 by field_simp, Real.sqrt_one]
  have h3 := second_order_term_le_three hzpos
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
  have hmid : (∫ x in (0 : ℝ)..2, Real.exp (-z * x ^ 2 / 2)) +
        (z / 24) * (∫ x in (0 : ℝ)..2, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
        (1 / 2) * (z / 24) ^ 2 * (∫ x in (0 : ℝ)..2, x ^ 8 * Real.exp (-(z / 3) * x ^ 2)) ≤
      Real.sqrt (2 * π / z) / 2 + (z / 24) * (3 * Real.sqrt (2 * π / z) / (2 * z ^ 2)) +
        (1 / 2) * (z / 24) ^ 2 * (105 * Real.sqrt (π / (z / 3)) / (32 * (z / 3) ^ 4)) := by
    have hz24 : (0 : ℝ) ≤ z / 24 := by positivity
    nlinarith [hI0, hI4, hI8, sq_nonneg (z / 24), hz24]
  calc Real.sqrt (z / (2 * π)) *
        (2 * ((∫ x in (0 : ℝ)..2, Real.exp (-z * x ^ 2 / 2)) +
          (z / 24) * (∫ x in (0 : ℝ)..2, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) +
          (1 / 2) * (z / 24) ^ 2 * (∫ x in (0 : ℝ)..2, x ^ 8 * Real.exp (-(z / 3) * x ^ 2))))
      ≤ Real.sqrt (z / (2 * π)) * (2 * (Real.sqrt (2 * π / z) / 2 +
          (z / 24) * (3 * Real.sqrt (2 * π / z) / (2 * z ^ 2)) +
          (1 / 2) * (z / 24) ^ 2 * (105 * Real.sqrt (π / (z / 3)) / (32 * (z / 3) ^ 4)))) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by norm_num : (0 : ℝ) ≤ 2))
        positivity
    _ = Real.sqrt (z / (2 * π)) * (2 * (Real.sqrt (2 * π / z) / 2)) +
          Real.sqrt (z / (2 * π)) * (2 * ((z / 24) * (3 * Real.sqrt (2 * π / z) / (2 * z ^ 2)))) +
          Real.sqrt (z / (2 * π)) * ((1 / 2) * (z / 24) ^ 2 * (2 * (105 * Real.sqrt (π / (z / 3)) / (32 * (z / 3) ^ 4)))) := by ring
    _ ≤ 1 + 1 / (8 * z) + 3 / (5 * z ^ 2) := by
        linarith [h1le, h2le, h3]


/-- Upper bound core: any tail estimate `ε` for `[1,π]` gives `J ≤ 1 + 1/(8z) + 1/(5z²) + ε`. -/
theorem hairI0LaplaceJ_upper_core_two {z ε : ℝ} (hzpos : 0 < z)
    (htail2 : 2 * (Real.sqrt (z / (2 * π)) * ((π - 2) * Real.exp (-(7 * z / 5)))) ≤ ε) :
    hairI0LaplaceJ z ≤ 1 + 1 / (8 * z) + 3 / (5 * z ^ 2) + ε := by
  have hJdef : hairI0LaplaceJ z = Real.sqrt (z / (2 * π)) *
      ∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x)) := rfl
  have hcont : Continuous (fun x : ℝ => Real.exp (-z * (1 - Real.cos x))) := by fun_prop
  have hsplit : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) =
      (∫ x in (-π)..(-2), Real.exp (-z * (1 - Real.cos x))) +
      (∫ x in (-2)..2, Real.exp (-z * (1 - Real.cos x))) +
      (∫ x in 2..π, Real.exp (-z * (1 - Real.cos x))) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-π) (-2)) (hcont.intervalIntegrable (-2) 2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-π) 2) (hcont.intervalIntegrable 2 π)
    have H1 : (∫ x in (-π)..2, Real.exp (-z * (1 - Real.cos x))) =
        (∫ x in (-π)..(-2), Real.exp (-z * (1 - Real.cos x))) +
        (∫ x in (-2)..2, Real.exp (-z * (1 - Real.cos x))) := h1.symm
    have H2 : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) =
        (∫ x in (-π)..2, Real.exp (-z * (1 - Real.cos x))) +
        (∫ x in 2..π, Real.exp (-z * (1 - Real.cos x))) := h2.symm
    rw [H2, H1]
  have hleft : (∫ x in (-π)..(-2), Real.exp (-z * (1 - Real.cos x))) =
      (∫ x in 2..π, Real.exp (-z * (1 - Real.cos x))) := by
    have hcomp : (∫ x in 2..π, Real.exp (-z * (1 - Real.cos (-x)))) =
        ∫ x in (-π)..(-2), Real.exp (-z * (1 - Real.cos x)) :=
      intervalIntegral.integral_comp_neg (fun x => Real.exp (-z * (1 - Real.cos x)))
        (a := (2 : ℝ)) (b := π)
    have heven : (∫ x in 2..π, Real.exp (-z * (1 - Real.cos (-x)))) =
        (∫ x in 2..π, Real.exp (-z * (1 - Real.cos x))) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp [Real.cos_neg]
    calc (∫ x in (-π)..(-2), Real.exp (-z * (1 - Real.cos x)))
        = (∫ x in 2..π, Real.exp (-z * (1 - Real.cos (-x)))) := hcomp.symm
      _ = (∫ x in 2..π, Real.exp (-z * (1 - Real.cos x))) := heven
  have htail := exp_neg_two_sub_cos_tail hzpos
  have hmid := hairI0LaplaceJ_middle_upper_two hzpos
  have hint : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) ≤
      (∫ x in (-2)..2, Real.exp (-z * (1 - Real.cos x))) +
        2 * ((π - 2) * Real.exp (-(7 * z / 5))) := by
    rw [hsplit, hleft]
    linarith [htail]
  rw [hJdef]
  have h1 := mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg (z / (2 * π)))
  have h2 : Real.sqrt (z / (2 * π)) *
      ((∫ x in (-2)..2, Real.exp (-z * (1 - Real.cos x))) +
        2 * ((π - 2) * Real.exp (-(7 * z / 5)))) =
      Real.sqrt (z / (2 * π)) * (∫ x in (-2)..2, Real.exp (-z * (1 - Real.cos x))) +
        2 * (Real.sqrt (z / (2 * π)) *
          ((π - 2) * Real.exp (-(7 * z / 5)))) := by
    ring
  linarith [h1, h2, hmid, htail2]


set_option maxHeartbeats 1600000 in
/-- Lower bound core: tail/moment error estimates `e1,e4,a,b` give
`1 + 1/(8z) - (e1+e4+a+b) ≤ J(z)`. -/
theorem hairI0LaplaceJ_lower_core_two {z e1 e4 a b : ℝ} (hzpos : 0 < z)
    (hErr1 : 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x ^ 2 / 2)) ≤ e1)
    (hErr4 : (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
      ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ≤ e4)
    (hsmall1 : 1 / (480 * z) ≤ a) (hsmall2 : 7 / (96 * z ^ 3) ≤ b) :
    1 + 1 / (8 * z) - (e1 + e4 + a + b) ≤ hairI0LaplaceJ z := by
  have hJdef : hairI0LaplaceJ z = Real.sqrt (z / (2 * π)) *
      ∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x)) := rfl
  have hcont : Continuous (fun x : ℝ => Real.exp (-z * (1 - Real.cos x))) := by fun_prop
  have hpoint : ∀ x ∈ Set.Icc (-2 : ℝ) 2,
      Real.exp (-z * x ^ 2 / 2) + (59 * z / 1440) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) -
        (z / 1440) * (x ^ 8 * Real.exp (-z * x ^ 2 / 2)) ≤
        Real.exp (-z * (1 - Real.cos x)) := by
    intro x hx
    have hq := one_sub_cos_le_sextic_two hx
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
  have hmid : (∫ x in (-2 : ℝ)..2,
      (Real.exp (-z * x ^ 2 / 2) + (59 * z / 1440) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) -
        (z / 1440) * (x ^ 8 * Real.exp (-z * x ^ 2 / 2)))) ≤
      (∫ x in (-2 : ℝ)..2, Real.exp (-z * (1 - Real.cos x))) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (-2 : ℝ) ≤ 2)
    · exact ((hg.add (hg4.const_mul (59 * z / 1440))).sub
        (hg8.const_mul (z / 1440))).intervalIntegrable (-2) 2
    · exact hcont.intervalIntegrable (-2) 2
    · intro x hx
      exact hpoint x hx
  have hsplit : (∫ x in (-2 : ℝ)..2,
      (Real.exp (-z * x ^ 2 / 2) + (59 * z / 1440) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)) -
        (z / 1440) * (x ^ 8 * Real.exp (-z * x ^ 2 / 2)))) =
      (∫ x in (-2 : ℝ)..2, Real.exp (-z * x ^ 2 / 2)) +
        (59 * z / 1440) * (∫ x in (-2 : ℝ)..2, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) -
        (z / 1440) * ∫ x in (-2 : ℝ)..2, x ^ 8 * Real.exp (-z * x ^ 2 / 2) := by
    rw [intervalIntegral.integral_sub
      (f := fun x : ℝ => Real.exp (-z * x ^ 2 / 2) +
        (59 * z / 1440) * (x ^ 4 * Real.exp (-z * x ^ 2 / 2)))
      (g := fun x : ℝ => (z / 1440) * (x ^ 8 * Real.exp (-z * x ^ 2 / 2)))
      ((hg.add (hg4.const_mul (59 * z / 1440))).intervalIntegrable _ _)
      ((hg8.const_mul (z / 1440)).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _)
      ((hg4.const_mul (59 * z / 1440)).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have htailpos : (∫ x in (-2 : ℝ)..2, Real.exp (-z * (1 - Real.cos x))) ≤
      ∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x)) := by
    have hpos : ∀ x : ℝ, 0 ≤ Real.exp (-z * (1 - Real.cos x)) := fun x => (Real.exp_pos _).le
    have hsub : (∫ x in (-2 : ℝ)..2, Real.exp (-z * (1 - Real.cos x))) =
        ∫ x in Set.Ioc (-2) 2, Real.exp (-z * (1 - Real.cos x)) :=
      intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)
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
    hf0 (by norm_num : (0 : ℝ) ≤ 2)
  have hioi4 := intervalIntegral.integral_Ioi_sub_Ioi
    (f := fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2)) hf4 (by norm_num : (0 : ℝ) ≤ 2)
  have heven1 : (∫ x in (-2 : ℝ)..2, Real.exp (-z * x ^ 2 / 2)) =
      2 * ∫ x in (0 : ℝ)..2, Real.exp (-z * x ^ 2 / 2) :=
    integral_neg_two_two_eq_two_mul (f := fun x : ℝ => Real.exp (-z * x ^ 2 / 2))
      hg (fun x => by simp [sq])
  have heven4 : (∫ x in (-2 : ℝ)..2, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) =
      2 * ∫ x in (0 : ℝ)..2, x ^ 4 * Real.exp (-z * x ^ 2 / 2) :=
    integral_neg_two_two_eq_two_mul (f := fun x : ℝ => x ^ 4 * Real.exp (-z * x ^ 2 / 2))
      hg4 (fun x => by
        have : (-x) ^ 4 = x ^ 4 := by ring
        simp [sq, this])
  have heven8 : (∫ x in (-2 : ℝ)..2, x ^ 8 * Real.exp (-z * x ^ 2 / 2)) =
      2 * ∫ x in (0 : ℝ)..2, x ^ 8 * Real.exp (-z * x ^ 2 / 2) :=
    integral_neg_two_two_eq_two_mul (f := fun x : ℝ => x ^ 8 * Real.exp (-z * x ^ 2 / 2))
      hg8 (fun x => by
        have : (-x) ^ 8 = x ^ 8 := by ring
        simp [sq, this])
  have hle8 : (∫ x in (-2 : ℝ)..2, x ^ 8 * Real.exp (-z * x ^ 2 / 2)) ≤
      2 * (105 * Real.sqrt (2 * π / z) / (2 * z ^ 4)) := by
    rw [heven8, ← gaussian_Ioi_pow8_form' hzpos]
    have := integral_zero_two_le_Ioi hf8 (fun x _ => by positivity)
    linarith
  have hval0 := gaussian_Ioi_form hzpos
  have hval4 := gaussian_Ioi_pow4_form hzpos
  have hmidval1 : (∫ x in (-2 : ℝ)..2, Real.exp (-z * x ^ 2 / 2)) =
      Real.sqrt (2 * π / z) - 2 * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x ^ 2 / 2) := by
    rw [heven1, ← hioi1, hval0]
    ring
  have hmidval4 : (∫ x in (-2 : ℝ)..2, x ^ 4 * Real.exp (-z * x ^ 2 / 2)) =
      3 * Real.sqrt (2 * π / z) / z ^ 2 -
        2 * ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) := by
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
      Real.sqrt (z / (2 * π)) * (∫ x in (-2 : ℝ)..2, Real.exp (-z * (1 - Real.cos x))) := by
    have h2 := mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg (z / (2 * π)))
    rw [hsplit, hmidval1, hmidval4] at h2
    have hS0 := Real.sqrt_nonneg (z / (2 * π))
    have hz1440 : (0 : ℝ) ≤ z / 1440 := by positivity
    have h8' := mul_le_mul_of_nonneg_left hle8 (mul_nonneg hS0 hz1440)
    have h3 : Real.sqrt (z / (2 * π)) *
        ((Real.sqrt (2 * π / z) - 2 * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x ^ 2 / 2)) +
          (59 * z / 1440) * (3 * Real.sqrt (2 * π / z) / z ^ 2 -
            2 * ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) -
          (z / 1440) * ∫ x in (-2 : ℝ)..2, x ^ 8 * Real.exp (-z * x ^ 2 / 2)) =
        (Real.sqrt (z / (2 * π)) * Real.sqrt (2 * π / z)) -
          2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x ^ 2 / 2)) +
          Real.sqrt (z / (2 * π)) * ((59 * z / 1440) * (3 * Real.sqrt (2 * π / z) / z ^ 2)) -
          2 * ((59 * z / 1440) * (Real.sqrt (z / (2 * π)) *
            ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2))) -
          (Real.sqrt (z / (2 * π)) * (z / 1440)) *
            ∫ x in (-2 : ℝ)..2, x ^ 8 * Real.exp (-z * x ^ 2 / 2) := by
      ring
    have h4 : 2 * ((59 * z / 1440) * (Real.sqrt (z / (2 * π)) *
        ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2))) =
        (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
          ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) := by ring
    have h5 : (Real.sqrt (z / (2 * π)) * (z / 1440)) *
        (2 * (105 * Real.sqrt (2 * π / z) / (2 * z ^ 4))) =
        Real.sqrt (z / (2 * π)) * ((z / 1440) *
          (2 * (105 * Real.sqrt (2 * π / z) / (2 * z ^ 4)))) := by ring
    linarith [h2, h3, h4, h5, hsq, hA, hB, hErr1, hErr4, hsmall1, hsmall2, h8']
  have hS : (0 : ℝ) ≤ Real.sqrt (z / (2 * π)) := Real.sqrt_nonneg _
  rw [hJdef]
  have := mul_le_mul_of_nonneg_left htailpos hS
  linarith [hmain, this]

/-- Lower bound for `z ≥ 4`: `1 + 1/(8z) - 1/300 ≤ J(z)`. -/
theorem hairI0LaplaceJ_lower_sharp_four {z : ℝ} (hz : 4 ≤ z) :
    1 + 1 / (8 * z) - 1 / 300 ≤ hairI0LaplaceJ z := by
  have hzpos : 0 < z := by linarith
  have hT1 := integral_Ioi_two_exp_le hzpos
  have hT4 := integral_Ioi_two_pow4_le hz
  have hsq5 : Real.sqrt (z / (2 * π)) / z ≤ 1 / 5 := by
    have hsz : Real.sqrt (2 * π * z) ≥ 5 := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [hz, Real.pi_gt_d2]
    have hid : Real.sqrt (z / (2 * π)) / z = 1 / Real.sqrt (2 * π * z) := by
      have h := sqrt_div_two_pi_div (z := z) (s := (1 : ℝ)) hzpos (by norm_num)
      simpa using h
    rw [hid]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hsz
  have hSle : Real.sqrt (z / (2 * π)) ≤ z / 5 := by
    have := (div_le_iff₀ hzpos).1 hsq5
    linarith
  have he8 := exp_neg_eight_le
  have he6 := exp_neg_six_le
  have hErr1 : 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x ^ 2 / 2)) ≤
      1 / 7000 := by
    have hexp8 : Real.exp (-2 * z) ≤ Real.exp (-8) := by
      apply Real.exp_le_exp.2
      linarith
    calc 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x ^ 2 / 2))
        ≤ 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-2 * z) / z)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hT1 (Real.sqrt_nonneg _)
      _ = 2 * ((Real.sqrt (z / (2 * π)) / z) * Real.exp (-2 * z)) := by ring
      _ ≤ 2 * ((1 / 5) * Real.exp (-8)) := by
          have hnn : (0 : ℝ) ≤ Real.exp (-2 * z) := (Real.exp_pos _).le
          have h1 : Real.sqrt (z / (2 * π)) / z * Real.exp (-2 * z) ≤
              (1 / 5) * Real.exp (-2 * z) :=
            mul_le_mul_of_nonneg_right hsq5 hnn
          have h2 : (1 / 5) * Real.exp (-2 * z) ≤ (1 / 5) * Real.exp (-8) := by
            apply mul_le_mul_of_nonneg_left hexp8 (by norm_num)
          nlinarith [h1, h2]
      _ ≤ 1 / 7000 := by nlinarith [he8]
  have hErr4 : (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
      ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ≤ 1 / 700 := by
    have hS0 := Real.sqrt_nonneg (z / (2 * π))
    have hze := mul_exp_neg_le_four hz
    have hc : Real.exp (-2) * Real.exp (-4) = Real.exp (-6) := by
      rw [← Real.exp_add]
      norm_num
    have hc0 : 0 < Real.exp (-2) := Real.exp_pos _
    have hE0 : 0 < Real.exp (-z) := Real.exp_pos _
    calc (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
          ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2))
        ≤ (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
            (4 * Real.exp (-2) * ((2 / z) * Real.exp (-z)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hT4 hS0
      _ = (59 / 90) * (Real.sqrt (z / (2 * π)) * (Real.exp (-2) * Real.exp (-z))) := by
          field_simp
          norm_num
      _ ≤ (59 / 90) * ((z / 5) * (Real.exp (-2) * Real.exp (-z))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hSle (by positivity)
      _ = (59 / 450) * Real.exp (-2) * (z * Real.exp (-z)) := by ring
      _ ≤ (59 / 450) * Real.exp (-2) * (4 * Real.exp (-4)) := by
          apply mul_le_mul_of_nonneg_left hze (by positivity)
      _ = (236 / 450) * Real.exp (-6) := by rw [← hc]; ring
      _ ≤ 1 / 700 := by nlinarith [he6]
  have hsmall1 : 1 / (480 * z) ≤ 1 / 1920 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsmall2 : 7 / (96 * z ^ 3) ≤ 1 / 870 := by
    have h3 : (4 : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hz 3
    have h4 : (4 : ℝ) ^ 3 = 64 := by norm_num
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [h3, h4]
  have hc := hairI0LaplaceJ_lower_core_two hzpos hErr1 hErr4 hsmall1 hsmall2
  have hnum : (1 / 7000 + 1 / 700 + 1 / 1920 + 1 / 870 : ℝ) ≤ 1 / 300 := by norm_num
  linarith

/-- Tail estimate for `z ≥ 4` on `[2,π]` (scaled). -/
theorem hairI0LaplaceJ_tail_le_four {z : ℝ} (hz : 4 ≤ z) :
    2 * (Real.sqrt (z / (2 * π)) * ((π - 2) * Real.exp (-(7 * z / 5)))) ≤ 1 / 90 := by
  have hzpos : 0 < z := by linarith
  have hsq4 : Real.sqrt (z / (2 * π)) ≤ z / 4 := by
    apply Real.sqrt_le_iff.2
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
      nlinarith [hz, Real.pi_gt_three, sq_nonneg z]
  have hpi : π - 2 ≤ (23 : ℝ) / 20 := by
    have h := Real.pi_lt_d2
    linarith
  have hpi0 : 0 ≤ π - 2 := by linarith [Real.pi_gt_three]
  have hze := mul_exp_neg_seven_fifths_le hz
  have he := exp_neg_28_5_le
  have hE0 := Real.exp_pos (-(7 * z / 5))
  calc 2 * (Real.sqrt (z / (2 * π)) * ((π - 2) * Real.exp (-(7 * z / 5))))
      ≤ 2 * ((z / 4) * ((23 / 20) * Real.exp (-(7 * z / 5)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul hsq4 _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hpi hE0.le
    _ = (23 / 40) * (z * Real.exp (-(7 * z / 5))) := by ring
    _ ≤ (23 / 40) * (4 * Real.exp (-(28 / 5))) := by
        apply mul_le_mul_of_nonneg_left hze (by norm_num)
    _ ≤ (23 / 40) * (4 * (1 / 230)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [he]
    _ ≤ 1 / 90 := by norm_num

/-- Upper bound for `z ≥ 4`: `J(z) ≤ 1 + 1/(8z) + 3/(5z²) + 1/90`. -/
theorem hairI0LaplaceJ_upper_sharp_four {z : ℝ} (hz : 4 ≤ z) :
    hairI0LaplaceJ z ≤ 1 + 1 / (8 * z) + 3 / (5 * z ^ 2) + 1 / 90 :=
  hairI0LaplaceJ_upper_core_two (by linarith) (hairI0LaplaceJ_tail_le_four hz)

/-- Corrected two-sided `log I₀` residual `≤ 1/20` for `z ≥ 4`. -/
theorem log_hairBesselI0_residual_gaussian_corrected_four {z : ℝ} (hz : 4 ≤ z) :
    |Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤ 1 / 20 := by
  have hzpos : 0 < z := by linarith
  have hlogJ := log_hairBesselI0_eq_logJ hzpos
  have hlow := hairI0LaplaceJ_lower_sharp_four hz
  have hupp := hairI0LaplaceJ_upper_sharp_four hz
  have hJpos := hairI0LaplaceJ_pos hzpos
  have hu0 : 0 < 1 / (8 * z) := by positivity
  have hu32 : 1 / (8 * z) ≤ (1 : ℝ) / 32 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * z)]
    nlinarith
  have hw0 : (0 : ℝ) ≤ 1 / (16 * z ^ 2) := by positivity
  have hq : 1 / (16 * z ^ 2) ≤ (1 : ℝ) / 256 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * z ^ 2)]
    nlinarith [hz, sq_nonneg z]
  have hq3 : 3 / (5 * z ^ 2) ≤ (3 : ℝ) / 80 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * z ^ 2)]
    nlinarith [hz, sq_nonneg z]
  set t : ℝ := 1 / (8 * z) - 1 / 300 with htdef
  have h0 : -(1 / 300 : ℝ) ≤ t := by rw [htdef]; linarith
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
  have hlogJupp : Real.log (hairI0LaplaceJ z) ≤ 1 / (8 * z) + 3 / (5 * z ^ 2) + 1 / 90 := by
    have h1 : Real.log (hairI0LaplaceJ z) ≤ hairI0LaplaceJ z - 1 :=
      Real.log_le_sub_one_of_pos hJpos
    linarith [h1, hupp]
  have hfinal : Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) =
      Real.log (hairI0LaplaceJ z) - (1 / (8 * z) + 1 / (16 * z ^ 2)) := by
    rw [hlogJ]
    ring
  have ht2 : t ^ 2 ≤ 1 / 1024 := by
    have h1 : t ≤ 1 / 32 := by rw [htdef]; linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t + 1 / 32)
      (by linarith : (0 : ℝ) ≤ 1 / 32 - t)]
  rw [hfinal, abs_le]
  constructor
  · rw [htdef] at hlogJlow ht2
    linarith
  · linarith

/-- Plain `log I₀` residual `≤ 1/11` for `z ≥ 4` (previously `1/5`). -/
theorem log_hairBesselI0_residual_gaussian_four_tight {z : ℝ} (hz : 4 ≤ z) :
    |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| ≤ (1 : ℝ) / 11 := by
  have hzpos : 0 < z := by linarith
  have hc := log_hairBesselI0_residual_gaussian_corrected_four hz
  have hu32 : 1 / (8 * z) ≤ (1 : ℝ) / 32 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * z)]
    nlinarith
  have hq : 1 / (16 * z ^ 2) ≤ (1 : ℝ) / 256 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * z ^ 2)]
    nlinarith [hz, sq_nonneg z]
  have hu0 : 0 < 1 / (8 * z) := by positivity
  have hw0 : (0 : ℝ) ≤ 1 / (16 * z ^ 2) := by positivity
  rw [abs_le] at hc ⊢
  constructor <;> linarith [hc.1, hc.2]

end HairSpec
