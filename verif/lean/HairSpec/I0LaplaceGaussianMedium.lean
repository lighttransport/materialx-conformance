import HairSpec.I0LaplaceGaussian

/-!
# Extending the Gaussian `log I₀` residual down to `z ≥ 4`

`HairSpec/I0LaplaceGaussian.lean` proves `|log I₀(z) - (z - log(2πz)/2)| ≤ 1/20`
for `z ≥ 16`, using the constant bound `1 - cos x ≥ 11/24` on `[1, π]`. That
constant bound is too lossy for smaller `z`. Here the tail is bounded with the
tangent line at `x = 1`,

`1 - cos x ≥ (1 - cos 1) + sin 1 · (x - 1)`  on `[1, π/2]`,

and `1 - cos x ≥ 1` on `[π/2, π]`, which gives

`∫₁^π exp(-z(1-cos x)) dx ≤ exp(-z(1-cos 1))/(z sin 1) + (π/2) exp(-z)`.

Consequently `J(z) ≤ 21/20` for `z ≥ 9` and `J(z) ≤ 6/5` for `z ≥ 4`, so the
two-sided residual is `≤ 1/20` for `z ≥ 9` and `≤ 1/5` for `z ≥ 4`. No axioms,
no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory Filter

/-! ## Affine lower bounds for `1 - cos` -/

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

theorem exp_neg_eleven_sixths_le : Real.exp (-(11 / 6 : ℝ)) ≤ 5 / 31 := by
  have h56 : (2.29 : ℝ) ≤ Real.exp (5 / 6) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) 5
    have h3 : (2.29 : ℝ) ≤ ∑ i ∈ Finset.range 5, (5 / 6 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have hprod : Real.exp (11 / 6 : ℝ) = Real.exp 1 * Real.exp (5 / 6) := by
    rw [← Real.exp_add]
    norm_num
  have hge : (31 / 5 : ℝ) ≤ Real.exp (11 / 6 : ℝ) := by
    rw [hprod]
    have hnum : (31 / 5 : ℝ) ≤ 2.7182818283 * 2.29 := by norm_num
    exact hnum.trans (mul_le_mul he1 h56 (by norm_num) (by positivity))
  rw [show -(11 / 6 : ℝ) = -(11 / 6) by rfl, Real.exp_neg]
  have hle : (Real.exp (11 / 6 : ℝ))⁻¹ ≤ ((31 / 5 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hge
  simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hle

theorem exp_neg_thirtythree_eighths_le : Real.exp (-(33 / 8 : ℝ)) ≤ 1 / 61 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h4 : (54.5 : ℝ) ≤ Real.exp 4 := by
    have h : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul 1 4]
      norm_num
    rw [h]
    have : (54.5 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 4)
  have h18 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by
    have h := Real.add_one_le_exp (1 / 8 : ℝ)
    linarith
  have hprod : Real.exp (33 / 8 : ℝ) = Real.exp 4 * Real.exp (1 / 8) := by
    rw [← Real.exp_add]
    norm_num
  have hge : (61 : ℝ) ≤ Real.exp (33 / 8 : ℝ) := by
    rw [hprod]
    have hnum : (61 : ℝ) ≤ 54.5 * (9 / 8) := by norm_num
    exact hnum.trans (mul_le_mul h4 h18 (by norm_num) (by positivity))
  rw [show -(33 / 8 : ℝ) = -(33 / 8) by rfl, Real.exp_neg]
  have hle : (Real.exp (33 / 8 : ℝ))⁻¹ ≤ ((61 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hge
  simpa [one_div] using hle

theorem exp_neg_four_le : Real.exp (-4 : ℝ) ≤ 1 / 54 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h4 : (54 : ℝ) ≤ Real.exp 4 := by
    have h : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul 1 4]
      norm_num
    rw [h]
    have : (54 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 4)
  rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.exp_neg]
  have hle : (Real.exp 4)⁻¹ ≤ ((54 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h4
  simpa [one_div] using hle

theorem exp_neg_nine_le : Real.exp (-9 : ℝ) ≤ 1 / 8103 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h9 : (8103 : ℝ) ≤ Real.exp 9 := by
    have h : Real.exp 9 = Real.exp 1 ^ 9 := by
      rw [← Real.exp_nat_mul 1 9]
      norm_num
    rw [h]
    have : (8103 : ℝ) ≤ (2.7182818283 : ℝ) ^ 9 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 9)
  rw [show (-9 : ℝ) = -(9 : ℝ) by norm_num, Real.exp_neg]
  have hle : (Real.exp 9)⁻¹ ≤ ((8103 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h9
  simpa [one_div] using hle

/-- `sqrt(z/(2π)) / (z s) = 1 / (sqrt(2π z) s)`. -/
theorem sqrt_div_two_pi_div {z s : ℝ} (hz : 0 < z) (hs : 0 < s) :
    Real.sqrt (z / (2 * π)) / (z * s) = 1 / (Real.sqrt (2 * π * z) * s) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hz1 : Real.sqrt (z / (2 * π)) = Real.sqrt z / Real.sqrt (2 * π) :=
    Real.sqrt_div hz.le (2 * π)
  have hsq : Real.sqrt (2 * π * z) = Real.sqrt (2 * π) * Real.sqrt z := Real.sqrt_mul h2π.le z
  have hsz : Real.sqrt z * Real.sqrt z = z := by simpa [pow_two] using Real.sq_sqrt hz.le
  have h2πne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.2 h2π).ne'
  have hzne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  rw [hz1, hsq]
  field_simp
  nlinarith [hsz]

/-- `sin 1 ≥ 5/6`. -/
theorem sin_one_ge : (5 / 6 : ℝ) ≤ Real.sin 1 := by
  have h := Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1)
  norm_num at h ⊢
  exact h

/-- `sin 1 > 0`. -/
theorem sin_one_pos : (0 : ℝ) < Real.sin 1 := by linarith [sin_one_ge]

/-- `z e^{-z} ≤ 4 e^{-4}` for `z ≥ 4`. -/
theorem exp_neg_mul_of_four {z : ℝ} (hz : 4 ≤ z) :
    z * Real.exp (-z) ≤ 4 * Real.exp (-4) := by
  have h1 : z - 3 ≤ Real.exp (z - 4) := by
    have := Real.add_one_le_exp (z - 4)
    linarith
  have h2 : z ≤ 4 * Real.exp (z - 4) := by linarith
  have h3 : z * Real.exp (-(z - 4)) ≤ 4 := by
    calc z * Real.exp (-(z - 4)) ≤ (4 * Real.exp (z - 4)) * Real.exp (-(z - 4)) := by
          apply mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 4 * (Real.exp (z - 4) * Real.exp (-(z - 4))) := by ring
      _ = 4 * Real.exp ((z - 4) + -(z - 4)) := by rw [Real.exp_add]
      _ = 4 := by simp
  calc z * Real.exp (-z) = Real.exp (-4) * (z * Real.exp (-(z - 4))) := by
        rw [show -z = -4 + -(z - 4) by ring, Real.exp_add]
        ring
    _ ≤ Real.exp (-4) * 4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 4 * Real.exp (-4) := by ring

/-- `z e^{-z} ≤ 11 e^{-11}` for `z ≥ 11`. -/
theorem exp_neg_mul_of_eleven {z : ℝ} (hz : 11 ≤ z) :
    z * Real.exp (-z) ≤ 11 * Real.exp (-11) := by
  have h1 : z - 10 ≤ Real.exp (z - 11) := by
    have := Real.add_one_le_exp (z - 11)
    linarith
  have h2 : z ≤ 11 * Real.exp (z - 11) := by linarith
  have h3 : z * Real.exp (-(z - 11)) ≤ 11 := by
    calc z * Real.exp (-(z - 11)) ≤ (11 * Real.exp (z - 11)) * Real.exp (-(z - 11)) := by
          apply mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 11 * (Real.exp (z - 11) * Real.exp (-(z - 11))) := by ring
      _ = 11 * Real.exp ((z - 11) + -(z - 11)) := by rw [Real.exp_add]
      _ = 11 := by simp
  calc z * Real.exp (-z) = Real.exp (-11) * (z * Real.exp (-(z - 11))) := by
        rw [show -z = -11 + -(z - 11) by ring, Real.exp_add]
        ring
    _ ≤ Real.exp (-11) * 11 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 11 * Real.exp (-11) := by ring

/-- Upper bound with the two tail pieces separated, valid for all `z > 0`. -/
theorem hairI0LaplaceJ_upper_tail_form {z : ℝ} (hz : 0 < z) :
    hairI0LaplaceJ z ≤ Real.sqrt (12 / 11) +
      2 * (Real.sqrt (z / (2 * π)) * Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1)) +
      2 * (Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z))) := by
  set c := (11 : ℝ) / 24 with hc
  have hcpos : 0 < c := by rw [hc]; norm_num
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
  have hmid : (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) ≤
      Real.sqrt (π / (c * z)) := by
    have hpoint : ∀ x ∈ Set.Icc (-1) 1,
        Real.exp (-z * (1 - Real.cos x)) ≤ Real.exp (-(c * z) * x ^ 2) := by
      intro x hx
      have hqc : c * x ^ 2 ≤ 1 - Real.cos x := by
        have h := one_sub_cos_ge_mul_sq (x := x) (abs_le.2 hx)
        simpa [hc] using h
      have hle : -z * (1 - Real.cos x) ≤ -(c * z) * x ^ 2 := by nlinarith [hz, hqc]
      exact Real.exp_le_exp.2 hle
    have hmono : (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) ≤
        (∫ x in (-1)..1, Real.exp (-(c * z) * x ^ 2)) := by
      apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      · exact hcont.intervalIntegrable (-1) 1
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(c * z) * x ^ 2))).intervalIntegrable (-1) 1
      · intro x hx
        exact hpoint x hx
    have hgauss : (∫ x in (-1)..1, Real.exp (-(c * z) * x ^ 2)) ≤ Real.sqrt (π / (c * z)) := by
      calc (∫ x in (-1)..1, Real.exp (-(c * z) * x ^ 2))
          = ∫ x in Set.Ioc (-1) 1, Real.exp (-(c * z) * x ^ 2) :=
            intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
        _ ≤ ∫ x, Real.exp (-(c * z) * x ^ 2) := by
            apply setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity : 0 < c * z))
            filter_upwards with x
            exact (Real.exp_pos _).le
        _ = Real.sqrt (π / (c * z)) := integral_gaussian (c * z)
    exact hmono.trans hgauss
  have htail := exp_neg_one_sub_cos_tail hz
  have hintbound : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) ≤
      Real.sqrt (π / (c * z)) +
        2 * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) + (π / 2) * Real.exp (-z)) := by
    rw [hsplit, hleft]
    calc (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) +
          (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) +
          (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x)))
        ≤ (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) + (π / 2) * Real.exp (-z)) +
          Real.sqrt (π / (c * z)) +
          (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) + (π / 2) * Real.exp (-z)) := by
          linarith [hmid, htail]
      _ = Real.sqrt (π / (c * z)) +
        2 * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) + (π / 2) * Real.exp (-z)) := by ring
  have hJbound : hairI0LaplaceJ z ≤ Real.sqrt (z / (2 * π)) *
      (Real.sqrt (π / (c * z)) +
        2 * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) + (π / 2) * Real.exp (-z))) := by
    rw [hJdef]
    exact mul_le_mul_of_nonneg_left hintbound (Real.sqrt_nonneg _)
  have hterm1 : Real.sqrt (z / (2 * π)) * Real.sqrt (π / (c * z)) = Real.sqrt (12 / 11) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ z / (2 * π)) (π / (c * z))]
    have hprod : (z / (2 * π)) * (π / (c * z)) = 12 / 11 := by
      rw [hc]
      field_simp
      ring
    rw [hprod]
  calc hairI0LaplaceJ z
      ≤ Real.sqrt (z / (2 * π)) * (Real.sqrt (π / (c * z)) +
          2 * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) + (π / 2) * Real.exp (-z))) := hJbound
    _ = Real.sqrt (12 / 11) +
        2 * (Real.sqrt (z / (2 * π)) * Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1)) +
        2 * (Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z))) := by
        rw [mul_add, hterm1]
        ring

theorem exp_neg_121_24_le : Real.exp (-(121 / 24 : ℝ)) ≤ 1 / 111 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h4 : (54.5 : ℝ) ≤ Real.exp 4 := by
    have h : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul 1 4]
      norm_num
    rw [h]
    have : (54.5 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 4)
  have h25 : (49 / 24 : ℝ) ≤ Real.exp (25 / 24) := by
    have h := Real.add_one_le_exp (25 / 24 : ℝ)
    linarith
  have hprod : Real.exp (121 / 24 : ℝ) = Real.exp 4 * Real.exp (25 / 24) := by
    rw [← Real.exp_add]
    norm_num
  have hge : (111 : ℝ) ≤ Real.exp (121 / 24 : ℝ) := by
    rw [hprod]
    have hnum : (111 : ℝ) ≤ 54.5 * (49 / 24) := by norm_num
    exact hnum.trans (mul_le_mul h4 h25 (by norm_num) (by positivity))
  rw [show -(121 / 24 : ℝ) = -(121 / 24) by rfl, Real.exp_neg]
  have hle : (Real.exp (121 / 24 : ℝ))⁻¹ ≤ ((111 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hge
  simpa [one_div] using hle

theorem exp_neg_eleven_le : Real.exp (-11 : ℝ) ≤ 1 / 59874 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h11 : (59874 : ℝ) ≤ Real.exp 11 := by
    have h : Real.exp 11 = Real.exp 1 ^ 11 := by
      rw [← Real.exp_nat_mul 1 11]
      norm_num
    rw [h]
    have : (59874 : ℝ) ≤ (2.7182818283 : ℝ) ^ 11 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 11)
  rw [show (-11 : ℝ) = -(11 : ℝ) by norm_num, Real.exp_neg]
  have hle : (Real.exp 11)⁻¹ ≤ ((59874 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h11
  simpa [one_div] using hle

theorem hairI0LaplaceJ_upper_of_four {z : ℝ} (hz : 4 ≤ z) : hairI0LaplaceJ z ≤ 6 / 5 := by
  have hzpos : 0 < z := by linarith
  have hmain := hairI0LaplaceJ_upper_tail_form hzpos
  have hsin := sin_one_ge
  have hsinpos := sin_one_pos
  have hmiddle : Real.sqrt (12 / 11) ≤ (209 : ℝ) / 200 := by
    apply Real.sqrt_le_iff.2
    constructor <;> norm_num
  have hA : Real.sqrt (z / (2 * π)) * Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) ≤
      5 / 124 := by
    have heq : Real.sqrt (z / (2 * π)) * Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) =
        (Real.sqrt (z / (2 * π)) / (z * Real.sin 1)) * Real.exp (-z * (1 - Real.cos 1)) := by ring
    rw [heq]
    have h1 : Real.sqrt (z / (2 * π)) / (z * Real.sin 1) ≤ 1 / 4 := by
      rw [sqrt_div_two_pi_div hzpos hsinpos]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt (2 * π * z) * Real.sin 1)]
      have hsqrt : (5 : ℝ) ≤ Real.sqrt (2 * π * z) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [hz, Real.pi_gt_d2]
      nlinarith [hsqrt, hsin]
    have h2 : Real.exp (-z * (1 - Real.cos 1)) ≤ 5 / 31 := by
      have ha : (11 / 24 : ℝ) ≤ 1 - Real.cos 1 := one_sub_cos_one_ge
      have h1' : (11 / 6 : ℝ) ≤ z * (1 - Real.cos 1) := by
        have h := mul_le_mul hz ha (by norm_num) (by linarith : (0 : ℝ) ≤ z)
        linarith
      rw [show -z * (1 - Real.cos 1) = -(z * (1 - Real.cos 1)) by ring]
      exact (Real.exp_le_exp.2 (by linarith : -(z * (1 - Real.cos 1)) ≤ -(11 / 6 : ℝ))).trans
        exp_neg_eleven_sixths_le
    calc (Real.sqrt (z / (2 * π)) / (z * Real.sin 1)) * Real.exp (-z * (1 - Real.cos 1))
        ≤ (1 / 4) * Real.exp (-z * (1 - Real.cos 1)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ (1 / 4) * (5 / 31) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 5 / 124 := by norm_num
  have hB : Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z)) ≤ 7 / 240 := by
    have hsqrtle : Real.sqrt (z / (2 * π)) ≤ z / 4 := by
      apply Real.sqrt_le_iff.2
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
        nlinarith [hz, Real.pi_gt_three, sq_nonneg z]
    have hpi : (π / 2) ≤ (63 : ℝ) / 40 := by
      have h := Real.pi_lt_d2
      linarith
    have he : Real.exp (-z) ≤ 4 * Real.exp (-4) / z := by
      rw [le_div_iff₀ hzpos]
      linarith [exp_neg_mul_of_four hz]
    have hstep : Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z)) ≤
        (z / 4) * ((63 / 40) * (4 * Real.exp (-4) / z)) := by
      apply mul_le_mul hsqrtle _ (by positivity) (by positivity)
      exact mul_le_mul hpi he (Real.exp_pos _).le (by norm_num)
    refine hstep.trans ?_
    have heq : (z / 4) * ((63 / 40) * (4 * Real.exp (-4) / z)) = (63 / 40) * Real.exp (-4) := by
      field_simp [hzpos.ne']
    rw [heq]
    have h4 := exp_neg_four_le
    nlinarith [h4]
  calc hairI0LaplaceJ z
      ≤ Real.sqrt (12 / 11) +
          2 * (Real.sqrt (z / (2 * π)) * Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1)) +
          2 * (Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z))) := hmain
    _ ≤ 209 / 200 + 2 * (5 / 124) + 2 * (7 / 240) := by linarith [hmiddle, hA, hB]
    _ ≤ 6 / 5 := by norm_num

theorem hairI0LaplaceJ_upper_of_eleven {z : ℝ} (hz : 11 ≤ z) : hairI0LaplaceJ z ≤ 21 / 20 := by
  have hzpos : 0 < z := by linarith
  have hmain := hairI0LaplaceJ_upper_tail_form hzpos
  have hsin := sin_one_ge
  have hsinpos := sin_one_pos
  have hmiddle : Real.sqrt (12 / 11) ≤ (209 : ℝ) / 200 := by
    apply Real.sqrt_le_iff.2
    constructor <;> norm_num
  have hA : Real.sqrt (z / (2 * π)) * Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) ≤
      1 / 666 := by
    have heq : Real.sqrt (z / (2 * π)) * Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) =
        (Real.sqrt (z / (2 * π)) / (z * Real.sin 1)) * Real.exp (-z * (1 - Real.cos 1)) := by ring
    rw [heq]
    have h1 : Real.sqrt (z / (2 * π)) / (z * Real.sin 1) ≤ 1 / 6 := by
      rw [sqrt_div_two_pi_div hzpos hsinpos]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt (2 * π * z) * Real.sin 1)]
      have hsqrt : (8.3 : ℝ) ≤ Real.sqrt (2 * π * z) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [hz, Real.pi_gt_d2]
      nlinarith [hsqrt, hsin]
    have h2 : Real.exp (-z * (1 - Real.cos 1)) ≤ 1 / 111 := by
      have ha : (11 / 24 : ℝ) ≤ 1 - Real.cos 1 := one_sub_cos_one_ge
      have h1' : (121 / 24 : ℝ) ≤ z * (1 - Real.cos 1) := by
        have h := mul_le_mul hz ha (by norm_num) (by linarith : (0 : ℝ) ≤ z)
        linarith
      rw [show -z * (1 - Real.cos 1) = -(z * (1 - Real.cos 1)) by ring]
      exact (Real.exp_le_exp.2 (by linarith : -(z * (1 - Real.cos 1)) ≤ -(121 / 24 : ℝ))).trans
        exp_neg_121_24_le
    calc (Real.sqrt (z / (2 * π)) / (z * Real.sin 1)) * Real.exp (-z * (1 - Real.cos 1))
        ≤ (1 / 6) * Real.exp (-z * (1 - Real.cos 1)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ (1 / 6) * (1 / 111) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 1 / 666 := by norm_num
  have hB : Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z)) ≤ 693 / 9579840 := by
    have hsqrtle : Real.sqrt (z / (2 * π)) ≤ z / 4 := by
      apply Real.sqrt_le_iff.2
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
        nlinarith [hz, Real.pi_gt_three, sq_nonneg z]
    have hpi : (π / 2) ≤ (63 : ℝ) / 40 := by
      have h := Real.pi_lt_d2
      linarith
    have he : Real.exp (-z) ≤ 11 * Real.exp (-11) / z := by
      rw [le_div_iff₀ hzpos]
      linarith [exp_neg_mul_of_eleven hz]
    have hstep : Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z)) ≤
        (z / 4) * ((63 / 40) * (11 * Real.exp (-11) / z)) := by
      apply mul_le_mul hsqrtle _ (by positivity) (by positivity)
      exact mul_le_mul hpi he (Real.exp_pos _).le (by norm_num)
    refine hstep.trans ?_
    have heq : (z / 4) * ((63 / 40) * (11 * Real.exp (-11) / z)) =
        (63 / 40) * (11 * Real.exp (-11)) / 4 := by
      field_simp [hzpos.ne']
    rw [heq]
    have h11 := exp_neg_eleven_le
    have hnn : (0 : ℝ) ≤ Real.exp (-11) := (Real.exp_pos _).le
    calc (63 / 40) * (11 * Real.exp (-11)) / 4 ≤ (63 / 40) * (11 * (1 / 59874)) / 4 := by
          have h := mul_le_mul_of_nonneg_left h11 (by norm_num : (0 : ℝ) ≤ 11)
          nlinarith [h]
      _ = 693 / 9579840 := by norm_num
  calc hairI0LaplaceJ z
      ≤ Real.sqrt (12 / 11) +
          2 * (Real.sqrt (z / (2 * π)) * Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1)) +
          2 * (Real.sqrt (z / (2 * π)) * ((π / 2) * Real.exp (-z))) := hmain
    _ ≤ 209 / 200 + 2 * (1 / 666) + 2 * (693 / 9579840) := by linarith [hmiddle, hA, hB]
    _ ≤ 21 / 20 := by norm_num

/-- Two-sided `log I₀` residual `≤ 1/5` for `z ≥ 4`. -/
theorem log_hairBesselI0_residual_gaussian_four {z : ℝ} (hz : 4 ≤ z) :
    |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| ≤ (1 : ℝ) / 5 := by
  have hzpos : 0 < z := by linarith
  have hlogJ := log_hairBesselI0_eq_logJ hzpos
  have hlow := hairI0LaplaceJ_lower hz
  have hupp := hairI0LaplaceJ_upper_of_four hz
  have hJpos := hairI0LaplaceJ_pos hzpos
  have hloglow : -(1 : ℝ) / 5 ≤ Real.log (hairI0LaplaceJ z) := by
    have hlog : Real.log (99 / 100) ≤ Real.log (hairI0LaplaceJ z) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 99 / 100) hlow
    have hbound : -(1 / 5 : ℝ) ≤ Real.log (99 / 100) := by
      have he : Real.exp (-(1 / 5 : ℝ)) ≤ 99 / 100 := by
        have he1 : Real.exp (1 / 5 : ℝ) ≥ 100 / 99 := by
          have hadd := Real.add_one_le_exp (1 / 5 : ℝ)
          linarith
        have hpos : 0 < Real.exp (1 / 5 : ℝ) := Real.exp_pos _
        have : (Real.exp (1 / 5 : ℝ))⁻¹ ≤ (100 / 99 : ℝ)⁻¹ :=
          (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 100 / 99)).mpr he1
        rw [show -(1 / 5 : ℝ) = -(1 / 5) by rfl, Real.exp_neg]
        simpa [one_div] using this
      exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 99 / 100)).2 he
    linarith [hlog, hbound]
  have hlogupp : Real.log (hairI0LaplaceJ z) ≤ (1 : ℝ) / 5 := by
    have hlog : Real.log (hairI0LaplaceJ z) ≤ Real.log (6 / 5) :=
      Real.log_le_log hJpos hupp
    have hbound : Real.log (6 / 5) ≤ (1 : ℝ) / 5 := by
      have he : (6 : ℝ) / 5 ≤ Real.exp (1 / 5 : ℝ) := by
        have hadd := Real.add_one_le_exp (1 / 5 : ℝ)
        linarith
      exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 6 / 5)).2 he
    linarith [hlog, hbound]
  have habs : |Real.log (hairI0LaplaceJ z)| ≤ (1 : ℝ) / 5 := by
    rw [abs_le]
    constructor <;> linarith [hloglow, hlogupp]
  have hfinal : |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| =
      |Real.log (hairI0LaplaceJ z)| := by
    rw [hlogJ]
    ring_nf
  rw [hfinal]
  exact habs

/-- Two-sided `log I₀` residual `≤ 1/20` for `z ≥ 11` (improves the `z ≥ 16`
threshold of `log_hairBesselI0_residual_gaussian`). -/
theorem log_hairBesselI0_residual_gaussian_eleven {z : ℝ} (hz : 11 ≤ z) :
    |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| ≤ (1 : ℝ) / 20 := by
  have hzpos : 0 < z := by linarith
  have hlogJ := log_hairBesselI0_eq_logJ hzpos
  have hlow := hairI0LaplaceJ_lower (by linarith : 4 ≤ z)
  have hupp := hairI0LaplaceJ_upper_of_eleven hz
  have hJpos := hairI0LaplaceJ_pos hzpos
  have hloglow : -(1 : ℝ) / 20 ≤ Real.log (hairI0LaplaceJ z) := by
    have hlog : Real.log (99 / 100) ≤ Real.log (hairI0LaplaceJ z) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 99 / 100) hlow
    have hbound : -(1 / 20 : ℝ) ≤ Real.log (99 / 100) := by
      have he : Real.exp (-(1 / 20 : ℝ)) ≤ 99 / 100 := by
        have he1 : Real.exp (1 / 20 : ℝ) ≥ 100 / 99 := by
          have hadd := Real.add_one_le_exp (1 / 20 : ℝ)
          linarith
        have hpos : 0 < Real.exp (1 / 20 : ℝ) := Real.exp_pos _
        have : (Real.exp (1 / 20 : ℝ))⁻¹ ≤ (100 / 99 : ℝ)⁻¹ :=
          (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 100 / 99)).mpr he1
        rw [show -(1 / 20 : ℝ) = -(1 / 20) by rfl, Real.exp_neg]
        simpa [one_div] using this
      exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 99 / 100)).2 he
    linarith [hlog, hbound]
  have hlogupp : Real.log (hairI0LaplaceJ z) ≤ (1 : ℝ) / 20 := by
    have hlog : Real.log (hairI0LaplaceJ z) ≤ Real.log (21 / 20) :=
      Real.log_le_log hJpos hupp
    have hbound : Real.log (21 / 20) ≤ (1 : ℝ) / 20 := by
      have he : (21 : ℝ) / 20 ≤ Real.exp (1 / 20 : ℝ) := by
        have hadd := Real.add_one_le_exp (1 / 20 : ℝ)
        norm_num at hadd ⊢
        linarith
      exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 21 / 20)).2 he
    linarith [hlog, hbound]
  have habs : |Real.log (hairI0LaplaceJ z)| ≤ (1 : ℝ) / 20 := by
    rw [abs_le]
    constructor <;> linarith [hloglow, hlogupp]
  have hfinal : |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| =
      |Real.log (hairI0LaplaceJ z)| := by
    rw [hlogJ]
    ring_nf
  rw [hfinal]
  exact habs

end HairSpec
