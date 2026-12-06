import HairSpec.I0LaplaceGaussianFour

/-!
# `log I₀` residual bounds down to `z ≥ 2`

Reuses the `z`-agnostic window-`[-2,2]` cores of `I0LaplaceGaussianFour` and supplies
the `z ≥ 2` tail estimates:

* `J(z) ≥ 1 + 1/(8z) - 1/19` for `z ≥ 2`;
* `J(z) ≤ 1 + 1/(8z) + 3/(5z²) + 1/11` for `z ≥ 2`;
* corrected residual `≤ 1/4` and plain residual `≤ 1/3` for `z ≥ 2`.

These are far from the measured values (the true plain residual at `z = 2` is
about `0.09`) but are rigorous. No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory Filter

/-- `exp(-14/5) ≤ 1/15`. -/
theorem exp_neg_14_5_le : Real.exp (-(14 / 5 : ℝ)) ≤ 1 / 15 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h2 : (7.38 : ℝ) ≤ Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul 1 2]
      norm_num
    rw [h]
    have : (7.38 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) he1 2)
  have h08 : (2.12 : ℝ) ≤ Real.exp (4 / 5) := by
    have h := Real.quadratic_le_exp_of_nonneg (x := (4 / 5 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hprod : Real.exp (14 / 5 : ℝ) = Real.exp 2 * Real.exp (4 / 5) := by
    rw [← Real.exp_add]
    norm_num
  have hge : (15 : ℝ) ≤ Real.exp (14 / 5 : ℝ) := by
    rw [hprod]
    have hnum : (15 : ℝ) ≤ 7.38 * 2.12 := by norm_num
    exact hnum.trans (mul_le_mul h2 h08 (by norm_num) (by positivity))
  rw [Real.exp_neg]
  have hle : (Real.exp (14 / 5 : ℝ))⁻¹ ≤ ((15 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hge
  simpa [one_div] using hle

/-- `√(z/2π) ≤ 2z/7` for `z ≥ 2`. -/
theorem sqrt_div_two_pi_le_two {z : ℝ} (hz : 2 ≤ z) :
    Real.sqrt (z / (2 * π)) ≤ 2 * z / 7 := by
  have hzpos : 0 < z := by linarith
  have hsz : Real.sqrt (2 * π * z) ≥ 7 / 2 := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [hz, Real.pi_gt_d2]
  have hid : Real.sqrt (z / (2 * π)) / z = 1 / Real.sqrt (2 * π * z) := by
    have h := sqrt_div_two_pi_div (z := z) (s := (1 : ℝ)) hzpos (by norm_num)
    simpa using h
  have h1 : Real.sqrt (z / (2 * π)) / z ≤ 2 / 7 := by
    rw [hid]
    calc 1 / Real.sqrt (2 * π * z) ≤ 1 / (7 / 2) :=
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7 / 2) hsz
      _ = 2 / 7 := by norm_num
  have := (div_le_iff₀ hzpos).1 h1
  linarith

/-- `z e^{-2z} ≤ 2 e^{-4}` for `z ≥ 2`. -/
theorem mul_exp_neg_two_mul_le {z : ℝ} (hz : 2 ≤ z) :
    z * Real.exp (-2 * z) ≤ 2 * Real.exp (-4) := by
  have hF := Real.add_one_le_exp (2 * (z - 2))
  have hEF : Real.exp (-2 * z) * Real.exp (2 * (z - 2)) = Real.exp (-4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : 0 < Real.exp (-2 * z) := Real.exp_pos _
  rw [← hEF]
  have : 0 ≤ Real.exp (-2 * z) * (2 * Real.exp (2 * (z - 2)) - z) :=
    mul_nonneg hE.le (by linarith)
  nlinarith [this]

/-- `z e^{-7z/5} ≤ 2 e^{-14/5}` for `z ≥ 2`. -/
theorem mul_exp_neg_seven_fifths_le_two {z : ℝ} (hz : 2 ≤ z) :
    z * Real.exp (-(7 * z / 5)) ≤ 2 * Real.exp (-(14 / 5)) := by
  have hF := Real.add_one_le_exp (7 * (z - 2) / 5)
  have hEF : Real.exp (-(7 * z / 5)) * Real.exp (7 * (z - 2) / 5) = Real.exp (-(14 / 5)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : 0 < Real.exp (-(7 * z / 5)) := Real.exp_pos _
  rw [← hEF]
  have : 0 ≤ Real.exp (-(7 * z / 5)) * (2 * Real.exp (7 * (z - 2) / 5) - z) :=
    mul_nonneg hE.le (by linarith)
  nlinarith [this]

/-- `∫₂^∞ x⁴ e^{-zx²/2} ≤ 16 e^{-2z}/(z-1)` for `z ≥ 2`. -/
theorem integral_Ioi_two_pow4_le_z2 {z : ℝ} (hz : 2 ≤ z) :
    ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
      16 * (Real.exp (-2 * z) / (z - 1)) := by
  have hzpos : 0 < z := by linarith
  have hz1 : 0 < z - 1 := by linarith
  have hpoint : ∀ x ∈ Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
      16 * Real.exp (-2) * Real.exp (-(z - 1) * x) := by
    intro x hx
    have hx2 : (2 : ℝ) ≤ x := le_of_lt hx
    have hy : x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4 - 1) := by
      have h := Real.add_one_le_exp (x ^ 2 / 4 - 1)
      linarith
    have hy2 : (x ^ 2 / 4) ^ 2 ≤ Real.exp (x ^ 2 / 4 - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hy 2
    have hx4 : x ^ 4 ≤ 16 * Real.exp (x ^ 2 / 2 - 2) := by
      have h : Real.exp (x ^ 2 / 4 - 1) ^ 2 = Real.exp (x ^ 2 / 2 - 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h] at hy2
      nlinarith [hy2]
    have hexp : Real.exp (x ^ 2 / 2 - 2) * Real.exp (-z * x ^ 2 / 2) ≤
        Real.exp (-2) * Real.exp (-(z - 1) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg hz1.le (mul_nonneg (by linarith : (0 : ℝ) ≤ x)
        (by linarith : (0 : ℝ) ≤ x - 2))]
    have hE := Real.exp_pos (-z * x ^ 2 / 2)
    calc x ^ 4 * Real.exp (-z * x ^ 2 / 2)
        ≤ (16 * Real.exp (x ^ 2 / 2 - 2)) * Real.exp (-z * x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hx4 hE.le
      _ = 16 * (Real.exp (x ^ 2 / 2 - 2) * Real.exp (-z * x ^ 2 / 2)) := by ring
      _ ≤ 16 * (Real.exp (-2) * Real.exp (-(z - 1) * x)) :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = 16 * Real.exp (-2) * Real.exp (-(z - 1) * x) := by ring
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
      ∫ x in Set.Ioi (2 : ℝ), 16 * Real.exp (-2) * Real.exp (-(z - 1) * x) := by
    apply setIntegral_mono_on hf4
    · exact (exp_neg_integrableOn_Ioi 2 hz1).const_mul _
    · exact measurableSet_Ioi
    · intro x hx
      exact hpoint x hx
  have hval := integral_exp_mul_Ioi (a := -(z - 1)) (by linarith) 2
  have hconst : ∫ x in Set.Ioi (2 : ℝ), 16 * Real.exp (-2) * Real.exp (-(z - 1) * x) =
      16 * Real.exp (-2) * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-(z - 1) * x) :=
    integral_const_mul _ _
  rw [hconst, hval] at hmono
  have e1 : Real.exp (-2) * Real.exp (-(z - 1) * 2) = Real.exp (-2 * z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2) ≤
        16 * Real.exp (-2) * (-Real.exp (-(z - 1) * 2) / -(z - 1)) := hmono
    _ = 16 * (Real.exp (-2) * Real.exp (-(z - 1) * 2) / (z - 1)) := by
        rw [neg_div_neg_eq]
        ring
    _ = 16 * (Real.exp (-2 * z) / (z - 1)) := by rw [e1]

/-- Lower bound for `z ≥ 2`: `1 + 1/(8z) - 1/19 ≤ J(z)`. -/
theorem hairI0LaplaceJ_lower_sharp_z2 {z : ℝ} (hz : 2 ≤ z) :
    1 + 1 / (8 * z) - 1 / 19 ≤ hairI0LaplaceJ z := by
  have hzpos : 0 < z := by linarith
  have hT1 := integral_Ioi_two_exp_le hzpos
  have hT4 := integral_Ioi_two_pow4_le_z2 hz
  have hS := sqrt_div_two_pi_le_two hz
  have hS0 := Real.sqrt_nonneg (z / (2 * π))
  have he4 := exp_neg_four_le
  have hsq : Real.sqrt (z / (2 * π)) / z ≤ 2 / 7 := by
    rw [div_le_iff₀ hzpos]
    linarith
  have hErr1 : 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x ^ 2 / 2)) ≤
      1 / 90 := by
    have hexp4 : Real.exp (-2 * z) ≤ Real.exp (-4) := by
      apply Real.exp_le_exp.2
      linarith
    calc 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (2 : ℝ), Real.exp (-z * x ^ 2 / 2))
        ≤ 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-2 * z) / z)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hT1 hS0
      _ = 2 * ((Real.sqrt (z / (2 * π)) / z) * Real.exp (-2 * z)) := by ring
      _ ≤ 2 * ((2 / 7) * Real.exp (-4)) := by
          have hnn : (0 : ℝ) ≤ Real.exp (-2 * z) := (Real.exp_pos _).le
          have h1 : Real.sqrt (z / (2 * π)) / z * Real.exp (-2 * z) ≤
              (2 / 7) * Real.exp (-2 * z) := mul_le_mul_of_nonneg_right hsq hnn
          have h2 : (2 / 7) * Real.exp (-2 * z) ≤ (2 / 7) * Real.exp (-4) := by
            apply mul_le_mul_of_nonneg_left hexp4 (by norm_num)
          nlinarith [h1, h2]
      _ ≤ 1 / 90 := by nlinarith [he4]
  have hErr4 : (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
      ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ≤ 1 / 35 := by
    have hze := mul_exp_neg_two_mul_le hz
    have hE0 : 0 < Real.exp (-2 * z) := Real.exp_pos _
    have hz1 : (1 : ℝ) / (z - 1) ≤ 2 / z := by
      rw [div_le_div_iff₀ (by linarith) hzpos]
      linarith
    have hfrac : Real.exp (-2 * z) / (z - 1) ≤ 2 * Real.exp (-2 * z) / z := by
      have h := mul_le_mul_of_nonneg_left hz1 hE0.le
      have e1 : Real.exp (-2 * z) / (z - 1) = Real.exp (-2 * z) * (1 / (z - 1)) := by ring
      have e2 : 2 * Real.exp (-2 * z) / z = Real.exp (-2 * z) * (2 / z) := by ring
      rw [e1, e2]
      exact h
    calc (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
          ∫ x in Set.Ioi (2 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2))
        ≤ (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
            (16 * (Real.exp (-2 * z) / (z - 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hT4 hS0
      _ ≤ (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
            (16 * (2 * Real.exp (-2 * z) / z))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hS0
          exact mul_le_mul_of_nonneg_left hfrac (by norm_num)
      _ = (59 * 32 / 720) * (Real.sqrt (z / (2 * π)) * Real.exp (-2 * z)) := by
          field_simp
          norm_num
      _ ≤ (59 * 32 / 720) * ((2 * z / 7) * Real.exp (-2 * z)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hS hE0.le
      _ = (59 * 64 / 5040) * (z * Real.exp (-2 * z)) := by ring
      _ ≤ (59 * 64 / 5040) * (2 * Real.exp (-4)) := by
          apply mul_le_mul_of_nonneg_left hze (by norm_num)
      _ ≤ 1 / 35 := by nlinarith [he4]
  have hsmall1 : 1 / (480 * z) ≤ 1 / 960 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsmall2 : 7 / (96 * z ^ 3) ≤ 1 / 109 := by
    have h3 : (2 : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hz 3
    have h4 : (2 : ℝ) ^ 3 = 8 := by norm_num
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [h3, h4]
  have hc := hairI0LaplaceJ_lower_core_two hzpos hErr1 hErr4 hsmall1 hsmall2
  have hnum : (1 / 90 + 1 / 35 + 1 / 960 + 1 / 109 : ℝ) ≤ 1 / 19 := by norm_num
  linarith

/-- Tail estimate for `z ≥ 2` on `[2,π]` (scaled). -/
theorem hairI0LaplaceJ_tail_le_z2 {z : ℝ} (hz : 2 ≤ z) :
    2 * (Real.sqrt (z / (2 * π)) * ((π - 2) * Real.exp (-(7 * z / 5)))) ≤ 1 / 11 := by
  have hzpos : 0 < z := by linarith
  have hS := sqrt_div_two_pi_le_two hz
  have hpi : π - 2 ≤ (23 : ℝ) / 20 := by
    have h := Real.pi_lt_d2
    linarith
  have hpi0 : 0 ≤ π - 2 := by linarith [Real.pi_gt_three]
  have hze := mul_exp_neg_seven_fifths_le_two hz
  have he := exp_neg_14_5_le
  have hE0 := Real.exp_pos (-(7 * z / 5))
  calc 2 * (Real.sqrt (z / (2 * π)) * ((π - 2) * Real.exp (-(7 * z / 5))))
      ≤ 2 * ((2 * z / 7) * ((23 / 20) * Real.exp (-(7 * z / 5)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul hS _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hpi hE0.le
    _ = (23 * 4 / 140) * (z * Real.exp (-(7 * z / 5))) := by ring
    _ ≤ (23 * 4 / 140) * (2 * Real.exp (-(14 / 5))) := by
        apply mul_le_mul_of_nonneg_left hze (by norm_num)
    _ ≤ (23 * 4 / 140) * (2 * (1 / 15)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [he]
    _ ≤ 1 / 11 := by norm_num

/-- Upper bound for `z ≥ 2`: `J(z) ≤ 1 + 1/(8z) + 3/(5z²) + 1/11`. -/
theorem hairI0LaplaceJ_upper_sharp_z2 {z : ℝ} (hz : 2 ≤ z) :
    hairI0LaplaceJ z ≤ 1 + 1 / (8 * z) + 3 / (5 * z ^ 2) + 1 / 11 :=
  hairI0LaplaceJ_upper_core_two (by linarith) (hairI0LaplaceJ_tail_le_z2 hz)

/-- Corrected two-sided `log I₀` residual `≤ 1/4` for `z ≥ 2`. -/
theorem log_hairBesselI0_residual_gaussian_corrected_z2 {z : ℝ} (hz : 2 ≤ z) :
    |Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤ 1 / 4 := by
  have hzpos : 0 < z := by linarith
  have hlogJ := log_hairBesselI0_eq_logJ hzpos
  have hlow := hairI0LaplaceJ_lower_sharp_z2 hz
  have hupp := hairI0LaplaceJ_upper_sharp_z2 hz
  have hJpos := hairI0LaplaceJ_pos hzpos
  have hu0 : 0 < 1 / (8 * z) := by positivity
  have hu16 : 1 / (8 * z) ≤ (1 : ℝ) / 16 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * z)]
    nlinarith
  have hw0 : (0 : ℝ) ≤ 1 / (16 * z ^ 2) := by positivity
  have hq : 1 / (16 * z ^ 2) ≤ (1 : ℝ) / 64 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * z ^ 2)]
    nlinarith [hz, sq_nonneg z]
  have hq3 : 3 / (5 * z ^ 2) ≤ (3 : ℝ) / 20 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * z ^ 2)]
    nlinarith [hz, sq_nonneg z]
  set t : ℝ := 1 / (8 * z) - 1 / 19 with htdef
  have h0 : -(1 / 19 : ℝ) ≤ t := by rw [htdef]; linarith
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
  have hlogJupp : Real.log (hairI0LaplaceJ z) ≤ 1 / (8 * z) + 3 / (5 * z ^ 2) + 1 / 11 := by
    have h1 : Real.log (hairI0LaplaceJ z) ≤ hairI0LaplaceJ z - 1 :=
      Real.log_le_sub_one_of_pos hJpos
    linarith [h1, hupp]
  have hfinal : Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) =
      Real.log (hairI0LaplaceJ z) - (1 / (8 * z) + 1 / (16 * z ^ 2)) := by
    rw [hlogJ]
    ring
  have ht2 : t ^ 2 ≤ 1 / 256 := by
    have h1 : t ≤ 1 / 16 := by rw [htdef]; linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t + 1 / 16)
      (by linarith : (0 : ℝ) ≤ 1 / 16 - t)]
  rw [hfinal, abs_le]
  constructor
  · rw [htdef] at hlogJlow ht2
    linarith
  · linarith

/-- Plain `log I₀` residual `≤ 1/3` for `z ≥ 2`. -/
theorem log_hairBesselI0_residual_gaussian_z2 {z : ℝ} (hz : 2 ≤ z) :
    |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| ≤ (1 : ℝ) / 3 := by
  have hzpos : 0 < z := by linarith
  have hc := log_hairBesselI0_residual_gaussian_corrected_z2 hz
  have hu16 : 1 / (8 * z) ≤ (1 : ℝ) / 16 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * z)]
    nlinarith
  have hq : 1 / (16 * z ^ 2) ≤ (1 : ℝ) / 64 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * z ^ 2)]
    nlinarith [hz, sq_nonneg z]
  have hu0 : 0 < 1 / (8 * z) := by positivity
  have hw0 : (0 : ℝ) ≤ 1 / (16 * z ^ 2) := by positivity
  rw [abs_le] at hc ⊢
  constructor <;> linarith [hc.1, hc.2]

end HairSpec
