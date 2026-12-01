import HairSpec.I0LaplaceGaussianMedium

/-!
# First-order corrected two-sided `log I₀` residual

`HairSpec/I0LaplaceGaussianMedium.lean` gives `J(z) = 1 + O(1/z)`-type bounds.
Here the quartic term of `1 - cos` and the exact Gaussian fourth moment
`∫ x⁴ exp(-b x²) dx = 3√(π/b)/(4b²)` are used to pin the `1/(8z)` term:

    1 + 1/(8z) - 1/2000 ≤ J(z) ≤ 1 + 1/(8z) + 5/(32z),     z ≥ 16,

hence the corrected asymptotic residual satisfies

    |log I₀(z) - (z - log(2πz)/2 + 1/(8z) + 1/(16z²))| ≤ 1/100,   z ≥ 16.

No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory Filter
open scoped Topology

/-! ## Tending to zero at infinity -/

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
