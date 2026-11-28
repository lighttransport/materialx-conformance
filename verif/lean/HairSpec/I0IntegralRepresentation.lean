import HairSpec.Longitudinal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integral representation of the modified Bessel function `I₀`

Proves the classical representation

    I₀(z) = (1 / 2π) ∫_{−π}^{π} exp(z cos θ) dθ

by expanding the exponential, integrating termwise (dominated convergence),
and evaluating the cosine moments:
`∫_{−π}^{π} cos^{2k} = 2π (2k)!/(4^k (k!)²)`, `∫_{−π}^{π} cos^{2k+1} = 0`.
This is the first step toward the exact longitudinal normalization identity.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory

open Real MeasureTheory

theorem integral_cos_pow_even_zero_pi (n : ℕ) :
    (∫ x in (0:ℝ)..π, cos x ^ (2 * n)) =
      π * ∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / (2 * i + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    rw [integral_cos_pow (a := (0:ℝ)) (b := π) (n := 2 * k)]
    rw [Real.sin_pi, Real.sin_zero]
    simp only [mul_zero, sub_zero, zero_div, zero_add]
    rw [ih, Finset.prod_range_succ]
    field_simp
    push_cast
    ring_nf

theorem integral_cos_pow_odd_zero_pi (n : ℕ) :
    (∫ x in (0:ℝ)..π, cos x ^ (2 * n + 1)) = 0 := by
  induction n with
  | zero => simp [integral_cos]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]
    rw [integral_cos_pow (a := (0:ℝ)) (b := π) (n := 2 * k + 1)]
    simp [Real.sin_pi, ih]

theorem integral_cos_pow_two_pi (n : ℕ) :
    (∫ x in (-π)..π, cos x ^ n) = 2 * ∫ x in (0:ℝ)..π, cos x ^ n := by
  have hcont : Continuous fun x : ℝ => cos x ^ n := Real.continuous_cos.pow n
  have h1 : IntervalIntegrable (fun x : ℝ => cos x ^ n) volume (-π) 0 := hcont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => cos x ^ n) volume (0:ℝ) π := hcont.intervalIntegrable _ _
  have hsplit : (∫ x in (-π)..π, cos x ^ n) =
      (∫ x in (-π)..0, cos x ^ n) + ∫ x in (0:ℝ)..π, cos x ^ n :=
    (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  rw [hsplit]
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun x : ℝ => cos x ^ n) (d := 0) (a := (-π)) (b := 0)
  simp only [zero_sub, neg_neg] at h
  have hfun : (fun x : ℝ => cos (-x) ^ n) = fun x => cos x ^ n := by
    funext x
    rw [Real.cos_neg]
  rw [hfun] at h
  rw [h]
  ring_nf


open Real MeasureTheory

theorem prod_odd_even_eq_factorial (n : ℕ) :
    (∏ i ∈ Finset.range n, (2 * (i:ℝ) + 1) / (2 * i + 2)) =
      ((2*n).factorial : ℝ) / (4^n * ((n.factorial : ℝ))^2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hpow : (4:ℝ) ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    rw [hpow]
    have hf1 : ((2 * (k+1)).factorial : ℝ) =
        (2 * (k+1) : ℝ) * ((2*k+1).factorial : ℝ) := by
      rw [show 2 * (k+1) = 2*k+1+1 by ring, Nat.factorial_succ]
      push_cast
      ring
    rw [hf1]
    have hf2 : ((k+1).factorial : ℝ) = ((k+1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hf2]
    push_cast
    field_simp
    have hf3 : ((2*k+1).factorial : ℝ) = (2*k+1 : ℝ) * ((2*k).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hf3]
    ring


open Real MeasureTheory

set_option maxHeartbeats 4000000 in
theorem hasSum_integral_exp_cos (z : ℝ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ) *
        ∫ θ in (-π)..π, cos θ ^ n)
      (∫ θ in (-π)..π, exp (z * cos θ)) := by
  have hmeas : ∀ n, AEStronglyMeasurable
      (fun θ : ℝ => (z * cos θ) ^ n / (n.factorial : ℝ))
      (volume.restrict (Set.uIoc (-π) π)) := by
    intro n
    exact (by fun_prop : Continuous fun θ : ℝ => (z * cos θ) ^ n / (n.factorial : ℝ)).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-π) π →
      ‖(z * cos θ) ^ n / (n.factorial : ℝ)‖ ≤ |z| ^ n / (n.factorial : ℝ) := by
    intro n
    filter_upwards with θ _
    rw [norm_div, norm_pow, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (n.factorial : ℝ))]
    have hcos : |cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hz : 0 ≤ |z| := abs_nonneg z
    have hfac : 0 < (n.factorial : ℝ) := by positivity
    have hmul : |z| * |cos θ| ≤ |z| := by
      simpa using mul_le_mul_of_nonneg_left hcos hz
    gcongr
  have hsum_bound : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-π) π →
      Summable (fun n : ℕ => |z| ^ n / (n.factorial : ℝ)) := by
    filter_upwards with θ _
    exact Real.summable_pow_div_factorial |z|
  have htsum : (∑' n : ℕ, |z| ^ n / (n.factorial : ℝ)) = exp |z| := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) |z|).symm
  have hint_bound : IntervalIntegrable (fun _ : ℝ => ∑' n : ℕ, |z| ^ n / (n.factorial : ℝ))
      volume (-π) π := by
    rw [htsum]
    exact continuous_const.intervalIntegrable _ _
  have hlim : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-π) π →
      HasSum (fun n : ℕ => (z * cos θ) ^ n / (n.factorial : ℝ)) (exp (z * cos θ)) := by
    filter_upwards with θ _
    have hs : Summable (fun n : ℕ => (z * cos θ) ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial _
    have htsum' : (∑' n : ℕ, (z * cos θ) ^ n / (n.factorial : ℝ)) = exp (z * cos θ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (z * cos θ)).symm
    have h := hs.hasSum
    rwa [htsum'] at h
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (-π)) (b := π)
    (F := fun (n : ℕ) (θ : ℝ) => (z * cos θ) ^ n / (n.factorial : ℝ))
    (f := fun θ : ℝ => exp (z * cos θ))
    (bound := fun (n : ℕ) (_ : ℝ) => |z| ^ n / (n.factorial : ℝ))
    hmeas hbound hsum_bound hint_bound hlim
  convert h using 1
  ext n
  rw [show (fun θ : ℝ => (z * cos θ) ^ n / (n.factorial : ℝ)) =
      fun θ => z ^ n * cos θ ^ n / (n.factorial : ℝ) by
    funext θ
    rw [mul_pow]]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  ring


open Real MeasureTheory

set_option maxHeartbeats 2000000 in
theorem integral_exp_cos_eq (z : ℝ) :
    (∫ θ in (-π)..π, exp (z * cos θ)) = 2 * π * hairBesselI0 z := by
  let g : ℕ → ℝ := fun n => z ^ n / (n.factorial : ℝ) * ∫ θ in (-π)..π, cos θ ^ n
  have hg : HasSum g (∫ θ in (-π)..π, exp (z * cos θ)) := hasSum_integral_exp_cos z
  have hg_even : ∀ k : ℕ, g (2 * k) =
      2 * π * ((z ^ 2 / 4) ^ k / ((k.factorial : ℝ) ^ 2)) := by
    intro k
    simp only [g]
    rw [integral_cos_pow_two_pi, integral_cos_pow_even_zero_pi,
      prod_odd_even_eq_factorial]
    field_simp
    rw [← mul_pow, show 4 * (z ^ 2 / 4) = z ^ 2 by ring, pow_mul]
  have hg_odd : ∀ k : ℕ, g (2 * k + 1) = 0 := by
    intro k
    simp only [g]
    rw [integral_cos_pow_two_pi, integral_cos_pow_odd_zero_pi]
    ring
  have hinj_even : Function.Injective (fun k : ℕ => 2 * k) :=
    mul_right_injective₀ (by norm_num : (2:ℕ) ≠ 0)
  have hinj_odd : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b h
    simp only at h
    omega
  have hsum_even : Summable (fun k : ℕ => g (2 * k)) :=
    hg.summable.comp_injective hinj_even
  have hsum_odd : Summable (fun k : ℕ => g (2 * k + 1)) :=
    hg.summable.comp_injective hinj_odd
  have hodd_zero : (∑' k : ℕ, g (2 * k + 1)) = 0 := by
    rw [show (fun k : ℕ => g (2 * k + 1)) = fun _ => 0 by
      funext k
      exact hg_odd k]
    simp
  have hfull : (∑' k : ℕ, g (2 * k)) = (∫ θ in (-π)..π, exp (z * cos θ)) := by
    have h := tsum_even_add_odd hsum_even hsum_odd
    rw [hodd_zero, add_zero, hg.tsum_eq] at h
    exact h
  have heven_eq : (∑' k : ℕ, g (2 * k)) = 2 * π * hairBesselI0 z := by
    rw [show (fun k : ℕ => g (2 * k)) =
        fun k => 2 * π * ((z ^ 2 / 4) ^ k / ((k.factorial : ℝ) ^ 2)) by
      funext k
      exact hg_even k]
    rw [tsum_mul_left]
    congr 1
  rw [← hfull, heven_eq]

end HairSpec
