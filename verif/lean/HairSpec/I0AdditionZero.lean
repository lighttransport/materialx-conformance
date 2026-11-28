import HairSpec.I0IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The `a = 0` case of the Bessel addition identity

Proves

    ∫_{−1}^{1} I₀(b√(1−s²)) ds = 2 sinh b / b

(the normal-incidence case of the longitudinal normalization identity). The
cosine moments `∫_{−1}^{1}(1−s²)^k ds = 2·4^k(k!)²/(2k+1)!` are evaluated via
the substitution `s = cos θ` and Wallis' formula, then the `I₀` series is
integrated termwise. No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory

open Real MeasureTheory

theorem integral_one_sub_sq_pow (k : ℕ) :
    (∫ s in (-1:ℝ)..1, (1 - s ^ 2) ^ k) =
      ∫ θ in (0:ℝ)..π, sin θ ^ (2 * k + 1) := by
  have h := intervalIntegral.integral_comp_mul_deriv
    (f := Real.cos) (f' := fun x : ℝ => -Real.sin x)
    (g := fun u : ℝ => (1 - u ^ 2) ^ k) (a := (0:ℝ)) (b := π)
    (by intro x _; simpa using Real.hasDerivAt_cos x)
    (by fun_prop) (by fun_prop)
  simp only [Real.cos_pi, Real.cos_zero] at h
  have hleft : (∫ x in (0:ℝ)..π, ((fun u : ℝ => (1 - u ^ 2) ^ k) ∘ Real.cos) x *
      (-Real.sin x)) = -∫ x in (0:ℝ)..π, sin x ^ (2 * k + 1) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    have : ((fun u : ℝ => (1 - u ^ 2) ^ k) ∘ Real.cos) x * (-Real.sin x) =
        -(sin x ^ (2 * k + 1)) := by
      simp only [Function.comp_apply]
      rw [show 1 - cos x ^ 2 = sin x ^ 2 by rw [← sin_sq]]
      rw [show (sin x ^ 2) ^ k = sin x ^ (2 * k) by rw [pow_mul]]
      ring
    simpa using this
  rw [hleft] at h
  have hsym : (∫ u in (1:ℝ)..(-1), (1 - u ^ 2) ^ k) =
      -∫ u in (-1:ℝ)..1, (1 - u ^ 2) ^ k := by
    rw [intervalIntegral.integral_symm]
  rw [hsym] at h
  linarith


open Real MeasureTheory

theorem prod_odd_factorial (k : ℕ) :
    (∏ i ∈ Finset.range k, (2 * (i:ℝ) + 2) / (2 * i + 3)) =
      (4^k * ((k.factorial : ℝ))^2) / ((2*k+1).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hpow : (4:ℝ) ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    rw [hpow]
    have hf1 : ((2 * (k+1) + 1).factorial : ℝ) =
        (2 * (k+1) + 1 : ℝ) * ((2*(k+1)).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hf1]
    have hf1b : ((2*(k+1)).factorial : ℝ) =
        (2*(k+1) : ℝ) * ((2*k+1).factorial : ℝ) := by
      rw [show 2*(k+1) = 2*k+1+1 by ring, Nat.factorial_succ]
      push_cast
      ring
    rw [hf1b]
    have hf2 : ((k+1).factorial : ℝ) = ((k+1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hf2]
    push_cast
    field_simp
    ring

theorem integral_one_sub_sq_pow_eq (k : ℕ) :
    (∫ s in (-1:ℝ)..1, (1 - s ^ 2) ^ k) =
      2 * 4^k * ((k.factorial : ℝ))^2 / ((2*k+1).factorial : ℝ) := by
  rw [integral_one_sub_sq_pow, integral_sin_pow_odd, prod_odd_factorial]
  ring


open Real MeasureTheory

theorem tsum_even_inv_odd_factorial (b : ℝ) (hb : b ≠ 0) :
    (∑' k : ℕ, b ^ (2*k) / ((2*k+1).factorial : ℝ)) = sinh b / b := by
  have h := Real.hasSum_sinh b
  have hdiv := h.div_const b
  have htsum : (∑' k : ℕ, b ^ (2*k) / ((2*k+1).factorial : ℝ)) = sinh b / b := by
    rw [← hdiv.tsum_eq]
    congr 1 with k
    rw [show b ^ (2*k+1) / ((2*k+1).factorial : ℝ) / b =
        b ^ (2*k) / ((2*k+1).factorial : ℝ) by
      field_simp [hb]
      ring]
  exact htsum

set_option maxHeartbeats 2000000 in
theorem integral_i0_zero (b : ℝ) (hb : b ≠ 0) :
    (∫ s in (-1:ℝ)..1, hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) =
      2 * sinh b / b := by
  have hmeas : ∀ k, AEStronglyMeasurable
      (fun s : ℝ => besselI0Term (b * Real.sqrt (1 - s ^ 2)) k)
      (volume.restrict (Set.uIoc (-1) 1)) := by
    intro k
    have hcont : Continuous fun s : ℝ =>
        besselI0Term (b * Real.sqrt (1 - s ^ 2)) k := by
      unfold besselI0Term
      fun_prop
    exact hcont.aestronglyMeasurable
  have hbound : ∀ k, ∀ᵐ s ∂volume, s ∈ Set.uIoc (-1) 1 →
      ‖besselI0Term (b * Real.sqrt (1 - s ^ 2)) k‖ ≤
        (b ^ 2 / 4) ^ k / ((k.factorial : ℝ) ^ 2) := by
    intro k
    filter_upwards with s hs
    have hmem : s ∈ Set.Ioc (-1:ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hs
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
    have hsq : b ^ 2 * (1 - s ^ 2) ≤ b ^ 2 := by nlinarith [sq_nonneg b]
    have harg : (b * Real.sqrt (1 - s ^ 2)) ^ 2 ≤ b ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]
      exact hsq
    unfold besselI0Term
    rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ _)]
    have h4 : (0:ℝ) ≤ b ^ 2 / 4 := by positivity
    gcongr
  have hsum_bound : ∀ᵐ s : ℝ ∂volume, s ∈ Set.uIoc (-1) 1 →
      Summable (fun k : ℕ => (b ^ 2 / 4) ^ k / ((k.factorial : ℝ) ^ 2)) := by
    filter_upwards with s _
    exact besselI0Term_summable b
  have hint_bound : IntervalIntegrable
      (fun _ : ℝ => ∑' k : ℕ, (b ^ 2 / 4) ^ k / ((k.factorial : ℝ) ^ 2)) volume (-1) 1 := by
    exact continuous_const.intervalIntegrable _ _
  have hlim : ∀ᵐ s : ℝ ∂volume, s ∈ Set.uIoc (-1) 1 →
      HasSum (fun k : ℕ => besselI0Term (b * Real.sqrt (1 - s ^ 2)) k)
        (hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) := by
    filter_upwards with s _
    have h := (besselI0Term_summable (b * Real.sqrt (1 - s ^ 2))).hasSum
    rwa [hairBesselI0]
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (-1:ℝ)) (b := 1)
    (F := fun (k : ℕ) (s : ℝ) => besselI0Term (b * Real.sqrt (1 - s ^ 2)) k)
    (f := fun s : ℝ => hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))
    (bound := fun (k : ℕ) (_ : ℝ) => (b ^ 2 / 4) ^ k / ((k.factorial : ℝ) ^ 2))
    hmeas hbound hsum_bound hint_bound hlim
  have hterm : ∀ k : ℕ, (∫ s in (-1:ℝ)..1,
      besselI0Term (b * Real.sqrt (1 - s ^ 2)) k) =
      (b ^ 2 / 4) ^ k / ((k.factorial : ℝ) ^ 2) *
        (∫ s in (-1:ℝ)..1, (1 - s ^ 2) ^ k) := by
    intro k
    rw [show (∫ s in (-1:ℝ)..1, besselI0Term (b * Real.sqrt (1 - s ^ 2)) k) =
        ∫ s in (-1:ℝ)..1,
          (b ^ 2 / 4) ^ k * (1 - s ^ 2) ^ k / ((k.factorial : ℝ) ^ 2) by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Set.Icc (-1:ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hs
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs'.1, hs'.2]
      change ((b * Real.sqrt (1 - s ^ 2)) ^ 2 / 4) ^ k /
          ((k.factorial : ℝ) ^ 2) =
        (b ^ 2 / 4) ^ k * (1 - s ^ 2) ^ k / ((k.factorial : ℝ) ^ 2)
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]
      rw [show b ^ 2 * (1 - s ^ 2) / 4 = (b ^ 2 / 4) * (1 - s ^ 2) by ring]
      rw [mul_pow]]
    have heq : (fun s : ℝ => (b ^ 2 / 4) ^ k * (1 - s ^ 2) ^ k /
        ((k.factorial : ℝ) ^ 2)) =
        fun s => ((b ^ 2 / 4) ^ k / ((k.factorial : ℝ) ^ 2)) * (1 - s ^ 2) ^ k := by
      funext s
      ring
    rw [heq, intervalIntegral.integral_const_mul]
  have hf_eq : (fun k : ℕ => ∫ s in (-1:ℝ)..1,
        besselI0Term (b * Real.sqrt (1 - s ^ 2)) k) =
      fun k : ℕ => 2 * b ^ (2*k) / ((2*k+1).factorial : ℝ) := by
    funext k
    rw [hterm, integral_one_sub_sq_pow_eq]
    have hk : (0:ℝ) < (k.factorial : ℝ) := by positivity
    field_simp [hk.ne']
    rw [← mul_pow, show b ^ 2 / 4 * 4 = b ^ 2 by ring, pow_mul]
  have hsum_eq : (∑' k : ℕ, ∫ s in (-1:ℝ)..1,
        besselI0Term (b * Real.sqrt (1 - s ^ 2)) k) = 2 * sinh b / b := by
    rw [hf_eq]
    rw [show (∑' k : ℕ, 2 * b ^ (2*k) / ((2*k+1).factorial : ℝ)) =
        2 * ∑' k : ℕ, b ^ (2*k) / ((2*k+1).factorial : ℝ) by
      rw [← tsum_mul_left]
      congr 1 with k
      ring]
    rw [tsum_even_inv_odd_factorial b hb]
    ring
  rw [← hmain.tsum_eq, hsum_eq]

end HairSpec
