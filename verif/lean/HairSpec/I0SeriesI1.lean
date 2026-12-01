import HairSpec.I0Riccati
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Series for `I₁ = I₀'`

`hairBesselI1 z = ∑ₘ (z/2)^(2m+1) / (m! (m+1)!)`, obtained by termwise
differentiation of the `I₀` series (`hasDerivAt_tsum_of_isPreconnected`) and
uniqueness of the derivative.  No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Termwise derivative of `besselI0Term`. -/
noncomputable def besselI0TermDeriv (x : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (x ^ 2 / 4) ^ (n - 1) * (x / 2) / (n.factorial : ℝ) ^ 2

theorem hasDerivAt_besselI0Term (n : ℕ) (y : ℝ) :
    HasDerivAt (fun x => besselI0Term x n) (besselI0TermDeriv y n) y := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (y / 2) y := by
    have := (hasDerivAt_pow 2 y).div_const 4
    refine this.congr_deriv ?_
    simp
    ring
  have h := (h1.pow n).div_const ((n.factorial : ℝ) ^ 2)
  refine h.congr_deriv ?_
  unfold besselI0TermDeriv
  ring

/-- Dominating sequence for the derivative terms on `|y| < R`. -/
noncomputable def besselI0TermDom (R : ℝ) (n : ℕ) : ℝ :=
  (R / 2) * ((R ^ 2 / 4 + 1) ^ n / (n.factorial : ℝ))

theorem besselI0TermDom_summable (R : ℝ) : Summable (besselI0TermDom R) :=
  (Real.summable_pow_div_factorial (R ^ 2 / 4 + 1)).mul_left (R / 2)

theorem norm_besselI0TermDeriv_le {R y : ℝ} (_hR : 0 ≤ R) (hy : |y| ≤ R) (n : ℕ) :
    ‖besselI0TermDeriv y n‖ ≤ besselI0TermDom R n := by
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfpos : 0 < (n.factorial : ℝ) := by linarith
  have hnf : (n : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial n
  have hy2 : y ^ 2 / 4 ≤ R ^ 2 / 4 + 1 := by
    have : y ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [abs_le.1 hy]) (by linarith [abs_le.1 hy])
    linarith
  have hy20 : 0 ≤ y ^ 2 / 4 := by positivity
  have hc1 : (1 : ℝ) ≤ R ^ 2 / 4 + 1 := by nlinarith [sq_nonneg R]
  have hpow : (y ^ 2 / 4) ^ (n - 1) ≤ (R ^ 2 / 4 + 1) ^ n := by
    calc (y ^ 2 / 4) ^ (n - 1) ≤ (R ^ 2 / 4 + 1) ^ (n - 1) := pow_le_pow_left₀ hy20 hy2 _
      _ ≤ (R ^ 2 / 4 + 1) ^ n := pow_le_pow_right₀ hc1 (Nat.sub_le n 1)
  unfold besselI0TermDeriv besselI0TermDom
  have hsq : 0 < (n.factorial : ℝ) ^ 2 := by positivity
  have habs : ‖(n : ℝ) * (y ^ 2 / 4) ^ (n - 1) * (y / 2) / (n.factorial : ℝ) ^ 2‖ =
      (n : ℝ) * (y ^ 2 / 4) ^ (n - 1) * |y / 2| / (n.factorial : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n : ℝ)),
      abs_of_nonneg (pow_nonneg hy20 _), abs_of_pos hsq]
  rw [habs]
  have hyR : |y / 2| ≤ R / 2 := by rw [abs_div]; norm_num; linarith
  have hnum : (n : ℝ) * (y ^ 2 / 4) ^ (n - 1) * |y / 2| ≤
      (n.factorial : ℝ) * ((R ^ 2 / 4 + 1) ^ n * (R / 2)) := by
    have h0 : 0 ≤ (y ^ 2 / 4) ^ (n - 1) := pow_nonneg hy20 _
    calc (n : ℝ) * (y ^ 2 / 4) ^ (n - 1) * |y / 2|
        ≤ (n.factorial : ℝ) * (R ^ 2 / 4 + 1) ^ n * (R / 2) := by
          apply mul_le_mul (mul_le_mul hnf hpow h0 hfpos.le) hyR (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity)]
  calc (n : ℝ) * (y ^ 2 / 4) ^ (n - 1) * |y / 2|
      ≤ (n.factorial : ℝ) * ((R ^ 2 / 4 + 1) ^ n * (R / 2)) := hnum
    _ = R / 2 * ((R ^ 2 / 4 + 1) ^ n / (n.factorial : ℝ)) * (n.factorial : ℝ) ^ 2 := by
      field_simp

theorem hasDerivAt_hairBesselI0_tsum (z : ℝ) :
    HasDerivAt hairBesselI0 (∑' n, besselI0TermDeriv z n) z := by
  have hR : 0 ≤ |z| + 1 := by positivity
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n x => besselI0Term x n)
    (g' := fun n y => besselI0TermDeriv y n) (t := Metric.ball (0 : ℝ) (|z| + 1)) (y₀ := 0) (y := z)
    (besselI0TermDom_summable (|z| + 1)) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected
    (fun n y _ => hasDerivAt_besselI0Term n y)
    (fun n y hy => norm_besselI0TermDeriv_le hR (by
      have := mem_ball_zero_iff.1 hy; exact this.le) n)
    (Metric.mem_ball_self (by positivity)) (besselI0Term_summable 0)
    (by simp [Metric.mem_ball])
  exact h

theorem summable_besselI0TermDeriv (z : ℝ) : Summable (besselI0TermDeriv z) :=
  Summable.of_norm_bounded (besselI0TermDom_summable (|z| + 1))
    (fun n => norm_besselI0TermDeriv_le (by positivity) (by linarith) n)

theorem hairBesselI1_eq_tsum (z : ℝ) :
    hairBesselI1 z = ∑' n, besselI0TermDeriv z n :=
  (hasDerivAt_hairBesselI0 z).unique (hasDerivAt_hairBesselI0_tsum z)

end HairSpec
