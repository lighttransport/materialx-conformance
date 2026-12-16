import MtlxSpec.Extension.LightBsdfScatterBalance
import MtlxSpec.Extension.LightBsdfWalkStep

/-! EXT-SUPPORT: EXT-003 — the first-order term of the walk is the Smith height-correlated lobe.

A walk starts at the top (`u = 1`), going down. Its first collision height has the law `downCollision (1 + Λᵢ) 1`
(`lb_lambda` of a downward ray is `-(1 + Λᵢ)`). After a reflection the ray escapes from height `x` with
probability `x^{Λₒ}`. This file proves the two ingredients of the first-order exit probability:

* `G₁ = 1 / (1 + Λ)` and `G₂ = 1 / (1 + Λᵢ + Λₒ)` for the model's `smithG1` and `smithG2`;
* `∫ x^{Λₒ} d downCollision(k, 1) = k / (k + Λₒ)`, so with `k = 1 + Λᵢ` the exit probability is
  `(1 + Λᵢ) / (1 + Λᵢ + Λₒ) = G₂ / G₁(ωᵢ)`. -/

namespace MtlxSpec.LightBsdf.SmithFirst

open MeasureTheory Set Real
open scoped ENNReal
open MtlxSpec.LightBsdf.Walk MtlxSpec.LobeError

/-- Smith `Λ` of a direction with cosine `v > 0` for roughness `a`: `lb_lambda`'s `(√(1 + a² tan²θ) - 1)/2`. -/
noncomputable def lam (a v : ℝ) : ℝ := (smithL a v / v - 1) / 2

theorem smithG1_eq_lam {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hv1 : v ≤ 1) :
    smithG1 a v = 1 / (1 + lam a v) := by
  have hL := LobeError.smithL_pos ha hv.le hv1
  have hne : v + smithL a v ≠ 0 := by linarith
  have h1 : 1 + lam a v = (v + smithL a v) / (2 * v) := by
    unfold lam; field_simp; ring
  rw [h1, one_div_div]
  unfold smithG1
  ring

theorem smithG2_eq_lam {a v l : ℝ} (ha : 0 < a) (hv : 0 < v) (hv1 : v ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) :
    smithG2 a v l = 1 / (1 + lam a v + lam a l) := by
  have hLv := LobeError.smithL_pos ha hv.le hv1
  have hLl := LobeError.smithL_pos ha hl.le hl1
  have hne : v * smithL a l + l * smithL a v ≠ 0 := by positivity
  have h1 : 1 + lam a v + lam a l = (v * smithL a l + l * smithL a v) / (2 * v * l) := by
    unfold lam; field_simp; ring
  rw [h1, one_div_div]
  unfold smithG2
  ring

/-- `∫₀¹ (1 - r)^s dr = 1 / (1 + s)` for `s ≥ 0`. -/
theorem integral_one_sub_rpow {s : ℝ} (hs : 0 ≤ s) :
    ∫ r in (0 : ℝ)..1, (1 - r) ^ s = 1 / (1 + s) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ s) 1]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by linarith))]
  simp [Real.one_rpow, Real.zero_rpow (by linarith : s + 1 ≠ 0)]
  ring

/-- **The first-order exit probability.** A downward ray at the top has collision height law
`downCollision k 1`; a reflected ray at height `x` escapes with probability `x^p`. The average is `k / (k + p)`;
with `k = 1 + Λᵢ` and `p = Λₒ` it is `(1 + Λᵢ)/(1 + Λᵢ + Λₒ) = G₂/G₁`. -/
theorem down_exit_integral {k p : ℝ} (hk : 0 < k) (hp : 0 ≤ p) :
    ∫⁻ x, ENNReal.ofReal (x ^ p) ∂(downCollision k 1) = ENNReal.ofReal (k / (k + p)) := by
  unfold downCollision
  rw [lintegral_map (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ p))
    (by unfold downHeight; fun_prop)]
  have hpk : 0 ≤ p / k := div_nonneg hp hk.le
  have hcongr : ∀ r ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (downHeight k 1 r ^ p) =
      ENNReal.ofReal ((1 - r) ^ (p / k)) := fun r hr => by
    unfold downHeight
    have hq : 0 ≤ 1 - r := by linarith [hr.2]
    rw [one_mul, ← Real.rpow_mul hq, one_div, inv_mul_eq_div]
  rw [setLIntegral_congr_fun measurableSet_Icc hcongr]
  have hint : IntegrableOn (fun r : ℝ => (1 - r) ^ (p / k)) (Icc 0 1) := by
    apply ContinuousOn.integrableOn_Icc
    exact (continuous_const.sub continuous_id).continuousOn.rpow_const (fun _ _ => Or.inr hpk)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun r hr =>
      Real.rpow_nonneg (by linarith [hr.2]) _))]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_one_sub_rpow hpk]
  field_simp

theorem lam_nonneg {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hv1 : v ≤ 1) : 0 ≤ lam a v := by
  have h := LobeError.smithL_ge_self ha hv.le hv1
  have : 1 ≤ smithL a v / v := (one_le_div hv).2 h
  unfold lam; linarith

/-- **The first-order exit probability is `G₂ / G₁`.** A walk that starts at the top, travelling down along
`ωᵢ` (cosine `vᵢ`), collides at a height with law `downCollision (1 + Λᵢ) 1`; a reflected ray towards `ωₒ`
(cosine `vₒ`) escapes with probability `x^{Λₒ}`. The average is the height-correlated Smith ratio
`G₂(ωᵢ, ωₒ) / G₁(ωᵢ)`. -/
theorem first_order_exit {a v l : ℝ} (ha : 0 < a) (hv : 0 < v) (hv1 : v ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (x ^ lam a l) ∂(downCollision (1 + lam a v) 1) =
      ENNReal.ofReal (smithG2 a v l / smithG1 a v) := by
  have h1 := lam_nonneg ha hv hv1
  have h2 := lam_nonneg ha hl hl1
  rw [down_exit_integral (by linarith) h2, smithG2_eq_lam ha hv hv1 hl hl1, smithG1_eq_lam ha hv hv1]
  congr 1
  have : 0 < 1 + lam a v := by linarith
  have : 0 < 1 + lam a v + lam a l := by linarith
  field_simp

end MtlxSpec.LightBsdf.SmithFirst
