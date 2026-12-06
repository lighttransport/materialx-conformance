import Mathlib
import MtlxSpec.Extension.JointWeight

/-!
EXT-SUPPORT: EXT-001 — algebraic (calculus-free) core of Lemma A of the joint envelope.

The Smith ratio `R = (1 + Λ_v) / (1 + Λ_v + Λ_l)` is the only direction-dependent
factor shared by both composed sampling weights.  Its finite-difference identities show
that the sensitivity to each Λ is a *bounded ratio*, not a division by a small cosine:

  R(a, l) - R(b, l) = l (a - b) / ((1+a+l)(1+b+l))
  R(v, l₁) - R(v, l₂) = (1+v)(l₂ - l₁) / ((1+v+l₁)(1+v+l₂))

Together with the 1/2-Lipschitz property of `Λ(x) = x²/(2(1+√(1+x²)))`, these give the
joint bound without any relative-error division by `oh`, `nl` or `Δ`.

No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.Extension

/-- Smith Lambda in the form that makes its Lipschitz property immediate. -/
lemma smithLambda_sqrt_form (x : ℝ) :
    x ^ 2 / (2 * (1 + Real.sqrt (1 + x ^ 2))) = (Real.sqrt (1 + x ^ 2) - 1) / 2 := by
  exact (smithLambda_noncancel x).symm

/-- `x ↦ √(1+x²)` is 1-Lipschitz.  The proof uses
 * `|√u - √v| = |u-v|/(√u+√v)` and `√(1+x²) ≥ |x|`, so the denominator dominates
 `|x+y|`; no case split on the signs of x and y is needed. -/
lemma sqrt_one_add_sq_lipschitz (x y : ℝ) :
    |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| ≤ |x - y| := by
  have hsx : 0 ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_nonneg _
  have hsy : 0 ≤ Real.sqrt (1 + y ^ 2) := Real.sqrt_nonneg _
  have hsqx : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg x])
  have hsqy : (Real.sqrt (1 + y ^ 2)) ^ 2 = 1 + y ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg y])
  have hden : 0 < Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) := by positivity
  have hid : Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)
      = (x ^ 2 - y ^ 2) / (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) := by
    field_simp [ne_of_gt hden]
    nlinarith
  rw [hid, abs_div, abs_of_pos hden]
  have hxle : |x| ≤ Real.sqrt (1 + x ^ 2) :=
    (sq_le_sq₀ (abs_nonneg x) hsx).mp (by rw [sq_abs, hsqx]; nlinarith [sq_nonneg x])
  have hyle : |y| ≤ Real.sqrt (1 + y ^ 2) :=
    (sq_le_sq₀ (abs_nonneg y) hsy).mp (by rw [sq_abs, hsqy]; nlinarith [sq_nonneg y])
  have hbound : |x + y| ≤ Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) :=
    (abs_add_le x y).trans (add_le_add hxle hyle)
  have hsq : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
  rw [hsq, abs_mul]
  exact (div_le_iff₀ hden).mpr
    (mul_le_mul_of_nonneg_left hbound (abs_nonneg (x - y)))

/-- Smith's Λ is 1/2-Lipschitz for nonnegative scaled slopes. -/
lemma smithLambda_lipschitz {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    |x ^ 2 / (2 * (1 + Real.sqrt (1 + x ^ 2))) -
      y ^ 2 / (2 * (1 + Real.sqrt (1 + y ^ 2)))| ≤ |x - y| / 2 := by
  rw [smithLambda_sqrt_form, smithLambda_sqrt_form]
  have h : |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| ≤ |x - y| :=
    sqrt_one_add_sq_lipschitz x y
  have heq : (Real.sqrt (1 + x ^ 2) - 1) / 2 - (Real.sqrt (1 + y ^ 2) - 1) / 2
      = (Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)) / 2 := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- Exact finite difference of the Smith ratio in its first argument. -/
lemma smithRatio_sub_v {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    (1 + a) / (1 + a + l) - (1 + b) / (1 + b + l)
      = l * (a - b) / ((1 + a + l) * (1 + b + l)) := by
  have hda : 1 + a + l ≠ 0 := by positivity
  have hdb : 1 + b + l ≠ 0 := by positivity
  field_simp [hda, hdb]
  ring

/-- Exact finite difference of the Smith ratio in its second argument. -/
lemma smithRatio_sub_l {v l₁ l₂ : ℝ} (hv : 0 ≤ v) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    (1 + v) / (1 + v + l₁) - (1 + v) / (1 + v + l₂)
      = (1 + v) * (l₂ - l₁) / ((1 + v + l₁) * (1 + v + l₂)) := by
  have hd1 : 1 + v + l₁ ≠ 0 := by positivity
  have hd2 : 1 + v + l₂ ≠ 0 := by positivity
  field_simp [hd1, hd2]
  ring

/-- The view-side sensitivity is bounded by the *other* Λ, not by 1/cos. -/
lemma smithRatio_sens_v {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    |(1 + a) / (1 + a + l) - (1 + b) / (1 + b + l)|
      ≤ |a - b| * l / ((1 + a + l) * (1 + b + l)) := by
  rw [smithRatio_sub_v ha hb hl]
  rw [abs_div, abs_mul, abs_of_nonneg hl]
  rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 1 + a + l)
                                 (by positivity : 0 ≤ 1 + b + l))]
  ring_nf
  exact le_rfl

/-- The light-side sensitivity is bounded by `1/(1+Λ_v) ≤ 1`. -/
lemma smithRatio_sens_l {v l₁ l₂ : ℝ} (hv : 0 ≤ v) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    |(1 + v) / (1 + v + l₁) - (1 + v) / (1 + v + l₂)|
      ≤ |l₂ - l₁| / (1 + v) := by
  rw [smithRatio_sub_l hv hl₁ hl₂]
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + v)]
  rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 1 + v + l₁)
                                 (by positivity : 0 ≤ 1 + v + l₂))]
  have hpos : 0 < (1 + v + l₁) * (1 + v + l₂) := by positivity
  have hvpos : 0 < 1 + v := by positivity
  rw [div_le_div_iff₀ hpos hvpos]
  have hsum : 0 ≤ (1 + v) * (l₁ + l₂) := mul_nonneg (le_of_lt hvpos) (add_nonneg hl₁ hl₂)
  have hprod : 0 ≤ l₁ * l₂ := mul_nonneg hl₁ hl₂
  have hden_ge : (1 + v) ^ 2 ≤ (1 + v + l₁) * (1 + v + l₂) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hden_ge (abs_nonneg (l₂ - l₁))]

end MtlxSpec.Extension
