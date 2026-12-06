import Mathlib

/-!
EXT-SUPPORT: EXT-001 — pointwise interface energy bound.

The certified R/T *quadrature* is not needed to bound the interface energy.  Per
sample, the evaluator in lightrt `examples/mtlxrender/bsdf.c` computes

    r = F * (G2(v,l_v) / G1(v))
    t = (1 - F) * (G2(v,l_t) / G1(v))

with `F ∈ [0,1]` (Fresnel) and each Smith masking fraction in `[0,1]`.  Hence
`r + t ≤ 1` pointwise, with no integration and no quadrature certificate.  This
module proves exactly that, plus the masking fraction bound it needs.

The masking bound reduces to `l ≤ sqrt(a² + (1-a²)l²)`, which holds for
`l ∈ [0,1]` and `a > 0`; the height-correlated Smith ratio is therefore at most
one and no numerical enclosure is involved.

What remains a quadrature obligation (and is *not* claimed here) is the
direction-weighted mean of the binary32 evaluation error (`ρ̄`), i.e. the
`hgood` premise of the herr replacement.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Real

/-- `sqrt(a² + (1-a²)v²)`, the Smith `Λ` helper for direction cosine `v`. -/
noncomputable def smithL (a v : ℝ) : ℝ := Real.sqrt (a ^ 2 + (1 - a ^ 2) * v ^ 2)

/-- `G1 = 2v / (v + smithL a v)`. -/
noncomputable def smithG1 (a v : ℝ) : ℝ := 2 * v / (v + smithL a v)

/-- `G2 = 2vl / (v·smithL a l + l·smithL a v)`, height-correlated Smith. -/
noncomputable def smithG2 (a v l : ℝ) : ℝ :=
  2 * v * l / (v * smithL a l + l * smithL a v)

/-- Cross-multiplied comparison of two positive-denominator ratios. -/
theorem div_le_div_of_pos {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    (a / b ≤ c / d ↔ a * d ≤ c * b) := by
  rw [div_le_iff₀ hb, div_mul_eq_mul_div, le_div_iff₀ hd]

/-- The Smith helper is at least its argument on `[0,1]`. -/
theorem smithL_ge_self {a v : ℝ} (ha : 0 < a) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    v ≤ smithL a v := by
  have hsq : v ^ 2 ≤ a ^ 2 + (1 - a ^ 2) * v ^ 2 := by
    have h : (0 : ℝ) ≤ a ^ 2 * (1 - v ^ 2) := by
      have h2 : (0 : ℝ) ≤ 1 - v ^ 2 := by nlinarith [hv0, hv1]
      exact mul_nonneg (sq_nonneg a) h2
    nlinarith [h]
  calc v = Real.sqrt (v ^ 2) := (Real.sqrt_sq hv0).symm
    _ ≤ Real.sqrt (a ^ 2 + (1 - a ^ 2) * v ^ 2) := Real.sqrt_le_sqrt hsq

/-- The Smith helper is positive. -/
theorem smithL_pos {a v : ℝ} (ha : 0 < a) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < smithL a v := by
  have h : 0 < a ^ 2 + (1 - a ^ 2) * v ^ 2 := by
    rcases le_or_gt (a ^ 2) 1 with ha1 | ha1
    · have h2 : (0 : ℝ) ≤ 1 - a ^ 2 := by linarith
      nlinarith [sq_nonneg a, sq_nonneg v, mul_nonneg h2 (sq_nonneg v)]
    · have h2 : 1 - a ^ 2 < 0 := by linarith
      have h3 : (1 - a ^ 2) * v ^ 2 ≥ (1 - a ^ 2) * 1 := by
        have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv0, hv1]
        nlinarith [h2, hv2]
      nlinarith
  exact Real.sqrt_pos.mpr h

/-- `G1 > 0` for `v > 0`. -/
theorem smithG1_pos {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hv1 : v ≤ 1) :
    0 < smithG1 a v := by
  unfold smithG1
  have h : 0 < v + smithL a v := by
    have := smithL_pos (a := a) (v := v) ha (le_of_lt hv) hv1
    linarith
  exact div_pos (by linarith) h

/-- The height-correlated Smith masking fraction is at most one:
`G2/G1 = l(v + lv) / (v·ll + l·lv) ≤ 1` because `l ≤ ll`. -/
theorem smith_ratio_le_one {a v l : ℝ} (ha : 0 < a) (hv : 0 < v) (hv1 : v ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    smithG2 a v l / smithG1 a v ≤ 1 := by
  have hv0 : 0 ≤ v := le_of_lt hv
  have hLV : 0 < smithL a v := smithL_pos ha hv0 hv1
  have hg1 : 0 < smithG1 a v := smithG1_pos ha hv hv1
  have hLL : 0 ≤ smithL a l := le_of_lt (smithL_pos ha hl0 hl1)
  have hLLge : l ≤ smithL a l := smithL_ge_self ha hl0 hl1
  have hden : 0 < v * smithL a l + l * smithL a v := by
    have hLLpos : 0 < smithL a l := smithL_pos ha hl0 hl1
    have h1 : 0 < v * smithL a l := mul_pos hv hLLpos
    have h2 : 0 ≤ l * smithL a v := mul_nonneg hl0 (le_of_lt hLV)
    linarith
  rw [div_le_one hg1]
  unfold smithG1 smithG2
  rw [div_le_div_of_pos hden (by linarith [hLV, hv])]
  have hkey : l * (v + smithL a v) ≤ v * smithL a l + l * smithL a v := by
    nlinarith [hLLge, hv, hLL, hLV]
  nlinarith [hkey, hv, hLV]

/-- Pointwise interface energy: reflection plus transmission never exceeds one.
This is the algebraic content of `sum += fr * G2/g1` and
`sum += (1-fr) * G2/g1` over disjoint direction sets, with both masking
fractions in `[0,1]`. -/
theorem lobe_weight_sum_le_one {F rr rt : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hr0 : 0 ≤ rr) (hr1 : rr ≤ 1) (ht0 : 0 ≤ rt) (ht1 : rt ≤ 1) :
    F * rr + (1 - F) * rt ≤ 1 := by
  nlinarith

end MtlxSpec.LobeError
