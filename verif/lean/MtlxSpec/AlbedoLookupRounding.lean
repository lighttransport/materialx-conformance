import MtlxSpec.AlbedoNativeConstants

namespace MtlxSpec.AlbedoTableLookup

/-- Two-stage index error: subtraction error is amplified by the axis size,
then multiplication rounding adds its own error. -/
theorem axis_product_error (m eps n sub product es ep : ℝ)
    (hn : 0 ≤ n) (hs : |sub - (m - eps)| ≤ es)
    (hp : |product - sub * n| ≤ ep) :
    |product - (m - eps) * n| ≤ ep + es * n := by
  have ht := abs_add_le (product - sub * n) ((sub - (m - eps)) * n)
  have he : product - (m - eps) * n =
      (product - sub * n) + (sub - (m - eps)) * n := by ring
  rw [he]
  rw [abs_mul, abs_of_nonneg hn] at ht
  have hm := mul_le_mul_of_nonneg_right hs hn
  linarith

/-- For the 64-cell axes, these per-operation budgets imply the product-error
hypothesis used by stored_axis_slack. Their IEEE justification remains separate. -/
theorem axis64_product_error (m eps sub product : ℝ)
    (hs : |sub - (m - eps)| ≤ (1 : ℝ)/2^53)
    (hp : |product - sub * 64| ≤ (1 : ℝ)/2^47) :
    |product - (m - eps) * 64| ≤ (1 : ℝ)/2^45 := by
  have h := axis_product_error m eps 64 sub product (1/2^53) (1/2^47)
    (by norm_num) hs hp
  have hb : (1 : ℝ)/2^47 + 1/2^53*64 ≤ 1/2^45 := by norm_num
  exact h.trans hb

/-- The upper endpoint uses addition; apply the same signed-subtraction proof. -/
theorem axis64_upper_error (m eps sub product : ℝ)
    (hs : |sub - (m + eps)| ≤ (1 : ℝ)/2^53)
    (hp : |product - sub * 64| ≤ (1 : ℝ)/2^47) :
    |product - (m + eps) * 64| ≤ (1 : ℝ)/2^45 := by
  have h := axis64_product_error m (-eps) sub product (by simpa using hs) hp
  simpa using h

/-- Error in the rounded eta difference and rounded acceptance threshold both
contribute. fabs is exact for finite IEEE values once subtraction is modeled. -/
theorem eta_test_error (etaF centre hw eps difference threshold ed et : ℝ)
    (hd : |difference - (etaF - centre)| ≤ ed)
    (ht : |threshold - (hw - eps)| ≤ et)
    (haccept : |difference| ≤ threshold) :
    |etaF - centre| ≤ hw - eps + (ed + et) := by
  have htri := abs_sub_le (etaF - centre) difference 0
  have herr : |(etaF - centre) - difference| ≤ ed := by
    rw [abs_sub_comm]; exact hd
  have hthreshold := (abs_le.mp ht).2
  simpa only [sub_zero] using (show |etaF - centre - 0| ≤ hw - eps + (ed + et) by
    simp only [sub_zero] at htri ⊢
    linarith)

end MtlxSpec.AlbedoTableLookup
