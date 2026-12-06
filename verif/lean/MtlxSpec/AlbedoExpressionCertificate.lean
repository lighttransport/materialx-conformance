import MtlxSpec.IntervalExpr

namespace MtlxSpec.Certified
open Binary32

/-- SPEC: Albedo certification leaf: evaluate the actual expression over a
whole input box; neither a sampled response nor an unverified bound is accepted. -/
def checkAlbedoExpression (expr : Expr) (box : Nat → Enclosure) (upper : Rat) : Bool :=
  match expr.range box with
  | none => false
  | some out => decide (0 ≤ value out.lower ∧ value out.upper ≤ upper ∧ upper ≤ 1)

/-- Uniform over every real environment in the box. Identification of expr.real
with the dielectric response is deliberately a separate proof obligation. -/
theorem checkAlbedoExpression_sound (expr : Expr) (box : Nat → Enclosure) (upper : Rat)
    (h : checkAlbedoExpression expr box upper = true)
    (env : Nat → ℝ) (henv : ∀ n, (box n).Contains (env n)) :
    0 ≤ expr.real env ∧ expr.real env ≤ (upper : ℝ) := by
  unfold checkAlbedoExpression at h
  cases hc : expr.range box with
  | none => simp [hc] at h
  | some out =>
    rw [hc] at h
    have hb : 0 ≤ value out.lower ∧ value out.upper ≤ upper ∧ upper ≤ 1 := of_decide_eq_true h
    have hs := Expr.range_sound expr box env henv out hc
    have hlo : (0 : ℝ) ≤ (value out.lower : ℝ) := by exact_mod_cast hb.1
    have hhi : (value out.upper : ℝ) ≤ (upper : ℝ) := (Rat.cast_le (K := ℝ)).2 hb.2.1
    exact ⟨hlo.trans hs.2.1,hs.2.2.trans hhi⟩

/-- Rejected expression arithmetic cannot be promoted to a certificate. -/
theorem checkAlbedoExpression_reject (expr : Expr) (box : Nat → Enclosure) (upper : Rat)
    (h : expr.range box = none) : checkAlbedoExpression expr box upper = false := by
  simp [checkAlbedoExpression,h]

example : checkAlbedoExpression (.var 0) (fun _ => ⟨0,0x3f800000⟩) 1 = true := by
  decide +kernel

example : checkAlbedoExpression (.var 0) (fun _ => ⟨0,0x3f800000⟩) (1/2) = false := by
  decide +kernel

example : checkAlbedoExpression (.divide (.lit 0x3f800000) (.lit 0))
    (fun _ => ⟨0,0x3f800000⟩) 1 = false := by
  decide +kernel

end MtlxSpec.Certified
