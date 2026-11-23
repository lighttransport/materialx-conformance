import Mathlib

/-!
EXT-SUPPORT: EXT-001 — algebraic core of the joint-weight certified evaluator.

The composed sampling weights `W_R = F·G2/G1` and `W_T = (1-F)·G2/G1` are evaluated
from the Smith masking ratio `R = (1+Λ_v)/(1+Λ_v+Λ_l)` and a Fresnel piece.  This module
contains the algebraic identities and the generic piecewise-assembly lemma used by the
certified-surrogate model; the numeric per-cell bounds are supplied by the certifier as
data (see doc/validation/joint-weight-envelope-2026-11-23.md).

No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.Extension

/-- Smith's Lambda in non-cancelling form.  The first expression subtracts two nearly
equal numbers as x → 0; the second is algebraically identical and stable. -/
lemma smithLambda_noncancel (x : ℝ) :
    (Real.sqrt (1 + x ^ 2) - 1) / 2 = x ^ 2 / (2 * (1 + Real.sqrt (1 + x ^ 2))) := by
  have hsq : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := by
    exact Real.sq_sqrt (by nlinarith [sq_nonneg x])
  have hden : 1 + Real.sqrt (1 + x ^ 2) ≠ 0 := by positivity
  field_simp [hden]
  nlinarith

/-- The height-correlated Smith ratio R = G2/G1 is a convex combination weight. -/
lemma smithRatio_bounds {lv ll : ℝ} (hlv : 0 ≤ lv) (hll : 0 ≤ ll) :
    0 ≤ (1 + lv) / (1 + lv + ll) ∧ (1 + lv) / (1 + lv + ll) ≤ 1 := by
  have hp : 0 < 1 + lv + ll := by positivity
  constructor
  · exact div_nonneg (by positivity) (le_of_lt hp)
  · calc
      (1 + lv) / (1 + lv + ll) ≤ (1 + lv + ll) / (1 + lv + ll) :=
        (div_le_div_iff_of_pos_right hp).mpr (by linarith)
      _ = 1 := div_self (ne_of_gt hp)

/-- Generic assembly of a two-piece surrogate: if each piece meets its own bound on its
range, the split evaluator meets the common bound on the union. -/
lemma piecewise_two_bound {a b c ε ε₁ ε₂ : ℝ} {f g₁ g₂ : ℝ → ℝ}
    (_hab : a ≤ b) (_hbc : b ≤ c)
    (h₁ : ∀ x ∈ Set.Icc a b, |g₁ x - f x| ≤ ε₁)
    (h₂ : ∀ x ∈ Set.Icc b c, |g₂ x - f x| ≤ ε₂)
    (hε₁ : ε₁ ≤ ε) (hε₂ : ε₂ ≤ ε) :
    ∀ x ∈ Set.Icc a c, |(if x ≤ b then g₁ x else g₂ x) - f x| ≤ ε := by
  intro x hx
  by_cases hxb : x ≤ b
  · have hxi : x ∈ Set.Icc a b := ⟨hx.1, hxb⟩
    simpa [hxb] using (h₁ x hxi).trans hε₁
  · have hxi : x ∈ Set.Icc b c := ⟨le_of_not_ge hxb, hx.2⟩
    simpa [hxb] using (h₂ x hxi).trans hε₂

end MtlxSpec.Extension
