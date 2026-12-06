import Mathlib
import MtlxSpec.Extension.CapMassGeomR
import MtlxSpec.Extension.CapMassTree

/-!
EXT-SUPPORT: EXT-001 — bisection-tree certificate for a *parameter region*.

Same trees as `CapMassTree` (`CTree`), checked with the region leaf predicate `GParamsR.SafeP`:
`CTree.checkR`, `CTree.coverR_sound` (every bad point, for every `(α, μ)` of the region, lies in an
unsafe leaf) and `cap_mass_treeR_bound` (the sliver mass bound holds for all `(α, μ)` in the region).

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

namespace MtlxSpec.LobeError

open MeasureTheory Set Real

def CTree.checkR (P : GParamsR) : CTree → QBox → Bool
  | .safe rh rl, Q => decide (P.SafeP (Q.gbox rh rl))
  | .bad, _ => true
  | .splitU l r, Q => l.checkR P Q.lowU && r.checkR P Q.highU
  | .splitP l r, Q => l.checkR P Q.lowP && r.checkR P Q.highP

theorem CTree.coverR_sound (P : GParamsR) (T : CTree) : ∀ (Q : QBox), T.checkR P Q = true →
    ∀ {α μ sv sx sz : ℝ}, P.Facts α μ sv sx sz → ∀ u ψ : ℝ,
      (Q.u0 : ℝ) ≤ u → u ≤ Q.u1 → (Q.a : ℝ) ≤ ψ → ψ ≤ Q.b → ψ ≤ Real.pi →
      BadAt α μ P.rho sv sx sz u ψ → (u, ψ) ∈ boxUnion (T.unsafeBoxes Q) := by
  induction T with
  | safe rh rl =>
    intro Q hc α μ sv sx sz F u ψ h1 h2 h3 h4 h5 hbad
    exfalso
    simp only [CTree.checkR, decide_eq_true_eq] at hc
    exact (safePR_sound P (Q.gbox rh rl) F hc h1 h2 h3 h4 h5).1 hbad
  | bad =>
    intro Q _ α μ sv sx sz F u ψ h1 h2 h3 h4 _ _
    simp [CTree.unsafeBoxes, boxUnion, QBox.toBox, Box.set]
    tauto
  | splitU l r ihl ihr =>
    intro Q hc α μ sv sx sz F u ψ h1 h2 h3 h4 h5 hbad
    simp only [CTree.checkR, Bool.and_eq_true] at hc
    rw [CTree.unsafeBoxes, boxUnion_append]
    by_cases hm : u ≤ ((Q.u0 + Q.u1) / 2 : ℚ)
    · exact Or.inl (ihl _ hc.1 F u ψ h1 hm h3 h4 h5 hbad)
    · exact Or.inr (ihr _ hc.2 F u ψ (le_of_lt (not_le.1 hm)) h2 h3 h4 h5 hbad)
  | splitP l r ihl ihr =>
    intro Q hc α μ sv sx sz F u ψ h1 h2 h3 h4 h5 hbad
    simp only [CTree.checkR, Bool.and_eq_true] at hc
    rw [CTree.unsafeBoxes, boxUnion_append]
    by_cases hm : ψ ≤ ((Q.a + Q.b) / 2 : ℚ)
    · exact Or.inl (ihl _ hc.1 F u ψ h1 h2 h3 hm h5 hbad)
    · exact Or.inr (ihr _ hc.2 F u ψ h1 h2 (le_of_lt (not_le.1 hm)) h4 h5 hbad)

/-- A checked region tree bounds the sliver mass for every `(α, μ)` of the region. -/
theorem cap_mass_treeR_bound (P : GParamsR) (T : CTree) (hT : T.checkR P ⟨0, 1, 0, 4⟩ = true)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) {Y : Ω → ℝ × ℝ}
    (hY : Measurable Y)
    (hlaw : m.map Y = ENNReal.ofReal (1 / Real.pi) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi))
    {β : ℝ} (hβ : ((T.areaQ ⟨0, 1, 0, 4⟩ : ℚ) : ℝ) / 3 ≤ β)
    {α μ sv sx sz : ℝ} (F : P.Facts α μ sv sx sz) :
    (m {ω | BadAt α μ P.rho sv sx sz (Y ω).1 (Y ω).2}).toReal ≤ β := by
  refine toReal_bad_le_of_boxes_supp m hY Real.pi_pos hlaw (T.unsafeBoxes ⟨0, 1, 0, 4⟩) ?_ ?_
  · intro ω hω hbad
    obtain ⟨⟨hu0, hu1⟩, hp0, hp1⟩ := hω
    have := T.coverR_sound P ⟨0, 1, 0, 4⟩ hT F (Y ω).1 (Y ω).2
      (by simpa using hu0) (by simpa using hu1) (by simpa using hp0)
      (by have := Real.pi_le_four; simpa using le_trans hp1 this) hp1 hbad
    simpa using this
  · rw [CTree.totalArea_unsafe]
    have hA : (0 : ℝ) ≤ ((T.areaQ ⟨0, 1, 0, 4⟩ : ℚ) : ℝ) := by
      rw [← CTree.totalArea_unsafe]; exact totalArea_nonneg _
    calc ((T.areaQ ⟨0, 1, 0, 4⟩ : ℚ) : ℝ) / Real.pi
        ≤ ((T.areaQ ⟨0, 1, 0, 4⟩ : ℚ) : ℝ) / 3 :=
          div_le_div_of_nonneg_left hA (by norm_num) Real.pi_gt_three.le
      _ ≤ β := hβ

end MtlxSpec.LobeError
