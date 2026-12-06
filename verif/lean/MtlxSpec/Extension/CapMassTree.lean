import Mathlib
import MtlxSpec.Extension.CapMassBoxCover
import MtlxSpec.Extension.CapMassGeom

/-!
EXT-SUPPORT: EXT-001 — bisection-tree certificate for the cap-mass sliver.

A certificate is a binary tree over the root box `[0,1] × [0,4]` (`4 ≥ π`): a `safe rh`
leaf must satisfy `GParams.SafeP`; a `bad` leaf is counted at full area; `splitU` /
`splitP` bisect `u` / `ψ`.  `check` is a pure-`ℚ` `Bool` evaluated by the kernel
(`decide +kernel`, no `native_decide`); `cap_mass_tree_bound` turns `check = true`
into `(μ Bad).toReal ≤ β` through `CapMassBoxCover` and `CapMassGeom.safeP_sound`.

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 2000000

namespace MtlxSpec.LobeError

open MeasureTheory Set Real

structure QBox where
  u0 : ℚ
  u1 : ℚ
  a : ℚ
  b : ℚ

inductive CTree
  | safe (rh rl : ℚ)
  | bad
  | splitU (l r : CTree)
  | splitP (l r : CTree)

namespace QBox
def lowU (Q : QBox) : QBox := ⟨Q.u0, (Q.u0 + Q.u1) / 2, Q.a, Q.b⟩
def highU (Q : QBox) : QBox := ⟨(Q.u0 + Q.u1) / 2, Q.u1, Q.a, Q.b⟩
def lowP (Q : QBox) : QBox := ⟨Q.u0, Q.u1, Q.a, (Q.a + Q.b) / 2⟩
def highP (Q : QBox) : QBox := ⟨Q.u0, Q.u1, (Q.a + Q.b) / 2, Q.b⟩
def toBox (Q : QBox) : Box := ⟨Q.u0, Q.u1, Q.a, Q.b⟩
def gbox (Q : QBox) (rh rl : ℚ) : GBox := ⟨Q.u0, Q.u1, Q.a, Q.b, rh, rl⟩
end QBox

def CTree.check (P : GParams) : CTree → QBox → Bool
  | .safe rh rl, Q => decide (P.SafeP (Q.gbox rh rl))
  | .bad, _ => true
  | .splitU l r, Q => l.check P Q.lowU && r.check P Q.highU
  | .splitP l r, Q => l.check P Q.lowP && r.check P Q.highP

def CTree.unsafeBoxes : CTree → QBox → List Box
  | .safe _ _, _ => []
  | .bad, Q => [Q.toBox]
  | .splitU l r, Q => l.unsafeBoxes Q.lowU ++ r.unsafeBoxes Q.highU
  | .splitP l r, Q => l.unsafeBoxes Q.lowP ++ r.unsafeBoxes Q.highP

def CTree.areaQ : CTree → QBox → ℚ
  | .safe _ _, _ => 0
  | .bad, Q => max 0 (Q.u1 - Q.u0) * max 0 (Q.b - Q.a)
  | .splitU l r, Q => l.areaQ Q.lowU + r.areaQ Q.highU
  | .splitP l r, Q => l.areaQ Q.lowP + r.areaQ Q.highP

theorem boxUnion_append (l1 l2 : List Box) :
    boxUnion (l1 ++ l2) = boxUnion l1 ∪ boxUnion l2 := by
  ext p; simp [boxUnion, or_and_right, exists_or]

theorem totalArea_append (l1 l2 : List Box) :
    totalArea (l1 ++ l2) = totalArea l1 + totalArea l2 := by
  simp [totalArea]

theorem CTree.totalArea_unsafe (T : CTree) : ∀ Q : QBox,
    totalArea (T.unsafeBoxes Q) = ((T.areaQ Q : ℚ) : ℝ) := by
  induction T with
  | safe rh rl => intro Q; simp [CTree.unsafeBoxes, CTree.areaQ, totalArea]
  | bad =>
    intro Q
    simp [CTree.unsafeBoxes, CTree.areaQ, totalArea, QBox.toBox, Box.area]
  | splitU l r ihl ihr =>
    intro Q; simp only [CTree.unsafeBoxes, CTree.areaQ, totalArea_append, ihl, ihr]; push_cast; rfl
  | splitP l r ihl ihr =>
    intro Q; simp only [CTree.unsafeBoxes, CTree.areaQ, totalArea_append, ihl, ihr]; push_cast; rfl

theorem CTree.cover_sound (P : GParams) {sv sx sz : ℝ} (F : P.Facts sv sx sz) (T : CTree) :
    ∀ (Q : QBox), T.check P Q = true → ∀ u ψ : ℝ,
      (Q.u0 : ℝ) ≤ u → u ≤ Q.u1 → (Q.a : ℝ) ≤ ψ → ψ ≤ Q.b → ψ ≤ Real.pi →
      BadAt P.al P.mu P.rho sv sx sz u ψ → (u, ψ) ∈ boxUnion (T.unsafeBoxes Q) := by
  induction T with
  | safe rh rl =>
    intro Q hc u ψ h1 h2 h3 h4 h5 hbad
    exfalso
    simp only [CTree.check, decide_eq_true_eq] at hc
    exact (safeP_sound P (Q.gbox rh rl) F hc h1 h2 h3 h4 h5).1 hbad
  | bad =>
    intro Q _ u ψ h1 h2 h3 h4 _ _
    simp [CTree.unsafeBoxes, boxUnion, QBox.toBox, Box.set]
    tauto
  | splitU l r ihl ihr =>
    intro Q hc u ψ h1 h2 h3 h4 h5 hbad
    simp only [CTree.check, Bool.and_eq_true] at hc
    rw [CTree.unsafeBoxes, boxUnion_append]
    by_cases hm : u ≤ ((Q.u0 + Q.u1) / 2 : ℚ)
    · exact Or.inl (ihl _ hc.1 u ψ h1 hm h3 h4 h5 hbad)
    · exact Or.inr (ihr _ hc.2 u ψ (le_of_lt (not_le.1 hm)) h2 h3 h4 h5 hbad)
  | splitP l r ihl ihr =>
    intro Q hc u ψ h1 h2 h3 h4 h5 hbad
    simp only [CTree.check, Bool.and_eq_true] at hc
    rw [CTree.unsafeBoxes, boxUnion_append]
    by_cases hm : ψ ≤ ((Q.a + Q.b) / 2 : ℚ)
    · exact Or.inl (ihl _ hc.1 u ψ h1 h2 h3 hm h5 hbad)
    · exact Or.inr (ihr _ hc.2 u ψ h1 h2 (le_of_lt (not_le.1 hm)) h4 h5 hbad)

/-- The cell theorem: a checked tree bounds the bad mass. -/
theorem cap_mass_tree_bound (P : GParams) {sv sx sz : ℝ} (F : P.Facts sv sx sz)
    (T : CTree) (hT : T.check P ⟨0, 1, 0, 4⟩ = true)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Y : Ω → ℝ × ℝ}
    (hY : Measurable Y)
    (hlaw : μ.map Y = ENNReal.ofReal (1 / Real.pi) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi))
    {β : ℝ} (hβ : ((T.areaQ ⟨0, 1, 0, 4⟩ : ℚ) : ℝ) / 3 ≤ β) :
    (μ {ω | BadAt P.al P.mu P.rho sv sx sz (Y ω).1 (Y ω).2}).toReal ≤ β := by
  refine toReal_bad_le_of_boxes_supp μ hY Real.pi_pos hlaw (T.unsafeBoxes ⟨0, 1, 0, 4⟩) ?_ ?_
  · intro ω hω hbad
    obtain ⟨⟨hu0, hu1⟩, hp0, hp1⟩ := hω
    have := T.cover_sound P F ⟨0, 1, 0, 4⟩ hT (Y ω).1 (Y ω).2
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
