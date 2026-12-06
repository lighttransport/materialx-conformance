import Mathlib
import MtlxSpec.Extension.GridCount
import MtlxSpec.Extension.CapMassTree

/-!
EXT-SUPPORT: EXT-001 — rational grid mass of a bisection tree.

`CTree.gridMassQ T Q` is a `ℚ` upper bound (using `π ≥ 3`) of the grid mass
`Σ gridBoxMass` of the unsafe leaves of `T`; it is the quantity a kernel-checked tree
certificate adds to the bulk-row charge `64/N` (`grid_mass_le_of_boxes`).

No `sorry`, no project axiom, no `native_decide`.
-/
set_option linter.constructorNameAsVariable false

namespace MtlxSpec.LobeError

/-- Rational bound of `gridBoxMass` of one leaf box (`π ≥ 3`). -/
def leafGridMassQ (Q : QBox) : ℚ :=
  (max 0 (Q.u1 - Q.u0) + 1 / 16777216) * (max 0 (Q.b - Q.a) / 3 + 2 / 16777216)

def CTree.gridMassQ : CTree → QBox → ℚ
  | .safe _ _, _ => 0
  | .bad, Q => leafGridMassQ Q
  | .splitU l r, Q => l.gridMassQ Q.lowU + r.gridMassQ Q.highU
  | .splitP l r, Q => l.gridMassQ Q.lowP + r.gridMassQ Q.highP

theorem leaf_gridBoxMass_le (Q : QBox) :
    gridBoxMass Q.toBox ≤ ((leafGridMassQ Q : ℚ) : ℝ) := by
  unfold gridBoxMass leafGridMassQ QBox.toBox
  push_cast
  have hN : (1 : ℝ) / gridN = 1 / 16777216 := by unfold gridN; norm_num
  have hN2 : (2 : ℝ) / gridN = 2 / 16777216 := by unfold gridN; norm_num
  rw [hN, hN2]
  have hπ : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hw : max 0 ((Q.b : ℝ) - Q.a) / Real.pi ≤ max 0 ((Q.b : ℝ) - Q.a) / 3 :=
    div_le_div_of_nonneg_left (le_max_left _ _) (by norm_num) hπ
  have h0 : (0 : ℝ) ≤ max 0 ((Q.u1 : ℝ) - Q.u0) + 1 / 16777216 := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem CTree.gridMass_unsafe (T : CTree) : ∀ Q : QBox,
    ((T.unsafeBoxes Q).map gridBoxMass).sum ≤ ((T.gridMassQ Q : ℚ) : ℝ) := by
  induction T with
  | safe rh rl => intro Q; simp [CTree.unsafeBoxes, CTree.gridMassQ]
  | bad => intro Q; simpa [CTree.unsafeBoxes, CTree.gridMassQ] using leaf_gridBoxMass_le Q
  | splitU l r ihl ihr =>
    intro Q
    simp only [CTree.unsafeBoxes, CTree.gridMassQ, List.map_append, List.sum_append]
    push_cast
    linarith [ihl Q.lowU, ihr Q.highU]
  | splitP l r ihl ihr =>
    intro Q
    simp only [CTree.unsafeBoxes, CTree.gridMassQ, List.map_append, List.sum_append]
    push_cast
    linarith [ihl Q.lowP, ihr Q.highP]

/-- Grid mass of a tree's unsafe leaves plus the last 64 rows. -/
theorem grid_mass_le_of_tree (T : CTree) (Bad : Set GridΩ)
    (hcov : ∀ p ∈ Bad, gridN ≤ p.2.val + 64 ∨ gridY p ∈ boxUnion (T.unsafeBoxes ⟨0, 1, 0, 4⟩)) :
    (gridMeasure Bad).toReal ≤ ((T.gridMassQ ⟨0, 1, 0, 4⟩ : ℚ) : ℝ) + 64 / gridN :=
  (grid_mass_le_of_boxes _ Bad hcov).trans
    (by linarith [T.gridMass_unsafe ⟨0, 1, 0, 4⟩])

end MtlxSpec.LobeError
