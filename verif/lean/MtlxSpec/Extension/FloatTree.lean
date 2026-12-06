import Mathlib
import MtlxSpec.Extension.VndfFloatLeaf
import MtlxSpec.Extension.GridTree

/-!
EXT-SUPPORT: EXT-001 — float-level bisection trees and the float bad-set mass bound.

`CTreeF` is `CTree` with float-transfer witnesses on safe leaves (`SafeF`).  `check` is a pure-`ℚ`
`Bool` for the kernel.  `CTreeF.cover` says every point of the root box is either in an
unsafe leaf or in a `SafeF` leaf; with `float_good_of_safeF` this gives
`floatBad_mass_le`: the grid mass of the binary32 samples whose cosine is `< ρ` (or whose row
is outside the bulk) is at most `gridMassQ + 64/N`.

No `sorry`, no project axiom, no `native_decide`.
-/
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 4000000

namespace MtlxSpec.LobeError

open MeasureTheory Set MtlxSpec.Certified Binary32

inductive CTreeF
  | safe (rh rl eE sL : ℚ)
  | bad
  | splitU (l r : CTreeF)
  | splitP (l r : CTreeF)

def CTreeF.toCTree : CTreeF → CTree
  | .safe rh rl _ _ => .safe rh rl
  | .bad => .bad
  | .splitU l r => .splitU l.toCTree r.toCTree
  | .splitP l r => .splitP l.toCTree r.toCTree

def CTreeF.check (P : GParams) : CTreeF → QBox → Bool
  | .safe rh rl eE sL, Q => decide (SafeF P (Q.gbox rh rl) ⟨eE, sL⟩)
  | .bad, _ => true
  | .splitU l r, Q => l.check P Q.lowU && r.check P Q.highU
  | .splitP l r, Q => l.check P Q.lowP && r.check P Q.highP

theorem CTreeF.cover (P : GParams) (T : CTreeF) : ∀ Q : QBox, T.check P Q = true →
    ∀ v ψ : ℝ, (Q.u0 : ℝ) ≤ v → v ≤ Q.u1 → (Q.a : ℝ) ≤ ψ → ψ ≤ Q.b →
      (v, ψ) ∈ boxUnion (T.toCTree.unsafeBoxes Q) ∨
      ∃ (Q' : QBox) (rh rl eE sL : ℚ), SafeF P (Q'.gbox rh rl) ⟨eE, sL⟩ ∧
        (Q'.u0 : ℝ) ≤ v ∧ v ≤ Q'.u1 ∧ (Q'.a : ℝ) ≤ ψ ∧ ψ ≤ Q'.b := by
  induction T with
  | safe rh rl eE sL =>
    intro Q hc v ψ h1 h2 h3 h4
    right
    simp only [CTreeF.check, decide_eq_true_eq] at hc
    exact ⟨Q, rh, rl, eE, sL, hc, h1, h2, h3, h4⟩
  | bad =>
    intro Q _ v ψ h1 h2 h3 h4
    left
    simp [CTreeF.toCTree, CTree.unsafeBoxes, boxUnion, QBox.toBox, Box.set]
    tauto
  | splitU l r ihl ihr =>
    intro Q hc v ψ h1 h2 h3 h4
    simp only [CTreeF.check, Bool.and_eq_true] at hc
    simp only [CTreeF.toCTree, CTree.unsafeBoxes, boxUnion_append, Set.mem_union]
    by_cases hm : v ≤ ((Q.u0 + Q.u1) / 2 : ℚ)
    · rcases ihl _ hc.1 v ψ h1 hm h3 h4 with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases ihr _ hc.2 v ψ (le_of_lt (not_le.1 hm)) h2 h3 h4 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | splitP l r ihl ihr =>
    intro Q hc v ψ h1 h2 h3 h4
    simp only [CTreeF.check, Bool.and_eq_true] at hc
    simp only [CTreeF.toCTree, CTree.unsafeBoxes, boxUnion_append, Set.mem_union]
    by_cases hm : ψ ≤ ((Q.a + Q.b) / 2 : ℚ)
    · rcases ihl _ hc.1 v ψ h1 h2 h3 hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases ihr _ hc.2 v ψ h1 h2 (le_of_lt (not_le.1 hm)) h4 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h


theorem value_uniform_grid (j : Fin gridN) :
    (((value (uniform24Bits j.val) : ℚ)) : ℝ) = (j.val : ℝ) / gridN := by
  rw [(uniform24Bits_spec j.val).2, Nat.mod_eq_of_lt (by simpa [gridN] using j.isLt)]
  push_cast
  unfold gridN; norm_num

/-- Everything `float_good_of_safeF` needs about one float cell, bundled. -/
structure FloatCellData where
  ax : Bits
  ay : Bits
  view : BitVec3
  out : StretchedViewCertificate
  h : certifyStretchedView ax ay view = some out
  hax : value ax ≤ 1
  hay : value ay ≤ 1
  haeq : value ax = value ay
  hvy : value view.y = 0
  hwx : 0 ≤ value view.x
  hwz : 0 < value view.z
  P : GParams
  hrho : P.rho = 1 / 1000
  hPal : P.al = value ax
  hPmu : P.mu = value view.z
  hPsvh : P.svh = value view.x
  hF : P.Facts (value view.x : ℝ) (sxG (value ax) (value view.x) (value view.z))
    (szG (value ax) (value view.x) (value view.z))

/-- A binary32 grid sample is *float-good*: in the bulk rows and `half_f · view ≥ ρ = 1/1000`. -/
def floatGood (D : FloatCellData) (p : GridΩ) : Prop :=
  p.2.val + 64 ≤ gridN ∧
    (((1 / 1000 : ℚ)) : ℝ) ≤
      (verifiedVndfHalfF32 D.ax D.ay D.view (uniform24Bits p.1.val) (uniform24Bits p.2.val)).realVector 0 *
          (value D.view.x : ℝ) +
        (verifiedVndfHalfF32 D.ax D.ay D.view (uniform24Bits p.1.val) (uniform24Bits p.2.val)).realVector 2 *
          (value D.view.z : ℝ)

/-- Grid mass of the float-bad samples of a cell, from a checked float tree. -/
theorem floatBad_mass_le (D : FloatCellData) (T : CTreeF)
    (hT : T.check D.P ⟨0, 1, 0, 4⟩ = true) :
    (gridMeasure {p | ¬ floatGood D p}).toReal ≤
      ((T.toCTree.gridMassQ ⟨0, 1, 0, 4⟩ : ℚ) : ℝ) + 64 / gridN := by
  refine grid_mass_le_of_tree T.toCTree _ ?_
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  by_cases hbulk : p.2.val + 64 ≤ gridN
  · right
    by_contra hnot
    apply hp
    refine ⟨hbulk, ?_⟩
    obtain ⟨i, j⟩ := p
    have hv := value_uniform_grid j
    have hi := value_uniform_grid i
    have hv0 : (0 : ℝ) ≤ (j.val : ℝ) / gridN := by positivity
    have hv1 : (j.val : ℝ) / gridN ≤ 1 := by
      rw [div_le_one (by unfold gridN; norm_num)]
      exact_mod_cast j.isLt.le
    have hu0 : (0 : ℝ) ≤ (i.val : ℝ) / gridN := by positivity
    have hu1 : (i.val : ℝ) / gridN ≤ 1 := by
      rw [div_le_one (by unfold gridN; norm_num)]
      exact_mod_cast i.isLt.le
    have hψ0 : (0 : ℝ) ≤ psiOf ((i.val : ℝ) / gridN) := abs_nonneg _
    have hψ4 : psiOf ((i.val : ℝ) / gridN) ≤ 4 :=
      (psiOf_le_pi _ hu0 hu1).trans Real.pi_le_four
    rcases T.cover D.P ⟨0, 1, 0, 4⟩ hT ((j.val : ℝ) / gridN) (psiOf ((i.val : ℝ) / gridN))
      (by simpa using hv0) (by simpa using hv1) (by simpa using hψ0) (by simpa using hψ4) with h | h
    · exact absurd h hnot
    · obtain ⟨Q', rh, rl, eE, sL, hS, h1, h2, h3, h4⟩ := h
      have := float_good_of_safeF D.P (Q'.gbox rh rl) ⟨eE, sL⟩ hS D.ax D.ay D.view D.out D.h
        D.hax D.hay D.haeq D.hvy D.hwx D.hwz D.hPal D.hPmu D.hPsvh D.hF i.val j.val
        (by simpa [gridN] using i.isLt) (by simpa [gridN] using j.isLt)
        (by simpa [gridN] using hbulk)
        (by rw [hv]; exact h1) (by rw [hv]; exact h2) (by rw [hi]; exact h3) (by rw [hi]; exact h4)
      rw [D.hrho] at this
      exact this
  · left
    omega

end MtlxSpec.LobeError
