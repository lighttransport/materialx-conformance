import HairSpec.I0RiccatiInit

/-!
# Comparison on `[4, ∞)`: `0 ≤ ρ ≤ K`

From the initial data `0 ≤ ρ(4) ≤ K(4)` (`hairRicRho_four_bounds`), the strict barrier
inequalities (`hairRicK_strict`, `hairRicDelta_pos`) and Mathlib's
`image_le_of_deriv_right_lt_deriv_boundary'`, the defect `ρ = (A - log I₀)'` of the
three-term asymptote satisfies `0 ≤ ρ(z) ≤ 5/(4z⁵)` for all `z ≥ 4`.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real Set

theorem hairRicRho_le_K {z : ℝ} (hz : 4 ≤ z) : hairRicRho z ≤ hairRicK z := by
  have hcont : ContinuousOn hairRicRho (Icc 4 z) := fun x hx =>
    (hasDerivAt_hairRicRho (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hKcont : ContinuousOn hairRicK (Icc 4 z) := fun x hx =>
    (hasDerivAt_hairRicK (by linarith [hx.1])).continuousAt.continuousWithinAt
  exact image_le_of_deriv_right_lt_deriv_boundary' (f := hairRicRho) (B := hairRicK)
    (f' := fun x => hairRicDelta x - (1 / x + 2 * hairAsym3Deriv x) * hairRicRho x +
      hairRicRho x ^ 2) (B' := hairRicKDeriv) hcont
    (fun x hx => (hasDerivAt_hairRicRho (by linarith [hx.1])).hasDerivWithinAt)
    hairRicRho_four_bounds.2 hKcont
    (fun x hx => (hasDerivAt_hairRicK (by linarith [hx.1])).hasDerivWithinAt)
    (fun x hx hxeq => by
      rw [hxeq]
      exact hairRicK_strict hx.1) ⟨hz, le_rfl⟩

theorem hairRicRho_nonneg {z : ℝ} (hz : 4 ≤ z) : 0 ≤ hairRicRho z := by
  have hcont : ContinuousOn (fun x => -hairRicRho x) (Icc 4 z) := fun x hx =>
    (hasDerivAt_hairRicRho (by linarith [hx.1])).continuousAt.continuousWithinAt.neg
  have h := image_le_of_deriv_right_lt_deriv_boundary' (f := fun x => -hairRicRho x)
    (B := fun _ => (0 : ℝ))
    (f' := fun x => -(hairRicDelta x - (1 / x + 2 * hairAsym3Deriv x) * hairRicRho x +
      hairRicRho x ^ 2)) (B' := fun _ => (0 : ℝ)) hcont
    (fun x hx => (hasDerivAt_hairRicRho (by linarith [hx.1])).neg.hasDerivWithinAt)
    (by simpa using hairRicRho_four_bounds.1) continuousOn_const
    (fun x _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
    (fun x hx hxeq => by
      have h0 : hairRicRho x = 0 := by linarith
      have hxpos : 0 < x := by linarith [hx.1]
      have := hairRicDelta_pos hxpos
      simp only [h0]
      nlinarith) ⟨hz, le_rfl⟩
  simpa using h

/-- Two-sided bound on the defect for `z ≥ 4`. -/
theorem hairRicRho_bounds {z : ℝ} (hz : 4 ≤ z) :
    0 ≤ hairRicRho z ∧ hairRicRho z ≤ 5 / (4 * z ^ 5) :=
  ⟨hairRicRho_nonneg hz, hairRicRho_le_K hz⟩

/-- The residual `R = A - log I₀` of the three-term asymptote. -/
noncomputable def hairRicResid (z : ℝ) : ℝ := hairAsym3 z - Real.log (hairBesselI0 z)

theorem hasDerivAt_hairRicResid' {z : ℝ} (hz : 0 < z) :
    HasDerivAt hairRicResid (hairRicRho z) z :=
  hasDerivAt_hairRicResid hz

theorem hairRicResid_mono : MonotoneOn hairRicResid (Ici 4) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 4)
    (fun x hx => (hasDerivAt_hairRicResid' (by linarith [mem_Ici.1 hx])).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_hairRicResid' (by
      have := interior_subset hx; linarith [mem_Ici.1 this])).hasDerivWithinAt)
    (fun x hx => hairRicRho_nonneg (by
      have := interior_subset hx; exact mem_Ici.1 this))

/-- `R + 5/(16 z⁴)` is antitone on `[4, ∞)`. -/
theorem hairRicResid_add_antitone :
    AntitoneOn (fun z => hairRicResid z + 5 / (16 * z ^ 4)) (Ici 4) := by
  have hd : ∀ {x : ℝ}, 0 < x → HasDerivAt (fun z => hairRicResid z + 5 / (16 * z ^ 4))
      (hairRicRho x - hairRicK x) x := by
    intro x hx
    have h1 := (hasDerivAt_one_div_pow 3 hx.ne').const_mul (5 / 16)
    have h := (hasDerivAt_hairRicResid' hx).add h1
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · unfold hairRicK
      simp only [Nat.cast_ofNat]
      field_simp
      ring
    · exact Filter.Eventually.of_forall fun y => by
        simp only [Pi.add_apply]
        field_simp
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 4)
    (fun x hx => (hd (by linarith [mem_Ici.1 hx])).continuousAt.continuousWithinAt)
    (fun x hx => (hd (by
      have := interior_subset hx; linarith [mem_Ici.1 this])).hasDerivWithinAt)
    (fun x hx => by
      have h4 : 4 ≤ x := mem_Ici.1 (interior_subset hx)
      linarith [hairRicRho_le_K h4])

/-- Increment bound: `R(Z) - R(z) ≤ 5/(16 z⁴) - 5/(16 Z⁴)` for `4 ≤ z ≤ Z`. -/
theorem hairRicResid_increment_le {z Z : ℝ} (hz : 4 ≤ z) (hZ : z ≤ Z) :
    hairRicResid Z - hairRicResid z ≤ 5 / (16 * z ^ 4) - 5 / (16 * Z ^ 4) := by
  have h := hairRicResid_add_antitone (mem_Ici.2 hz) (mem_Ici.2 (hz.trans hZ)) hZ
  simp only at h
  linarith

end HairSpec
