import Mathlib
import MtlxSpec.Extension.CapMassBoxCover
import MtlxSpec.Extension.VndfLaw

/-!
EXT-SUPPORT: EXT-001 — grid counting: the box cover bounds the mass of the *24-bit grid* sampler.

The renderer's uniforms are `(x >> 8)/2²⁴` (`pcg32_f`), so the sample space is
`Fin N × Fin N`, `N = 2²⁴`, with the uniform probability measure — not Lebesgue measure on
`[0,1]²`.  A closed box `[u0,u1] × [a,b]` of the `(u2, ψ)` plane contains at most
`(N·w_u + 1)(N·w_ψ/π + 2)` grid samples (one azimuth index set per branch of
`ψ = |π − 2π i/N|`), so its grid mass is at most `(w_u + 1/N)(w_ψ/π + 2/N)`.

`grid_mass_le_of_boxes` is the discrete analogue of `toReal_bad_le_of_boxes_supp`; the last 64
height rows (excluded from the finite-transfer theorems' bulk) are charged `64/N`.

No `sorry`, no project axiom, no `native_decide`.
-/
set_option linter.constructorNameAsVariable false

namespace MtlxSpec.LobeError

open MeasureTheory Set Finset

attribute [local instance] Classical.propDecidable

/-- Grid size `2²⁴`. -/
def gridN : ℕ := 16777216

/-- Number of grid points of `Fin N` whose position `j/N` lies in `[x, y]`. -/
theorem card_grid_interval (x y : ℝ) :
    (((univ : Finset (Fin gridN)).filter
      (fun j => x ≤ (j.val : ℝ) / gridN ∧ (j.val : ℝ) / gridN ≤ y)).card : ℝ) ≤
      gridN * max 0 (y - x) + 1 := by
  have hN : (0 : ℝ) < gridN := by unfold gridN; norm_num
  set A := (univ : Finset (Fin gridN)).filter
    (fun j => x ≤ (j.val : ℝ) / gridN ∧ (j.val : ℝ) / gridN ≤ y) with hA
  set B := A.image Fin.val with hB
  have hcard : A.card = B.card := (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [hcard]
  by_cases hne : B.Nonempty
  · set lo := B.min' hne
    set hi := B.max' hne
    have hsub : B ⊆ Finset.Icc lo hi := fun k hk =>
      Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩
    have hc : B.card ≤ hi + 1 - lo := by
      have := Finset.card_le_card hsub
      simpa using this
    obtain ⟨jl, hjlA, hjl⟩ := Finset.mem_image.1 (Finset.min'_mem B hne)
    obtain ⟨jh, hjhA, hjh⟩ := Finset.mem_image.1 (Finset.max'_mem B hne)
    have hjl2 := (Finset.mem_filter.1 hjlA).2
    have hjh2 := (Finset.mem_filter.1 hjhA).2
    have hle : lo ≤ hi := Finset.min'_le_max' B hne
    have h1 : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) - lo + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : (hi : ℝ) - lo ≤ gridN * max 0 (y - x) := by
      have e1 : (hi : ℝ) = (jh.val : ℝ) := by
        have : hi = jh.val := hjh.symm
        exact_mod_cast this
      have e2 : (lo : ℝ) = (jl.val : ℝ) := by
        have : lo = jl.val := hjl.symm
        exact_mod_cast this
      have : (jh.val : ℝ) / gridN - (jl.val : ℝ) / gridN ≤ y - x := by linarith [hjl2.1, hjh2.2]
      have h3 : (jh.val : ℝ) - jl.val ≤ gridN * (y - x) := by
        have := mul_le_mul_of_nonneg_left this hN.le
        field_simp at this
        linarith
      rw [e1, e2]
      exact h3.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hN.le)
    calc (B.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ _ := by rw [h1]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp
    have : (0 : ℝ) ≤ gridN * max 0 (y - x) := mul_nonneg hN.le (le_max_left _ _)
    linarith


/-- Grid points whose reflected azimuth `ψ = |π − 2π i/N|` lies in `[a, b]`. -/
theorem card_grid_psi (a b : ℝ) :
    (((univ : Finset (Fin gridN)).filter
      (fun i => a ≤ psiOf ((i.val : ℝ) / gridN) ∧ psiOf ((i.val : ℝ) / gridN) ≤ b)).card : ℝ) ≤
      gridN * max 0 (b - a) / Real.pi + 2 := by
  have hπ := Real.pi_pos
  set a' := max a 0 with ha'
  have hsub : (univ : Finset (Fin gridN)).filter
      (fun i => a ≤ psiOf ((i.val : ℝ) / gridN) ∧ psiOf ((i.val : ℝ) / gridN) ≤ b) ⊆
      (univ.filter (fun i : Fin gridN => (Real.pi - b) / (2 * Real.pi) ≤ (i.val : ℝ) / gridN ∧
          (i.val : ℝ) / gridN ≤ (Real.pi - a') / (2 * Real.pi))) ∪
      (univ.filter (fun i : Fin gridN => (Real.pi + a') / (2 * Real.pi) ≤ (i.val : ℝ) / gridN ∧
          (i.val : ℝ) / gridN ≤ (Real.pi + b) / (2 * Real.pi))) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨h1, h2⟩ := hi
    have h0 : 0 ≤ psiOf ((i.val : ℝ) / gridN) := abs_nonneg _
    have h1' : a' ≤ psiOf ((i.val : ℝ) / gridN) := max_le h1 h0
    unfold psiOf at h1' h2
    set u : ℝ := (i.val : ℝ) / gridN
    rcases le_total 0 (Real.pi - 2 * Real.pi * u) with hs | hs
    · left
      rw [abs_of_nonneg hs] at h1' h2
      constructor
      · rw [div_le_iff₀ (by positivity)]; nlinarith
      · rw [le_div_iff₀ (by positivity)]; nlinarith
    · right
      rw [abs_of_nonpos hs] at h1' h2
      constructor
      · rw [div_le_iff₀ (by positivity)]; nlinarith
      · rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc := Finset.card_le_card hsub
  have hc2 := (Finset.card_union_le _ _).trans' hc
  have e1 := card_grid_interval ((Real.pi - b) / (2 * Real.pi)) ((Real.pi - a') / (2 * Real.pi))
  have e2 := card_grid_interval ((Real.pi + a') / (2 * Real.pi)) ((Real.pi + b) / (2 * Real.pi))
  have w1 : (Real.pi - a') / (2 * Real.pi) - (Real.pi - b) / (2 * Real.pi) = (b - a') / (2 * Real.pi) := by
    field_simp; ring
  have w2 : (Real.pi + b) / (2 * Real.pi) - (Real.pi + a') / (2 * Real.pi) = (b - a') / (2 * Real.pi) := by
    field_simp; ring
  rw [w1] at e1; rw [w2] at e2
  have hmax : max 0 ((b - a') / (2 * Real.pi)) = max 0 (b - a') / (2 * Real.pi) := by
    rcases le_total 0 (b - a') with h | h
    · rw [max_eq_right (div_nonneg h (by positivity)), max_eq_right h]
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h (by positivity)), max_eq_left h]; simp
  rw [hmax] at e1 e2
  have hle : max 0 (b - a') ≤ max 0 (b - a) := max_le_max le_rfl (by
    have : a ≤ a' := le_max_left _ _
    linarith)
  have hN : (0 : ℝ) < gridN := by unfold gridN; norm_num
  have hm : (gridN : ℝ) * (max 0 (b - a') / (2 * Real.pi)) ≤ gridN * max 0 (b - a) / (2 * Real.pi) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hN.le) (by positivity)
  have : gridN * max 0 (b - a) / Real.pi = 2 * (gridN * max 0 (b - a) / (2 * Real.pi)) := by
    field_simp
  rw [this]
  have hc4 := (Nat.cast_le (α := ℝ)).2 hc2
  push_cast at hc4
  linarith


/-- The grid sample space: `(azimuth index i, height index j)`. -/
abbrev GridΩ := Fin gridN × Fin gridN

/-- Sampling coordinates `(u2, ψ)` of a grid sample. -/
noncomputable def gridY (p : GridΩ) : ℝ × ℝ :=
  ((p.2.val : ℝ) / gridN, psiOf ((p.1.val : ℝ) / gridN))

/-- Uniform probability measure on the grid. -/
noncomputable def gridMeasure : Measure GridΩ :=
  (((gridN * gridN : ℕ) : ENNReal))⁻¹ • Measure.count

instance : IsProbabilityMeasure gridMeasure := by
  refine ⟨?_⟩
  unfold gridMeasure
  rw [Measure.smul_apply, Measure.count_apply_finite _ (Set.toFinite _)]
  simp only [Set.toFinite_toFinset, Set.toFinset_univ, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul]
  have h0 : ((gridN * gridN : ℕ) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.2 (by unfold gridN; norm_num)
  exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)

theorem gridMeasure_apply (S : Set GridΩ) :
    (gridMeasure S).toReal = (S.toFinite.toFinset.card : ℝ) / ((gridN : ℝ) * gridN) := by
  unfold gridMeasure
  rw [Measure.smul_apply, Measure.count_apply_finite _ S.toFinite, smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    inv_mul_eq_div, Nat.cast_mul]

/-- Mass bound of one box on the grid. -/
noncomputable def gridBoxMass (b : Box) : ℝ :=
  (max 0 (b.u1 - b.u0) + 1 / gridN) * (max 0 (b.p1 - b.p0) / Real.pi + 2 / gridN)

theorem card_grid_box (b : Box) :
    (((univ : Finset GridΩ).filter (fun p => gridY p ∈ b.set)).card : ℝ) ≤
      (gridN : ℝ) * gridN * gridBoxMass b := by
  have hN : (0 : ℝ) < gridN := by unfold gridN; norm_num
  have hfilt : (univ : Finset GridΩ).filter (fun p => gridY p ∈ b.set) =
      ((univ : Finset (Fin gridN)).filter (fun i => b.p0 ≤ psiOf ((i.val : ℝ) / gridN) ∧
          psiOf ((i.val : ℝ) / gridN) ≤ b.p1)) ×ˢ
      ((univ : Finset (Fin gridN)).filter (fun j => b.u0 ≤ (j.val : ℝ) / gridN ∧
          (j.val : ℝ) / gridN ≤ b.u1)) := by
    ext ⟨i, j⟩
    simp [gridY, Box.set, Set.mem_Icc, and_comm, and_left_comm, and_assoc]
  rw [hfilt, Finset.card_product, Nat.cast_mul]
  have h1 := card_grid_psi b.p0 b.p1
  have h2 := card_grid_interval b.u0 b.u1
  unfold gridBoxMass
  have hu : (gridN : ℝ) * gridN * ((max 0 (b.u1 - b.u0) + 1 / gridN) *
      (max 0 (b.p1 - b.p0) / Real.pi + 2 / gridN)) =
      (gridN * max 0 (b.u1 - b.u0) + 1) * (gridN * max 0 (b.p1 - b.p0) / Real.pi + 2) := by
    field_simp
  rw [hu, mul_comm]
  exact mul_le_mul h2 h1 (Nat.cast_nonneg _) (by positivity)


theorem card_grid_boxes (bs : List Box) :
    (((univ : Finset GridΩ).filter (fun p => ∃ b ∈ bs, gridY p ∈ b.set)).card : ℝ) ≤
      (bs.map (fun b => (gridN : ℝ) * gridN * gridBoxMass b)).sum := by
  induction bs with
  | nil => simp
  | cons b0 t ih =>
    have hsub : (univ : Finset GridΩ).filter (fun p => ∃ b ∈ (b0 :: t), gridY p ∈ b.set) ⊆
        (univ.filter (fun p => gridY p ∈ b0.set)) ∪
          (univ.filter (fun p => ∃ b ∈ t, gridY p ∈ b.set)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, Finset.mem_union] at hp ⊢
      obtain ⟨b, hb, hpb⟩ := hp
      rcases hb with rfl | hb
      · exact Or.inl hpb
      · exact Or.inr ⟨b, hb, hpb⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (univ.filter (fun p : GridΩ => gridY p ∈ b0.set))
      (univ.filter (fun p : GridΩ => ∃ b ∈ t, gridY p ∈ b.set))
    have h3 := (Nat.cast_le (α := ℝ)).2 (h1.trans h2)
    push_cast at h3
    simp only [List.map_cons, List.sum_cons]
    linarith [card_grid_box b0]

/-- The last 64 height rows (excluded from the finite transfer theorems' bulk). -/
theorem card_grid_top :
    (((univ : Finset GridΩ).filter (fun p => gridN ≤ p.2.val + 64)).card : ℝ) ≤
      (gridN : ℝ) * 64 := by
  have hfilt : (univ : Finset GridΩ).filter (fun p => gridN ≤ p.2.val + 64) =
      (univ : Finset (Fin gridN)) ×ˢ ((univ : Finset (Fin gridN)).filter
        (fun j => gridN ≤ j.val + 64)) := by
    ext ⟨i, j⟩; simp
  rw [hfilt, Finset.card_product]
  have hj : ((univ : Finset (Fin gridN)).filter (fun j => gridN ≤ j.val + 64)).card ≤ 64 := by
    have : ((univ : Finset (Fin gridN)).filter (fun j => gridN ≤ j.val + 64)).image Fin.val ⊆
        Finset.Ico (gridN - 64) gridN := by
      intro k hk
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      have := j.isLt
      simp only [Finset.mem_Ico]; omega
    have h := Finset.card_le_card this
    rw [Finset.card_image_of_injective _ Fin.val_injective] at h
    simpa [gridN] using h
  have : (Finset.univ : Finset (Fin gridN)).card = gridN := by simp
  rw [this]
  push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)

/-- **Grid mass bound.** If every bad sample is in the last 64 rows or has its ideal point in
the box union, its grid mass is at most `Σ gridBoxMass + 64/N`. -/
theorem grid_mass_le_of_boxes (bs : List Box) (Bad : Set GridΩ)
    (hcov : ∀ p ∈ Bad, gridN ≤ p.2.val + 64 ∨ gridY p ∈ boxUnion bs) :
    (gridMeasure Bad).toReal ≤ (bs.map gridBoxMass).sum + 64 / gridN := by
  have hN : (0 : ℝ) < gridN := by unfold gridN; norm_num
  rw [gridMeasure_apply]
  have hsub : Bad.toFinite.toFinset ⊆
      (univ.filter (fun p : GridΩ => gridN ≤ p.2.val + 64)) ∪
      (univ.filter (fun p : GridΩ => ∃ b ∈ bs, gridY p ∈ b.set)) := by
    intro p hp
    simp only [Set.Finite.mem_toFinset] at hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hcov p hp with h | h
    · exact Or.inl h
    · right
      simp only [boxUnion, Set.mem_iUnion] at h
      obtain ⟨b, hb, hpb⟩ := h
      exact ⟨b, hb, hpb⟩
  have h1 := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  push_cast at h1
  have h2 := card_grid_top
  have h3 := card_grid_boxes bs
  have hsum : (bs.map (fun b => (gridN : ℝ) * gridN * gridBoxMass b)).sum =
      (gridN : ℝ) * gridN * (bs.map gridBoxMass).sum := by
    exact List.sum_map_mul_left _ _ _
  rw [hsum] at h3
  rw [div_le_iff₀ (by positivity)]
  have : ((bs.map gridBoxMass).sum + 64 / gridN) * ((gridN : ℝ) * gridN) =
      (gridN : ℝ) * gridN * (bs.map gridBoxMass).sum + (gridN : ℝ) * 64 := by
    field_simp
  rw [this]
  linarith

end MtlxSpec.LobeError
