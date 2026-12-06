import MtlxSpec.AlbedoLookupIndices

namespace MtlxSpec.AlbedoTableLookup

/-- SPEC: LightRT cert_albedo_upper initializes up=0 and takes successive maxima.
Exact rational entries model finite promoted binary32 values. -/
def maxEntries : List Rat → Rat
  | [] => 0
  | x :: xs => max x (maxEntries xs)

theorem maxEntries_nonneg (xs : List Rat) : 0 ≤ maxEntries xs := by
  induction xs with
  | nil => simp [maxEntries]
  | cons x xs ih => exact ih.trans (le_max_right _ _)

theorem maxEntries_le_one (xs : List Rat) (h : ∀ x ∈ xs, x ≤ 1) :
    maxEntries xs ≤ 1 := by
  induction xs with
  | nil => norm_num [maxEntries]
  | cons x xs ih =>
    exact max_le (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem le_maxEntries (xs : List Rat) (x : Rat) (hx : x ∈ xs) : x ≤ maxEntries xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he | he
    · subst x; exact le_max_left _ _
    · exact (ih he).trans (le_max_right _ _)

theorem maxEntries_le (xs : List Rat) (b : Rat) (hb : 0 ≤ b)
    (hx : ∀ x ∈ xs, x ≤ b) : maxEntries xs ≤ b := by
  induction xs with
  | nil => exact hb
  | cons x xs ih =>
    exact max_le (hx x List.mem_cons_self)
      (ih (fun y hy => hx y (List.mem_cons_of_mem x hy)))

/-- Nonnegative entries make the initial zero harmless. -/
theorem maxEntries_eq_sup (xs : List Rat) (h : xs.toFinset.Nonempty)
    (h0 : ∀ x ∈ xs, 0 ≤ x) :
    maxEntries xs = xs.toFinset.sup' h id := by
  apply le_antisymm
  · obtain ⟨x,hx⟩ := h
    apply maxEntries_le
    · exact (h0 x (List.mem_toFinset.mp hx)).trans (Finset.le_sup' id hx)
    · intro y hy
      exact Finset.le_sup' id (List.mem_toFinset.mpr hy)
  · exact Finset.sup'_le _ _ (fun x hx => le_maxEntries xs x (List.mem_toFinset.mp hx))

end MtlxSpec.AlbedoTableLookup
