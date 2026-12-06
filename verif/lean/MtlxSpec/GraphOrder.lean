import MtlxSpec.Graph

/-!
# Node declaration order and graph evaluation

SPEC: MaterialX.Specification.md L110, L629-658
First-match lookup is invariant under permutation when declarations with the
same name are equal. This allows identical duplicates but rules out shadowing.
No acyclicity or operation-totality assumption is needed for the equivalence.
-/
namespace MtlxSpec
variable {V : Type}

/-- Declarations sharing a name are equal, so first-match lookup is unambiguous. -/
def UniqueNodeDefinitions (g : List (GNode V)) : Prop :=
  ∀ a ∈ g, ∀ b ∈ g, a.name = b.name → a = b

/-- Ordinary unique-name well-formedness implies unambiguous declarations. -/
theorem uniqueNodeDefinitions_of_nodup_names (g : List (GNode V))
    (hn : (g.map GNode.name).Nodup) : UniqueNodeDefinitions g := by
  induction g with
  | nil => simp [UniqueNodeDefinitions]
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    intro a ha b hb hab
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact False.elim (hn.1 (by apply List.mem_map.mpr; exact ⟨b, hb, hab.symm⟩))
    · exact False.elim (hn.1 (by apply List.mem_map.mpr; exact ⟨a, ha, hab⟩))
    · exact ih hn.2 a ha b hb hab

/-- Permuting unambiguous declarations does not change name lookup. -/
theorem findNode_perm_of_unique (g₁ g₂ : List (GNode V))
    (hp : g₁.Perm g₂) (hu : UniqueNodeDefinitions g₁) (name : Str) :
    findNode g₁ name = findNode g₂ name := by
  cases h₁ : findNode g₁ name with
  | none =>
    cases h₂ : findNode g₂ name with
    | none => rfl
    | some b =>
      have hb := findNode_some h₂
      have hn : ∀ x ∈ g₁, ¬ (x.name == name) = true := List.find?_eq_none.mp h₁
      exact False.elim (hn b (hp.mem_iff.mpr hb.1) (by simp [hb.2]))
  | some a =>
    cases h₂ : findNode g₂ name with
    | none =>
      have ha := findNode_some h₁
      have hn : ∀ x ∈ g₂, ¬ (x.name == name) = true := List.find?_eq_none.mp h₂
      exact False.elim (hn a (hp.mem_iff.mp ha.1) (by simp [ha.2]))
    | some b =>
      have ha := findNode_some h₁
      have hb := findNode_some h₂
      have heq : a = b := hu a ha.1 b (hp.mem_iff.mpr hb.1) (ha.2.trans hb.2.symm)
      subst b
      rfl

/-- Permutation preserves a supplied acyclic ranking when names are
unambiguous and therefore all node lookups are stable. -/
theorem WellRanked.perm_of_unique (g₁ g₂ : List (GNode V))
    (iface : Str → Option V) (rank : Str → Nat) (hp : g₁.Perm g₂)
    (hu : UniqueNodeDefinitions g₁) (hwf : WellRanked g₁ iface rank) :
    WellRanked g₂ iface rank := by
  intro nd hnd p hport
  have h := hwf nd (hp.mem_iff.mpr hnd) p hport
  cases hs : p.2 with
  | val v => trivial
  | iface i => simpa [hs] using h
  | node n out =>
    simp only [hs] at h ⊢
    obtain ⟨⟨source, hsource⟩, hrank⟩ := h
    exact ⟨⟨source, (findNode_perm_of_unique g₁ g₂ hp hu n).symm.trans hsource⟩, hrank⟩

/-- Node evaluation is invariant under declaration permutation, at every
fuel bound, for unambiguous names. -/
theorem evalNode_perm_of_unique (sem : Sem V) (g₁ g₂ : List (GNode V))
    (iface : Str → Option V) (hp : g₁.Perm g₂) (hu : UniqueNodeDefinitions g₁)
    (fuel : Nat) (name output : Str) :
    evalNode sem g₁ iface fuel name output = evalNode sem g₂ iface fuel name output := by
  apply evalNode_region_congruent sem sem g₁ g₂ iface (fun _ => True)
    (by intros; exact findNode_perm_of_unique g₁ g₂ hp hu _) (by intros; trivial) (by intros; rfl)
    fuel name trivial output

/-- Ranked graphs with total node operations evaluate to the same value
in either declaration order. Totality is an explicit semantic premise. -/
theorem evalNode_perm_total (sem : Sem V) (g₁ g₂ : List (GNode V))
    (iface : Str → Option V) (rank : Str → Nat) (hp : g₁.Perm g₂)
    (hu : UniqueNodeDefinitions g₁) (hwf : WellRanked g₁ iface rank)
    (hsem : ∀ op args out, ∃ v, sem op args out = some v)
    (name output : Str) (nd : GNode V) (hfind : findNode g₁ name = some nd) :
    ∃ value, evalNode sem g₁ iface (rank name + 1) name output = some value ∧
      evalNode sem g₂ iface (rank name + 1) name output = some value := by
  obtain ⟨value, hv⟩ := evalNode_total sem g₁ iface rank hwf hsem (rank name) name nd
    (le_refl _) hfind output
  exact ⟨value, hv, (evalNode_perm_of_unique sem g₁ g₂ iface hp hu (rank name + 1) name output).symm.trans hv⟩

/-- The same order independence holds for every graph output, including
literal and interface outputs. -/
theorem evalGraphOutput_perm_of_unique (sem : Sem V) (g₁ g₂ : List (GNode V))
    (iface : Str → Option V) (outputs : List (GOutput V))
    (hp : g₁.Perm g₂) (hu : UniqueNodeDefinitions g₁)
    (fuel : Nat) (name : Str) :
    evalGraphOutput sem g₁ iface outputs fuel name = evalGraphOutput sem g₂ iface outputs fuel name := by
  unfold evalGraphOutput
  cases findGraphOutput outputs name with
  | none => rfl
  | some output =>
    cases hs : output.src with
    | val v => simp [evalSource, hs]
    | iface i => simp [evalSource, hs]
    | node n out => simpa [evalSource, hs] using evalNode_perm_of_unique sem g₁ g₂ iface hp hu fuel n out

/-- Denotational order independence is independent of the choice of fuel. -/
theorem DenotesGraphOutput_perm_of_unique (sem : Sem V) (g₁ g₂ : List (GNode V))
    (iface : Str → Option V) (outputs : List (GOutput V))
    (hp : g₁.Perm g₂) (hu : UniqueNodeDefinitions g₁)
    (name : Str) (value : V) :
    DenotesGraphOutput sem g₁ iface outputs name value ↔
      DenotesGraphOutput sem g₂ iface outputs name value := by
  simp only [DenotesGraphOutput]
  constructor <;> rintro ⟨fuel, hv⟩
  · exact ⟨fuel, (evalGraphOutput_perm_of_unique sem g₁ g₂ iface outputs hp hu fuel name).symm.trans hv⟩
  · exact ⟨fuel, (evalGraphOutput_perm_of_unique sem g₁ g₂ iface outputs hp hu fuel name).trans hv⟩

end MtlxSpec
