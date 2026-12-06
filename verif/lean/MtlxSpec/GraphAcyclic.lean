import MtlxSpec.GraphRankComplete
namespace MtlxSpec
variable {V : Type}

theorem GraphUpstream.transitive (g : List (GNode V)) {a b c : Str}
    (hab : GraphUpstream g a b) (hbc : GraphUpstream g b c) : GraphUpstream g a c := by
  induction hbc with
  | direct hf hp hs => exact GraphUpstream.step hab hf hp hs
  | step _ hf hp hs ih => exact GraphUpstream.step ih hf hp hs

noncomputable def upstreamNames (g : List (GNode V)) (name : Str) : Finset Str := by
  classical
  exact (g.map GNode.name).toFinset.filter (GraphUpstream g name)

noncomputable def upstreamRank (g : List (GNode V)) (name : Str) : Nat :=
  (upstreamNames g name).card

theorem upstreamRank_strict (g : List (GNode V)) (owner dep : Str)
    (edge : GraphUpstream g owner dep) (depDeclared : ∃ nd, findNode g dep = some nd)
    (acyclic : ∀ name, ¬ GraphUpstream g name name) :
    upstreamRank g dep < upstreamRank g owner := by
  classical
  have subset : upstreamNames g dep ⊆ upstreamNames g owner := by
    intro n hn
    simp only [upstreamNames, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, GraphUpstream.transitive g edge hn.2⟩
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset subset).mpr
  refine ⟨dep, ?_, ?_⟩
  · simp only [upstreamNames, Finset.mem_filter, List.mem_toFinset, List.mem_map]
    obtain ⟨nd, hf⟩ := depDeclared
    obtain ⟨hm, hn⟩ := findNode_some hf
    exact ⟨⟨nd, hm, hn⟩, edge⟩
  · simp only [upstreamNames, Finset.mem_filter]
    intro h
    exact acyclic dep h.2

def GraphSourcesBound (g : List (GNode V)) (iface : Str → Option V) : Prop :=
  ∀ nd ∈ g, ∀ p ∈ nd.ins,
    match p.2 with
    | .val _ => True
    | .iface i => ∃ v, iface i = some v
    | .node m _ => ∃ md, findNode g m = some md

theorem upstreamRank_wellRanked (g : List (GNode Val)) (iface : Str → Option Val)
    (hu : UniqueNodeDefinitions g) (bound : GraphSourcesBound g iface)
    (acyclic : ∀ name, ¬ GraphUpstream g name name) : WellRanked g iface (upstreamRank g) := by
  intro nd hnd p hp
  have hb := bound nd hnd p hp
  cases hs : p.2 with
  | val v => trivial
  | iface i => simpa [hs] using hb
  | node dep out =>
    simp only [hs] at hb ⊢
    refine ⟨hb, upstreamRank_strict g nd.name dep ?_ hb acyclic⟩
    exact GraphUpstream.direct (findNode_of_member_unique g hu nd hnd) hp hs

theorem discoverGraphRanking_complete_acyclic (g : List (GNode Val)) (iface : Str → Option Val)
    (hu : UniqueNodeDefinitions g) (bound : GraphSourcesBound g iface)
    (acyclic : ∀ name, ¬ GraphUpstream g name name) :
    (discoverGraphRanking g iface).isSome = true := by
  exact discoverGraphRanking_complete_unique g iface (upstreamRank g)
    (upstreamRank_wellRanked g iface hu bound acyclic) hu
theorem WellRanked.sourcesBound (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (hwf : WellRanked g iface rank) : GraphSourcesBound g iface := by
  intro nd hn p hp
  have h := hwf nd hn p hp
  cases hs : p.2 with
  | val v => trivial
  | iface i => simpa [hs] using h
  | node dep out =>
    simp only [hs] at h ⊢
    exact h.1

/-- With unambiguous names, rejection means a cycle or an unbound source. -/
theorem discoverGraphRanking_iff_acyclic (g : List (GNode Val)) (iface : Str → Option Val)
    (hu : UniqueNodeDefinitions g) :
    (discoverGraphRanking g iface).isSome = true ↔
      GraphSourcesBound g iface ∧ ∀ name, ¬ GraphUpstream g name name := by
  constructor
  · intro h
    cases hd : discoverGraphRanking g iface with
    | none => simp [hd] at h
    | some rank =>
      exact ⟨(discoverGraphRanking_sound g iface rank hd).sourcesBound g iface rank,
        discoverGraphRanking_no_cycle g iface rank hd⟩
  · rintro ⟨bound, acyclic⟩
    exact discoverGraphRanking_complete_acyclic g iface hu bound acyclic

/-- Acyclic, bound graphs also yield an executable dependency-first order. -/
theorem discoverGraphOrder_complete_acyclic (g : List (GNode Val)) (iface : Str → Option Val)
    (hu : UniqueNodeDefinitions g) (bound : GraphSourcesBound g iface)
    (acyclic : ∀ name, ¬ GraphUpstream g name name) :
    (discoverGraphOrder g iface).isSome = true := by
  have h := discoverGraphRanking_complete_acyclic g iface hu bound acyclic
  unfold discoverGraphOrder
  cases hd : discoverGraphRanking g iface <;> simp_all

end MtlxSpec
