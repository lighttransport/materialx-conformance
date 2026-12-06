import MtlxSpec.GraphRankCheck
namespace MtlxSpec
variable {V : Type}
def rankStep (prev : List (Str × Nat)) (nd : GNode V) : Nat :=
 nd.ins.foldl (fun rank p => match p.2 with | .node dep _ => max rank ((prev.lookup dep).getD 0 + 1) | _ => rank) 0

theorem rank_lookup (g : List (GNode V)) (prev : List (Str × Nat)) (name : Str) :
    (graphRankPass g prev).lookup name = (findNode g name).map (rankStep prev) := by
  induction g with
  | nil => rfl
  | cons a as ih =>
    by_cases h : name = a.name
    · subst name
      simp [graphRankPass, findNode, rankStep]
      rfl
    · have hn : a.name ≠ name := Ne.symm h
      simp only [graphRankPass, List.map_cons, List.lookup_cons, findNode, List.find?_cons]
      simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hn]
      simpa [graphRankPass, findNode] using ih
def edgeRank (prev : List (Str × Nat)) (src : Src V) : Nat :=
  match src with | .node dep _ => (prev.lookup dep).getD 0 + 1 | _ => 0

theorem fold_rank_le (xs : List (Str × Src V)) (prev : List (Str × Nat)) (b init : Nat)
    (hinit : init ≤ b) (h : ∀ p ∈ xs, edgeRank prev p.2 ≤ b) :
    xs.foldl (fun rank p => max rank (edgeRank prev p.2)) init ≤ b := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons p ps ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, h p (by simp)⟩
    · intro q hq
      exact h q (by simp [hq])

theorem rankStep_bound (prev : List (Str × Nat)) (nd : GNode V) (b : Nat)
    (h : ∀ p ∈ nd.ins, edgeRank prev p.2 ≤ b) : rankStep prev nd ≤ b := by
  unfold rankStep
  have heq : ∀ (a : Nat) (p : Str × Src V), (match p.2 with | Src.node dep _ => max a ((prev.lookup dep).getD 0 + 1) | _ => a) = max a (edgeRank prev p.2) := by
    intro a p
    cases p.2 <;> simp [edgeRank]
  simp_rw [heq]
  exact fold_rank_le nd.ins prev b 0 (Nat.zero_le _) h

def rankAt (g : List (GNode V)) (k : Nat) (name : Str) : Nat :=
  ((graphRankPasses g k).lookup name).getD 0

theorem rankAt_le (g : List (GNode V)) (iface : Str → Option V) (rank : Str → Nat)
    (hwf : WellRanked g iface rank) (k : Nat) (name : Str) : rankAt g k name ≤ rank name := by
  induction k generalizing name with
  | zero => simp [rankAt, graphRankPasses]
  | succ k ih =>
    unfold rankAt graphRankPasses
    rw [rank_lookup]
    cases hf : findNode g name with
    | none => simp
    | some nd =>
      simp only [Option.map_some, Option.getD_some]
      have ⟨hmem, hname⟩ := findNode_some hf
      apply rankStep_bound
      intro p hp
      have hsource := hwf nd hmem p hp
      cases hs : p.2 with
      | val v => simp [edgeRank]
      | iface i => simp [edgeRank]
      | node dep port =>
        simp only [hs] at hsource
        rw [hname] at hsource
        simp only [edgeRank]
        have hb := ih dep
        unfold rankAt at hb
        omega

theorem fold_rank_congr (xs : List (Str × Src V)) (p q : List (Str × Nat)) (init : Nat)
    (h : ∀ e ∈ xs, edgeRank p e.2 = edgeRank q e.2) :
    xs.foldl (fun rank e => max rank (edgeRank p e.2)) init =
      xs.foldl (fun rank e => max rank (edgeRank q e.2)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [h e (by simp)]
    exact ih _ (by intro a ha; exact h a (by simp [ha]))

theorem rankStep_congr (p q : List (Str × Nat)) (nd : GNode V)
    (h : ∀ e ∈ nd.ins, edgeRank p e.2 = edgeRank q e.2) : rankStep p nd = rankStep q nd := by
  unfold rankStep
  have heq (v : List (Str × Nat)) : ∀ (a : Nat) (e : Str × Src V),
      (match e.2 with | Src.node dep _ => max a ((v.lookup dep).getD 0 + 1) | _ => a) =
        max a (edgeRank v e.2) := by
    intro a e
    cases e.2 <;> simp [edgeRank]
  simp_rw [heq]
  exact fold_rank_congr nd.ins p q 0 h

theorem rankAt_stable (g : List (GNode V)) (iface : Str → Option V) (rank : Str → Nat)
    (hwf : WellRanked g iface rank) (k : Nat) (name : Str) (hk : rank name < k) :
    rankAt g (k + 1) name = rankAt g k name := by
  induction k generalizing name with
  | zero => omega
  | succ k ih =>
    simp only [rankAt, graphRankPasses, rank_lookup]
    cases hf : findNode g name with
    | none => simp
    | some nd =>
      simp only [Option.map_some, Option.getD_some]
      have ⟨hmem, hname⟩ := findNode_some hf
      apply rankStep_congr
      intro p hp
      have hsource := hwf nd hmem p hp
      cases hs : p.2 with
      | val v => simp [edgeRank]
      | iface i => simp [edgeRank]
      | node dep port =>
        simp only [hs] at hsource
        rw [hname] at hsource
        have hd : rank dep < k := by omega
        have hh := ih dep hd
        unfold rankAt at hh
        simp only [graphRankPasses] at hh
        simp only [edgeRank]
        omega

theorem fold_rank_ge_init (xs : List (Str × Src V)) (p : List (Str × Nat)) (init : Nat) :
    init ≤ xs.foldl (fun rank e => max rank (edgeRank p e.2)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem fold_rank_ge_member (xs : List (Str × Src V)) (p : List (Str × Nat))
    (init : Nat) (e : Str × Src V) (he : e ∈ xs) :
    edgeRank p e.2 ≤ xs.foldl (fun rank e => max rank (edgeRank p e.2)) init := by
  induction xs generalizing init with
  | nil => simp at he
  | cons a rest ih =>
    simp only [List.mem_cons] at he
    simp only [List.foldl_cons]
    cases he with
    | inl he =>
      subst e
      exact Nat.le_trans (Nat.le_max_right _ _) (fold_rank_ge_init rest p _)
    | inr he => exact ih _ he

theorem rankStep_ge_edge (p : List (Str × Nat)) (nd : GNode V) (e : Str × Src V)
    (he : e ∈ nd.ins) : edgeRank p e.2 ≤ rankStep p nd := by
  unfold rankStep
  have heq : ∀ (a : Nat) (p1 : Str × Src V),
      (match p1.2 with | Src.node dep _ => max a ((p.lookup dep).getD 0 + 1) | _ => a) =
        max a (edgeRank p p1.2) := by
    intro a p1
    cases p1.2 <;> simp [edgeRank]
  simp_rw [heq]
  exact fold_rank_ge_member nd.ins p 0 e he

theorem rankAt_next_ge_edge (g : List (GNode V)) (k : Nat) (nd : GNode V)
    (hfind : findNode g nd.name = some nd) (p : Str × Src V) (hp : p ∈ nd.ins) :
    edgeRank (graphRankPasses g k) p.2 ≤ rankAt g (k+1) nd.name := by
  unfold rankAt
  simp only [graphRankPasses, rank_lookup, hfind, Option.map_some, Option.getD_some]
  exact rankStep_ge_edge _ nd p hp

theorem discover_complete_bounded (g : List (GNode V)) (iface : Str → Option V) (rank : Str → Nat)
    (hwf : WellRanked g iface rank)
    (hfirst : ∀ nd ∈ g, findNode g nd.name = some nd)
    (hbound : ∀ nd ∈ g, rank nd.name ≤ g.length) :
    (discoverGraphRanking g iface).isSome = true := by
  let k := g.length + 1
  let candidate := rankAt g k
  have hvalid : WellRanked g iface candidate := by
    intro nd hnd p hp
    have original := hwf nd hnd p hp
    cases hs : p.2 with
    | val v => trivial
    | iface i => simpa [hs] using original
    | node dep port =>
      simp only [hs] at original ⊢
      refine ⟨original.1, ?_⟩
      have hlt : rank nd.name < k := by dsimp [k]; have := hbound nd hnd; omega
      have hstable := rankAt_stable g iface rank hwf k nd.name hlt
      have he := rankAt_next_ge_edge g k nd (hfirst nd hnd) p hp
      simp only [hs, edgeRank] at he
      dsimp [candidate, rankAt] at *
      omega
  unfold discoverGraphRanking
  change (if checkGraphRanking g iface candidate then some candidate else none).isSome = true
  rw [(checkGraphRanking_iff g iface candidate).mpr hvalid]
  rfl

/-- Replace arbitrary natural labels by the number of declarations strictly below each label. -/
def compressedRank (g : List (GNode V)) (rank : Str → Nat) (name : Str) : Nat :=
  (g.filter (fun nd => decide (rank nd.name < rank name))).length

theorem compressedRank_le_length (g : List (GNode V)) (rank : Str → Nat) (name : Str) :
    compressedRank g rank name ≤ g.length := by
  exact List.length_filter_le _ _

theorem compressedRank_strict (g : List (GNode V)) (rank : Str → Nat)
    (dep owner : Str) (hdep : ∃ nd, findNode g dep = some nd)
    (hlt : rank dep < rank owner) : compressedRank g rank dep < compressedRank g rank owner := by
  obtain ⟨nd, hfind⟩ := hdep
  have ⟨hmem, hname⟩ := findNode_some hfind
  let p : GNode V → Bool := fun n => decide (rank n.name < rank dep)
  let q : GNode V → Bool := fun n => decide (rank n.name < rank owner)
  have subset : ∀ n, p n = true → q n = true := by
    intro n hp
    have hp' : rank n.name < rank dep := of_decide_eq_true hp
    exact decide_eq_true (Nat.lt_trans hp' hlt)
  have hf : (g.filter q).filter p = g.filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro n _
    cases hp : p n with
    | false => simp
    | true => simp [subset n hp]
  have hw : nd ∈ g.filter q := List.mem_filter.mpr ⟨hmem, by simp [q, hname, hlt]⟩
  have hnot : p nd = false := by simp [p, hname]
  have hc := (List.countP_lt_length_iff (l := g.filter q) (p := p)).mpr ⟨nd, hw, hnot⟩
  rw [List.countP_eq_length_filter, hf] at hc
  exact hc

theorem compressedRank_wellRanked (g : List (GNode V)) (iface : Str → Option V) (rank : Str → Nat)
    (hwf : WellRanked g iface rank) : WellRanked g iface (compressedRank g rank) := by
  intro nd hnd p hp
  have h := hwf nd hnd p hp
  cases hs : p.2 with
  | val v => trivial
  | iface i => simpa [hs] using h
  | node dep out =>
    simp only [hs] at h ⊢
    exact ⟨h.1, compressedRank_strict g rank dep nd.name h.1 h.2⟩

theorem discover_complete_ranked (g : List (GNode V)) (iface : Str → Option V) (rank : Str → Nat)
    (hwf : WellRanked g iface rank)
    (hfirst : ∀ nd ∈ g, findNode g nd.name = some nd) :
    (discoverGraphRanking g iface).isSome = true := by
  apply discover_complete_bounded g iface (compressedRank g rank) (compressedRank_wellRanked g iface rank hwf) hfirst
  intro nd hnd
  exact compressedRank_le_length g rank nd.name

/-- Under unambiguous declarations, discovery succeeds exactly when a valid
ranking exists. Missing dependencies and unbound interfaces remain invalid. -/
theorem discoverGraphRanking_complete_unique (g : List (GNode Val))
    (iface : Str → Option Val) (rank : Str → Nat)
    (hwf : WellRanked g iface rank) (hu : UniqueNodeDefinitions g) :
    (discoverGraphRanking g iface).isSome = true := by
  apply discover_complete_ranked g iface rank hwf
  intro nd hnd
  exact findNode_of_member_unique g hu nd hnd

theorem discoverGraphRanking_success_iff (g : List (GNode Val))
    (iface : Str → Option Val) (hu : UniqueNodeDefinitions g) :
    (discoverGraphRanking g iface).isSome = true ↔ ∃ rank, WellRanked g iface rank := by
  constructor
  · intro h
    cases hd : discoverGraphRanking g iface with
    | none => simp [hd] at h
    | some rank => exact ⟨rank, discoverGraphRanking_sound g iface rank hd⟩
  · rintro ⟨rank, hwf⟩
    exact discoverGraphRanking_complete_unique g iface rank hwf hu

end MtlxSpec
