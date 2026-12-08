import MtlxSpec.Graph

/-!
# Call flattening from local well-formedness
SPEC: MaterialX.Specification.md L629-658, L1157-1224
`Denotes_flattenCallPorts_caller_equiv_of_fresh_names` takes an arbitrary upstream `region` of
the call together with five premises about it (roots, declaration, exclusion of the call,
closure, no nested call). This module fixes the region to the canonical one, the upstream
closure `CallUpstream` of the call's node inputs, and derives all five from local graph
well-formedness:

- every node reference in the caller names a declared node or the call (`closed`);
- the call is not upstream of itself (`acyclic`, implied by any ranking of the caller);
- the call operation occurs only at the call node (`singleCall`).

`CallWellFormed` bundles these with the namespace freshness conditions, so the flattening
theorem `Denotes_flattenCallPorts_caller_equiv_of_wellFormed` keeps a single semantic premise:
successful evaluation of the call's inputs.
-/
namespace MtlxSpec

variable {V : Type}

/-- Nodes upstream of a call node through its node inputs (the canonical region). -/
inductive CallUpstream (caller : List (GNode V)) (callNode : GNode V) : Str → Prop
  | root {input n port} : callNode.ins.lookup input = some (.node n port) →
      CallUpstream caller callNode n
  | step {n dep out} {nd : GNode V} {p : Str × Src V} : CallUpstream caller callNode n →
      findNode caller n = some nd → p ∈ nd.ins → p.2 = .node dep out →
      CallUpstream caller callNode dep

/-- SPEC: MaterialX.Specification.md L629-658.
Local well-formedness of a caller graph around one call node and a renaming of its body. -/
structure CallWellFormed (callOp : Str) (caller : List (GNode V)) (callNode : GNode V)
    (body : List (GNode V)) (f : Str → Str) (missing : Str) : Prop where
  closed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
    match p.2 with
    | .node m _ => m = callNode.name ∨ ∃ md, findNode caller m = some md
    | _ => True
  acyclic : ¬ CallUpstream caller callNode callNode.name
  singleCall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp
  inj : Function.Injective f
  fresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n
  callerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing
  bodyMissing : ∀ nd ∈ body, f nd.name ≠ missing

theorem lookup_mem_of_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: t, a, b, h => by
    by_cases hk : a = k
    · subst hk; simp [List.lookup] at h; subst h; simp
    · have : (a == k) = false := by simpa using hk
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem_of_eq_some t a b h)

theorem findNode_mem {g : List (GNode V)} {n : Str} {nd : GNode V}
    (h : findNode g n = some nd) : nd ∈ g := List.mem_of_find?_eq_some h

namespace CallWellFormed
variable {callOp : Str} {caller : List (GNode V)} {callNode : GNode V} {body : List (GNode V)}
  {f : Str → Str} {missing : Str}

theorem upstream_ne_call (w : CallWellFormed callOp caller callNode body f missing)
    {n : Str} (h : CallUpstream caller callNode n) : n ≠ callNode.name := by
  rintro rfl; exact w.acyclic h

theorem upstream_declared (w : CallWellFormed callOp caller callNode body f missing)
    (hfind : findNode caller callNode.name = some callNode)
    {n : Str} (h : CallUpstream caller callNode n) : ∃ nd, findNode caller n = some nd := by
  have hne := w.upstream_ne_call h
  cases h with
  | root hl =>
    have hmem := lookup_mem_of_eq_some _ _ _ hl
    have := w.closed callNode (findNode_mem hfind) _ hmem
    simp only at this
    exact this.resolve_left hne
  | step _ hnd hp hsrc =>
    have := w.closed _ (findNode_mem hnd) _ hp
    rw [hsrc] at this
    exact this.resolve_left hne

/-- SPEC: MaterialX.Specification.md L1157-1224.
Call flattening preserves every caller node's denotation under local well-formedness; the only
semantic premise left is successful evaluation of the call's inputs. -/
theorem Denotes_flattenCallPorts_caller_equiv_of_wellFormed
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (f : Str → Str) (missing : Str)
    (w : CallWellFormed callOp caller callNode body f missing)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (node out : Str) (value : V) (hne : node ≠ callNode.name) (nd : GNode V)
    (hnode : findNode caller node = some nd) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface node out value ↔
      Denotes sem (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing
        caller body) callerIface node out value :=
  Denotes_flattenCallPorts_caller_equiv_of_fresh_names sem callOp caller callerIface callNode
    hfind hop body interfaceMap outputs f w.inj w.fresh missing w.callerMissing w.bodyMissing
    (CallUpstream caller callNode)
    (fun _ _ _ hl => CallUpstream.root hl)
    (fun _ h => w.upstream_declared hfind h)
    (fun _ h => w.upstream_ne_call h)
    (fun _ h _ hnd _ hp _ _ hsrc => CallUpstream.step h hnd hp hsrc)
    (fun n h nd hnd => w.singleCall n nd (w.upstream_ne_call h) hnd)
    hinputs w.closed w.singleCall node out value hne nd hnode

end CallWellFormed
/-- Every node upstream of a call in a well-ranked caller ranks strictly below the call. -/
theorem CallUpstream.rank_lt {caller : List (GNode V)} {iface : Str → Option V}
    {rank : Str → Nat} (hwf : WellRanked caller iface rank) {callNode : GNode V}
    (hfind : findNode caller callNode.name = some callNode) {n : Str}
    (h : CallUpstream caller callNode n) : rank n < rank callNode.name := by
  induction h with
  | root hl =>
    have := hwf callNode (findNode_mem hfind) _ (lookup_mem_of_eq_some _ _ _ hl)
    simp only at this
    exact this.2
  | step _ hnd hp hsrc ih =>
    have := hwf _ (findNode_mem hnd) _ hp
    rw [hsrc] at this
    have hname := (findNode_some hnd).2
    rw [hname] at this
    exact lt_trans this.2 ih

/-- SPEC: MaterialX.Specification.md L110.
A ranking of the caller (a directed acyclic graph) supplies `closed` and `acyclic`. -/
theorem CallWellFormed.ofWellRanked {callOp : Str} {caller : List (GNode V)}
    {iface : Str → Option V} {rank : Str → Nat} (hwf : WellRanked caller iface rank)
    {callNode : GNode V} (hfind : findNode caller callNode.name = some callNode)
    {body : List (GNode V)} {f : Str → Str} {missing : Str}
    (singleCall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp)
    (inj : Function.Injective f)
    (fresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (callerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (bodyMissing : ∀ nd ∈ body, f nd.name ≠ missing) :
    CallWellFormed callOp caller callNode body f missing where
  closed := by
    intro nd hnd p hp
    have := hwf nd hnd p hp
    cases hs : p.2 with
    | node m _ => rw [hs] at this; exact Or.inr this.1
    | _ => trivial
  acyclic := fun h => lt_irrefl _ (CallUpstream.rank_lt hwf hfind h)
  singleCall := singleCall
  inj := inj
  fresh := fresh
  callerMissing := callerMissing
  bodyMissing := bodyMissing

/-- For a well-ranked caller whose call semantics is total, the call's inputs evaluate. -/
theorem callInputs_of_wellRanked (sem : Sem V) (caller : List (GNode V))
    (iface : Str → Option V) (rank : Str → Nat) (hwf : WellRanked caller iface rank)
    (hsem : ∀ op args out, ∃ v, sem op args out = some v)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode) :
    ∃ args, ∃ fuel, evalGraphInputs sem caller iface fuel callNode.ins = some args := by
  obtain ⟨args, h⟩ := evalGraphInputs_total_of_wellRanked sem caller iface rank hwf hsem _ _ hfind
  exact ⟨args, _, h⟩

end MtlxSpec
