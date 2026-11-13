import MtlxSpec.GraphSameCall

/-!
# Composition of graph-call flattening steps

SPEC: MaterialX.Specification.md L110, L629-658, L1157-1224
Each step carries the explicit structural and semantic premises of the
single-call proof; this sequence theorem does not derive those premises.
-/
namespace MtlxSpec
variable {V : Type}

/-- Demanded upstream operations may themselves be graph calls. -/
theorem graphCall_inputs_total_of_demanded_wrapped_sem
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (iface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (body : List (GNode V)) (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (rank : Str → Nat) (hwf : WellRanked caller iface rank)
    (hsem : ∀ n out, GraphDemand caller callNode.name n out → ∀ nd,
      findNode caller n = some nd → ∀ fuel args,
      evalGraphInputs (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
        caller iface fuel nd.ins = some args → ∃ v, (graphCallSemWithInputs sem callOp body iface interfaceMap outputs) nd.op args out = some v) :
    ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller iface fuel callNode.ins = some args := by
  let cs := graphCallSemWithInputs sem callOp body iface interfaceMap outputs
  have closed : ∀ n out, GraphDemand caller callNode.name n out → ∀ nd,
      findNode caller n = some nd → ∀ p ∈ nd.ins, ∀ dep depOut,
      p.2 = .node dep depOut → GraphDemand caller callNode.name dep depOut := by
    intro n out hn nd hnd p hp dep depOut hsrc
    exact GraphDemand.step hn hnd hp hsrc
  have total : ∀ n out, GraphDemand caller callNode.name n out → ∀ nd,
      findNode caller n = some nd → ∀ fuel args,
      evalGraphInputs cs caller iface fuel nd.ins = some args → ∃ v, cs nd.op args out = some v := by
    intro n out hn nd hnd fuel args ha
    exact hsem n out hn nd hnd fuel args ha
  have hmem := (findNode_some hfind).1
  have hinputs : ∀ p ∈ callNode.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode cs caller iface (rank callNode.name + 1) m o).map fun v => (p.1, v)) = some b := by
    intro p hp
    have hi := hwf callNode hmem p hp
    cases hs : p.2 with
    | val v => exact ⟨(p.1, v), by simp⟩
    | iface i =>
      simp only [hs] at hi
      obtain ⟨v, hv⟩ := hi
      exact ⟨(p.1, v), by simp [hv]⟩
    | node dep out =>
      simp only [hs] at hi
      obtain ⟨⟨nd, hnd⟩, hlt⟩ := hi
      have hr : GraphDemand caller callNode.name dep out := GraphDemand.direct hfind hp hs
      obtain ⟨v, hv⟩ := evalNode_total_demand cs caller iface rank hwf
        (GraphDemand caller callNode.name) closed total (rank dep) dep nd (le_refl _) hnd out hr
      have hlift := evalNode_le cs caller iface (show rank dep + 1 ≤ rank callNode.name + 1 by omega)
        dep out v hv
      exact ⟨(p.1, v), by simp [hlift]⟩
  obtain ⟨args, ha⟩ := allSome_exists _ callNode.ins hinputs
  exact ⟨args, rank callNode.name + 1, ha⟩


/-- A graph and its interpretation at one step of a flattening sequence. -/
structure GraphOutputState (V : Type) where
  sem : Sem V
  nodes : List (GNode V)
  outputs : List (GOutput V)

/-- A justified single-call flattening step. Each step carries the
same premises as the demand-specific single-call theorem. -/
inductive VerifiedPortFlattenStep (iface : Str → Option V) : GraphOutputState V → GraphOutputState V → Prop
  | step (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callNode : GNode V)
      (body : List (GNode V)) (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
      (f : Str → Str) (missing : Str) (rank : Str → Nat) (callerOutputs : List (GOutput V))
      (hfind : findNode caller callNode.name = some callNode) (hop : callNode.op = callOp)
      (hinj : Function.Injective f)
      (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
      (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
      (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
      (hwf : WellRanked caller iface rank)
      (hsem : ∀ n out, GraphDemand caller callNode.name n out → ∀ nd,
        findNode caller n = some nd → ∀ fuel args,
        evalGraphInputs (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
          caller iface fuel nd.ins = some args → ∃ v, sem nd.op args out = some v)
      (hnoncall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp)
      (houtputs : ∀ outputName output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
        output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd) :
      VerifiedPortFlattenStep iface
        ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs, caller, callerOutputs⟩
        ⟨sem, flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body,
          rewriteCallPortOutputs callNode.name
            (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs⟩

  | retainSameOp (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callNode : GNode V)
      (body : List (GNode V)) (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
      (f : Str → Str) (missing : Str) (region : Str → Prop) (callerOutputs : List (GOutput V))
      (hfind : findNode caller callNode.name = some callNode) (hop : callNode.op = callOp)
      (hbodyNonCall : ∀ n nd, findNode body n = some nd → nd.op ≠ callOp)
      (hinj : Function.Injective f)
      (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
      (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
      (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
      (hroots : ∀ input node port, callNode.ins.lookup input = some (.node node port) → region node)
      (hdecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
      (hexclude : ∀ n, region n → n ≠ callNode.name)
      (hclosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
        ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
      (hinputs : ∃ args, ∃ fuel, evalGraphInputs
        (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
        caller iface fuel callNode.ins = some args)
      (hcallerClosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
        match p.2 with
        | .node m _ => m = callNode.name ∨ ∃ md, findNode caller m = some md
        | _ => True)
      (houtputs : ∀ outputName output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
        output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd) :
      VerifiedPortFlattenStep iface
        ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs, caller, callerOutputs⟩
        ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs,
          flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body,
          rewriteCallPortOutputs callNode.name
            (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs⟩

/-- Ranked repeated-call flattening: dependency closure and successful call
inputs follow from the graph ranking and demanded wrapped-operation semantics. -/
theorem VerifiedPortFlattenStep.retainSameOp_ranked
    (iface : Str → Option V) (sem : Sem V) (callOp : Str)
    (caller : List (GNode V)) (callNode : GNode V) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (f : Str → Str) (missing : Str) (rank : Str → Nat) (callerOutputs : List (GOutput V))
    (hfind : findNode caller callNode.name = some callNode) (hop : callNode.op = callOp)
    (hbodyNonCall : ∀ n nd, findNode body n = some nd → nd.op ≠ callOp)
    (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
    (hwf : WellRanked caller iface rank)
    (hsem : ∀ n out, GraphDemand caller callNode.name n out → ∀ nd,
      findNode caller n = some nd → ∀ fuel args,
      evalGraphInputs (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
        caller iface fuel nd.ins = some args → ∃ v,
        (graphCallSemWithInputs sem callOp body iface interfaceMap outputs) nd.op args out = some v)
    (houtputs : ∀ outputName output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
      output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd) :
    VerifiedPortFlattenStep iface
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs, caller, callerOutputs⟩
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs,
        flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body,
        rewriteCallPortOutputs callNode.name
          (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs⟩ := by
  apply VerifiedPortFlattenStep.retainSameOp sem callOp caller callNode body interfaceMap outputs f missing
    (GraphUpstream caller callNode.name) callerOutputs hfind hop hbodyNonCall hinj hfresh hcallerMissing hbodyMissing
  · intro input node port hlookup
    obtain ⟨l₁,l₂,heq,_⟩ := List.lookup_eq_some_iff.mp hlookup
    have hp : (input, Src.node node port) ∈ callNode.ins := by rw [heq]; simp
    exact GraphUpstream.direct hfind hp rfl
  · intro n hn
    exact hn.declared caller iface rank hwf callNode.name n
  · intro n hn heq
    have hlt := hn.rank_lt caller iface rank hwf callNode.name n
    subst n
    exact (Nat.lt_irrefl _) hlt
  · intro n hn nd hnd p hp dep out hsrc
    exact GraphUpstream.step hn hnd hp hsrc
  · exact graphCall_inputs_total_of_demanded_wrapped_sem sem callOp caller iface callNode hfind
      body interfaceMap outputs rank hwf hsem
  · intro nd hnd p hp
    have hi := hwf nd hnd p hp
    cases hs : p.2 with
    | val v => trivial
    | iface i => trivial
    | node dep out =>
      simp only [hs] at hi ⊢
      exact Or.inr hi.1
  · exact houtputs

theorem VerifiedPortFlattenStep.preserves (iface : Str → Option V)
    (before after : GraphOutputState V) (h : VerifiedPortFlattenStep iface before after)
    (name : Str) (value : V) :
    DenotesGraphOutput before.sem before.nodes iface before.outputs name value ↔
      DenotesGraphOutput after.sem after.nodes iface after.outputs name value := by
  cases h with
  | step sem callOp caller callNode body interfaceMap outputs f missing rank callerOutputs
      hfind hop hinj hfresh hcallerMissing hbodyMissing hwf hsem hnoncall houtputs =>
    exact DenotesGraphOutput_flattenCallPorts_equiv_of_demanded_sem sem callOp caller iface
      callNode hfind hop body interfaceMap outputs f hinj hfresh missing hcallerMissing hbodyMissing
      rank hwf hsem hnoncall callerOutputs name (houtputs name) value
  | retainSameOp sem callOp caller callNode body interfaceMap outputs f missing region callerOutputs
      hfind hop hbodyNonCall hinj hfresh hcallerMissing hbodyMissing hroots hdecl hexclude hclosed
      hinputs hcallerClosed houtputs =>
    exact DenotesGraphOutput_flattenCallPorts_same_op sem callOp caller iface callNode hfind hop
      body interfaceMap outputs hbodyNonCall f hinj hfresh missing hcallerMissing hbodyMissing
      region hroots hdecl hexclude hclosed hinputs hcallerClosed callerOutputs name (houtputs name) value

/-- A finite sequence of justified call-flattening steps. -/
inductive VerifiedPortFlattenSequence (iface : Str → Option V) : GraphOutputState V → GraphOutputState V → Prop
  | refl (state : GraphOutputState V) : VerifiedPortFlattenSequence iface state state
  | step {before middle after} : VerifiedPortFlattenStep iface before middle →
      VerifiedPortFlattenSequence iface middle after → VerifiedPortFlattenSequence iface before after

theorem VerifiedPortFlattenSequence.preserves (iface : Str → Option V)
    (before after : GraphOutputState V) (h : VerifiedPortFlattenSequence iface before after)
    (name : Str) (value : V) :
    DenotesGraphOutput before.sem before.nodes iface before.outputs name value ↔
      DenotesGraphOutput after.sem after.nodes iface after.outputs name value := by
  induction h with
  | refl => rfl
  | step hstep _ ih => exact (hstep.preserves iface _ _ name value).trans ih

/-- Any two independently justified sequences from one starting graph agree
on every named output; the final graph structures need not coincide. -/
theorem VerifiedPortFlattenSequence.outputs_agree
    (iface : Str → Option V) (before left right : GraphOutputState V)
    (hleft : VerifiedPortFlattenSequence iface before left)
    (hright : VerifiedPortFlattenSequence iface before right)
    (name : Str) (value : V) :
    DenotesGraphOutput left.sem left.nodes iface left.outputs name value ↔
      DenotesGraphOutput right.sem right.nodes iface right.outputs name value := by
  exact (hleft.preserves iface _ _ name value).symm.trans
    (hright.preserves iface _ _ name value)

/-- A verified sequence ending without references to the retained operation
also preserves outputs after dropping that now-unused semantic wrapper. -/
theorem VerifiedPortFlattenSequence.preserves_drop_unused
    (iface : Str → Option V) (before : GraphOutputState V)
    (sem : Sem V) (callOp : Str) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (bodyOutputs : List (GOutput V))
    (nodes : List (GNode V)) (outputs : List (GOutput V))
    (h : VerifiedPortFlattenSequence iface before
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs, nodes, outputs⟩)
    (hnocall : ∀ n nd, findNode nodes n = some nd → nd.op ≠ callOp)
    (name : Str) (value : V) :
    DenotesGraphOutput before.sem before.nodes iface before.outputs name value ↔
      DenotesGraphOutput sem nodes iface outputs name value := by
  exact (h.preserves iface _ _ name value).trans
    (DenotesGraphOutput_drop_unused_call_semantics sem callOp body iface interfaceMap bodyOutputs
      nodes outputs hnocall name value)

end MtlxSpec
