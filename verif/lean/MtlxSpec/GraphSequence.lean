import MtlxSpec.GraphSameCall

/-!
# Composition of graph-call flattening steps

SPEC: MaterialX.Specification.md L110, L629-658, L1157-1224
Each step carries the explicit structural and semantic premises of the
single-call proof; this sequence theorem does not derive those premises.
-/
namespace MtlxSpec
variable {V : Type}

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

end MtlxSpec
