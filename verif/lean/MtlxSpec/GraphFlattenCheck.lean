import MtlxSpec.GraphFresh
import MtlxSpec.GraphOutputCheck
namespace MtlxSpec
variable {V : Type}

/-- Check every stored body declaration, including shadowed duplicates. -/
def checkGraphNoOperation (body : List (GNode V)) (op : Str) : Bool :=
  body.all fun nd => nd.op != op

theorem checkGraphNoOperation_iff (body : List (GNode V)) (op : Str) :
    checkGraphNoOperation body op = true ↔ ∀ nd ∈ body, nd.op ≠ op := by
  simp [checkGraphNoOperation, List.all_eq_true]

theorem checkGraphNoOperation_lookup (body : List (GNode V)) (op : Str)
    (hcheck : checkGraphNoOperation body op = true) :
    ∀ n nd, findNode body n = some nd → nd.op ≠ op := by
  intro n nd hf
  exact (checkGraphNoOperation_iff body op).mp hcheck nd (findNode_some hf).1

/-- The checked inputs, outputs, rank discovery and body-operation check,
plus semantic contracts, justify a step using constructed fresh names. -/
theorem VerifiedPortFlattenStep.retainSameOp_fresh_checked
    (sig : GraphSignatures) (iface : Str → Option Val) (sem : Sem Val) (callOp : Str)
    (caller : List (GNode Val)) (callNode : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val))
    (callerOutputs : List (GOutput Val)) (declared : List (Str × Ty))
    (hfind : findNode caller callNode.name = some callNode) (hop : callNode.op = callOp)
    (hbody : checkGraphNoOperation body callOp = true)
    (htypes : checkGraphInputTypes sig caller iface = true)
    (houtputTypes : checkGraphOutputTypes sig caller iface declared callerOutputs = true)
    (hrank : (discoverGraphRanking caller iface).isSome = true)
    (hsound : GraphSemOutputSound sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs))
    (hprogress : GraphDemandTypedProgress sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller callNode.name) :
    VerifiedPortFlattenStep iface
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs, caller, callerOutputs⟩
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs,
        flattenCallPorts callNode.name (flattenFreshName caller) interfaceMap callNode.ins outputs
          (flattenMissingName caller) caller body,
        rewriteCallPortOutputs callNode.name
          (graphCallOutputRoute outputs (flattenFreshName caller)
            (graphCallSourceMap interfaceMap callNode.ins) (flattenMissingName caller)) callerOutputs⟩ := by
  cases hr : discoverGraphRanking caller iface with
  | none => simp [hr] at hrank
  | some rank =>
    apply VerifiedPortFlattenStep.retainSameOp_outputs_checked sig iface sem callOp caller callNode body
      interfaceMap outputs (flattenFreshName caller) (flattenMissingName caller) rank callerOutputs declared
      hfind hop (checkGraphNoOperation_lookup body callOp hbody) (flattenFreshName_injective caller)
    · intro nd hn _ n
      exact flattenFreshName_fresh caller nd hn n
    · intro nd hn _
      exact flattenMissingName_fresh caller nd hn
    · intro nd _
      exact flattenFreshName_ne_missing caller nd.name
    · exact htypes
    · exact houtputTypes
    · exact hr
    · exact hsound
    · exact hprogress
/-- Construct a single flattening step after checking its structural premises.
The body, interface map and outputs are supplied by the caller's resolved
node-definition lookup; this procedure does not resolve them itself. -/
def tryFlattenCall (sig : GraphSignatures) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (bodyOutputs callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) : Option (List (GNode Val) × List (GOutput Val)) :=
  match findNode caller callName with
  | none => none
  | some callNode =>
    if checkGraphNoOperation body callNode.op &&
       checkGraphInputTypes sig caller iface &&
       checkGraphOutputTypes sig caller iface declared callerOutputs &&
       (discoverGraphRanking caller iface).isSome then
      some (flattenCallPorts callNode.name (flattenFreshName caller) interfaceMap callNode.ins bodyOutputs
          (flattenMissingName caller) caller body,
        rewriteCallPortOutputs callNode.name
          (graphCallOutputRoute bodyOutputs (flattenFreshName caller)
            (graphCallSourceMap interfaceMap callNode.ins) (flattenMissingName caller)) callerOutputs)
    else none

/-- If the structural procedure succeeds and its resolved operation has the
required soundness and demanded progress, the returned step preserves outputs. -/
theorem tryFlattenCall_sound (sig : GraphSignatures) (iface : Str → Option Val)
    (sem : Sem Val) (caller : List (GNode Val)) (callName : Str)
    (body : List (GNode Val)) (interfaceMap : List (Str × Str))
    (bodyOutputs callerOutputs : List (GOutput Val)) (declared : List (Str × Ty))
    (nodes : List (GNode Val)) (outputs : List (GOutput Val))
    (htry : tryFlattenCall sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared =
      some (nodes, outputs))
    (hsound : ∀ callNode, findNode caller callName = some callNode →
      GraphSemOutputSound sig (graphCallSemWithInputs sem callNode.op body iface interfaceMap bodyOutputs))
    (hprogress : ∀ callNode, findNode caller callName = some callNode →
      GraphDemandTypedProgress sig (graphCallSemWithInputs sem callNode.op body iface interfaceMap bodyOutputs)
        caller callNode.name) :
    ∃ callNode, findNode caller callName = some callNode ∧
      VerifiedPortFlattenStep iface
        ⟨graphCallSemWithInputs sem callNode.op body iface interfaceMap bodyOutputs, caller, callerOutputs⟩
        ⟨graphCallSemWithInputs sem callNode.op body iface interfaceMap bodyOutputs, nodes, outputs⟩ := by
  unfold tryFlattenCall at htry
  cases hf : findNode caller callName with
  | none => simp [hf] at htry
  | some callNode =>
    simp only [hf] at htry
    split at htry
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at htry
      obtain ⟨rfl, rfl⟩ := htry
      refine ⟨callNode, rfl, ?_⟩
      have hfind : findNode caller callNode.name = some callNode := by
        have hn := (findNode_some hf).2
        simpa [hn] using hf
      exact VerifiedPortFlattenStep.retainSameOp_fresh_checked sig iface sem callNode.op caller callNode body
        interfaceMap bodyOutputs callerOutputs declared hfind rfl hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
        (hsound callNode hf) (hprogress callNode hf)
    · simp at htry
/-- Successful checked construction preserves every named output whenever the
resolved operation meets the semantic contracts. -/
theorem tryFlattenCall_preserves (sig : GraphSignatures) (iface : Str → Option Val)
    (sem : Sem Val) (caller : List (GNode Val)) (callName : Str)
    (body : List (GNode Val)) (interfaceMap : List (Str × Str))
    (bodyOutputs callerOutputs : List (GOutput Val)) (declared : List (Str × Ty))
    (nodes : List (GNode Val)) (outputs : List (GOutput Val))
    (htry : tryFlattenCall sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared =
      some (nodes, outputs))
    (hsound : ∀ callNode, findNode caller callName = some callNode →
      GraphSemOutputSound sig (graphCallSemWithInputs sem callNode.op body iface interfaceMap bodyOutputs))
    (hprogress : ∀ callNode, findNode caller callName = some callNode →
      GraphDemandTypedProgress sig (graphCallSemWithInputs sem callNode.op body iface interfaceMap bodyOutputs)
        caller callNode.name) :
    ∃ callNode, findNode caller callName = some callNode ∧ ∀ name value,
      DenotesGraphOutput (graphCallSemWithInputs sem callNode.op body iface interfaceMap bodyOutputs)
        caller iface callerOutputs name value ↔
      DenotesGraphOutput (graphCallSemWithInputs sem callNode.op body iface interfaceMap bodyOutputs)
        nodes iface outputs name value := by
  obtain ⟨callNode, hf, hstep⟩ := tryFlattenCall_sound sig iface sem caller callName body interfaceMap
    bodyOutputs callerOutputs declared nodes outputs htry hsound hprogress
  exact ⟨callNode, hf, fun name value => hstep.preserves iface _ _ name value⟩

end MtlxSpec
