import MtlxSpec.GraphNested
import MtlxSpec.GraphCallWellFormed

/-!
# Multiple and nested call flattening from body well-formedness
SPEC: MaterialX.Specification.md L629-658, L1157-1224
`tryFlattenCalls_preserves_drop` (multiple calls) and `flatten_nested_preserves` (nested
calls) take two semantic premises about the wrapped call semantics: output soundness
(`GraphSemOutputSound`) and typed progress on every caller (`GraphDemandTypedProgress`).
`CallBodyWellFormed` collects the decidable checks on an implementation body (input and
output typing, output coverage, a discoverable ranking, and declared output types matching
the signature) for every call-argument environment. Over the totalized base semantics these
checks discharge both premises, so:

- `tryFlattenCalls_preserves_of_wellFormed`: flattening any list of calls, then dropping the
  call wrapper once no call remains, preserves every caller output;
- `flatten_nested_preserves_of_wellFormed`: the same after the body was itself flattened
  (`FlattenedBody`), where only the flattened body has to be checked.
-/
namespace MtlxSpec

/-- SPEC: MaterialX.Specification.md L1157-1224.
Decidable well-formedness of an implementation body for every call-argument environment. -/
structure CallBodyWellFormed (sig : GraphSignatures) (callOp : Str) (body : List (GNode Val))
    (iface : Str → Option Val) (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val))
    (declared : List (Str × Ty)) : Prop where
  decl : ∀ out ty, sig.outputType callOp out = some ty → declared.lookup out = some ty
  coverage : checkGraphOutputCoverage declared outputs = true
  outputTypes : ∀ args,
    checkGraphOutputTypes sig body (graphCallIface iface interfaceMap args) declared outputs = true
  inputTypes : ∀ args, GraphArgsTyped sig callOp args →
    checkGraphInputTypes sig body (graphCallIface iface interfaceMap args) = true
  ranked : ∀ args, GraphArgsTyped sig callOp args →
    (discoverGraphRanking body (graphCallIface iface interfaceMap args)).isSome = true

namespace CallBodyWellFormed
variable {sig : GraphSignatures} {callOp : Str} {body : List (GNode Val)}
  {iface : Str → Option Val} {interfaceMap : List (Str × Str)} {outputs : List (GOutput Val)}
  {declared : List (Str × Ty)}

theorem sound (w : CallBodyWellFormed sig callOp body iface interfaceMap outputs declared)
    (sem : Sem Val) :
    GraphSemOutputSound sig
      (graphCallSemWithInputs (totalizeSem sig sem) callOp body iface interfaceMap outputs) :=
  graphCallSemWithInputs_sound_total sig sem callOp body iface interfaceMap outputs declared
    w.decl (fun args => ⟨w.outputTypes args, w.coverage⟩)

theorem progress (w : CallBodyWellFormed sig callOp body iface interfaceMap outputs declared)
    (sem : Sem Val) (caller : List (GNode Val)) (root : Str) :
    GraphDemandTypedProgress sig
      (graphCallSemWithInputs (totalizeSem sig sem) callOp body iface interfaceMap outputs)
      caller root :=
  graphCallSemWithInputs_progress sig sem callOp body iface interfaceMap outputs declared caller
    root w.decl (fun args h => ⟨w.inputTypes args h, w.outputTypes args, w.coverage, w.ranked args h⟩)

end CallBodyWellFormed

/-- SPEC: MaterialX.Specification.md L1157-1224.
Multiple calls: flattening succeeds and leaves no call, so every caller output is preserved;
the only premises are the body checks and the run of the checked flattener. -/
theorem tryFlattenCalls_preserves_of_wellFormed (sig : GraphSignatures)
    (iface : Str → Option Val) (sem : Sem Val) (callOp : Str) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (bodyOutputs : List (GOutput Val))
    (declared : List (Str × Ty))
    (w : CallBodyWellFormed sig callOp body iface interfaceMap bodyOutputs declared)
    (calls : List Str) (nodes : List (GNode Val)) (outs : List (GOutput Val))
    (nodes' : List (GNode Val)) (outs' : List (GOutput Val))
    (h : tryFlattenCalls sig iface callOp body interfaceMap bodyOutputs declared calls nodes outs =
      some (nodes', outs'))
    (hnocall : ∀ n nd, findNode nodes' n = some nd → nd.op ≠ callOp)
    (name : Str) (value : Val) :
    DenotesGraphOutput
        (graphCallSemWithInputs (totalizeSem sig sem) callOp body iface interfaceMap bodyOutputs)
        nodes iface outs name value ↔
      DenotesGraphOutput (totalizeSem sig sem) nodes' iface outs' name value :=
  tryFlattenCalls_preserves_drop sig iface (totalizeSem sig sem) callOp body interfaceMap
    bodyOutputs declared (w.sound sem) (fun caller cn _ _ _ => w.progress sem caller cn.name)
    calls nodes outs nodes' outs' h hnocall name value

/-- SPEC: MaterialX.Specification.md L1157-1224.
Nested calls: the body was flattened first (`FlattenedBody`), then the caller's calls are
flattened over the flattened body. Only the flattened body is checked. -/
theorem flatten_nested_preserves_of_wellFormed (sig : GraphSignatures)
    (iface : Str → Option Val) (sem : Sem Val) (callOp : Str)
    (body body' : List (GNode Val)) (interfaceMap : List (Str × Str))
    (outputs outputs' : List (GOutput Val)) (declared : List (Str × Ty))
    (hbody : FlattenedBody (totalizeSem sig sem) body outputs (totalizeSem sig sem) body' outputs')
    (w : CallBodyWellFormed sig callOp body' iface interfaceMap outputs' declared)
    (calls : List Str) (nodes : List (GNode Val)) (outs : List (GOutput Val))
    (nodes' : List (GNode Val)) (outs' : List (GOutput Val))
    (h : tryFlattenCalls sig iface callOp body' interfaceMap outputs' declared calls nodes outs =
      some (nodes', outs'))
    (hnocall : ∀ n nd, findNode nodes' n = some nd → nd.op ≠ callOp)
    (name : Str) (value : Val) :
    DenotesGraphOutput
        (graphCallSemWithInputs (totalizeSem sig sem) callOp body iface interfaceMap outputs)
        nodes iface outs name value ↔
      DenotesGraphOutput (totalizeSem sig sem) nodes' iface outs' name value := by
  rw [graphCallSemWithInputs_body_congr (totalizeSem sig sem) callOp body body' iface interfaceMap
    outputs outputs' hbody]
  exact tryFlattenCalls_preserves_of_wellFormed sig iface sem callOp body' interfaceMap outputs'
    declared w calls nodes outs nodes' outs' h hnocall name value

/-- The body of a nested call is flattened by the checked flattener under a fixed base
semantics: `FlattenedBody` follows from a verified sequence for every environment. -/
theorem flattenedBody_of_sequences (sem : Sem Val) (body : List (GNode Val))
    (outputs : List (GOutput Val)) (final : GraphOutputState Val)
    (hsem : final.sem = sem)
    (hseq : ∀ iface : Str → Option Val,
      VerifiedPortFlattenSequence iface ⟨sem, body, outputs⟩ final) :
    FlattenedBody sem body outputs sem final.nodes final.outputs := by
  have := FlattenedBody.of_sequence sem body outputs final hseq
  rwa [hsem] at this

end MtlxSpec
