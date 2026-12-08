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

/-- SPEC: MaterialX.Specification.md L1157-1224.
Nested call semantics: an outer call evaluates its body in the call environment `env`, under
`innerSem env`, the semantics of the inner calls inside that body (which fall back to `env`). -/
noncomputable def nestedCallSem {V : Type} (base : Sem V) (innerSem : (Str → Option V) → Sem V)
    (outerOp : Str) (body : List (GNode V)) (iface : Str → Option V)
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V)) : Sem V :=
  fun op args out =>
    if op == outerOp then
      graphOutputValue (innerSem (graphCallIface iface interfaceMap args)) body
        (graphCallIface iface interfaceMap args) outputs out
    else base op args out

/-- If the body's inner calls flatten to `body'` in every environment, the nested semantics is
the plain call semantics over the flattened body. -/
theorem nestedCallSem_eq_flattened {V : Type} (base : Sem V)
    (innerSem : (Str → Option V) → Sem V) (outerOp : Str) (body body' : List (GNode V))
    (iface : Str → Option V) (interfaceMap : List (Str × Str))
    (outputs outputs' : List (GOutput V))
    (h : ∀ env name v, DenotesGraphOutput (innerSem env) body env outputs name v ↔
      DenotesGraphOutput base body' env outputs' name v) :
    nestedCallSem base innerSem outerOp body iface interfaceMap outputs =
      graphCallSemWithInputs base outerOp body' iface interfaceMap outputs' := by
  funext op args out
  unfold nestedCallSem graphCallSemWithInputs
  by_cases hop : (op == outerOp) = true
  · simp only [hop, ite_true]
    exact graphOutputValue_congr _ _ body body' _ outputs outputs' out (fun v => h _ out v)
  · simp only [hop]
    simp

/-- SPEC: MaterialX.Specification.md L1157-1224.
Nested flattening from checks alone: the outer body's inner calls are flattened by the checked
flattener in every environment (to the same `body'`, with no inner call left), then the
caller's outer calls are flattened over `body'`. Every caller output is preserved, from the
original nested semantics to the fully flattened graph under the base semantics. -/
theorem nested_flatten_preserves_of_wellFormed (sig : GraphSignatures)
    (iface : Str → Option Val) (sem : Sem Val)
    (innerOp : Str) (innerBody : List (GNode Val)) (innerMap : List (Str × Str))
    (innerOutputs : List (GOutput Val)) (innerDeclared : List (Str × Ty)) (innerCalls : List Str)
    (outerOp : Str) (body body' : List (GNode Val)) (interfaceMap : List (Str × Str))
    (outputs outputs' : List (GOutput Val)) (declared : List (Str × Ty))
    (winner : ∀ env, CallBodyWellFormed sig innerOp innerBody env innerMap innerOutputs
      innerDeclared)
    (hinner : ∀ env, tryFlattenCalls sig env innerOp innerBody innerMap innerOutputs innerDeclared
      innerCalls body outputs = some (body', outputs'))
    (hinnerNoCall : ∀ n nd, findNode body' n = some nd → nd.op ≠ innerOp)
    (wouter : CallBodyWellFormed sig outerOp body' iface interfaceMap outputs' declared)
    (calls : List Str) (nodes : List (GNode Val)) (outs : List (GOutput Val))
    (nodes' : List (GNode Val)) (outs' : List (GOutput Val))
    (h : tryFlattenCalls sig iface outerOp body' interfaceMap outputs' declared calls nodes outs =
      some (nodes', outs'))
    (hnocall : ∀ n nd, findNode nodes' n = some nd → nd.op ≠ outerOp)
    (name : Str) (value : Val) :
    DenotesGraphOutput
        (nestedCallSem (totalizeSem sig sem)
          (fun env => graphCallSemWithInputs (totalizeSem sig sem) innerOp innerBody env innerMap
            innerOutputs)
          outerOp body iface interfaceMap outputs)
        nodes iface outs name value ↔
      DenotesGraphOutput (totalizeSem sig sem) nodes' iface outs' name value := by
  rw [nestedCallSem_eq_flattened (totalizeSem sig sem) _ outerOp body body' iface interfaceMap
    outputs outputs' (fun env n v => tryFlattenCalls_preserves_of_wellFormed sig env sem innerOp
      innerBody innerMap innerOutputs innerDeclared (winner env) innerCalls body outputs body'
      outputs' (hinner env) hinnerNoCall n v)]
  exact tryFlattenCalls_preserves_of_wellFormed sig iface sem outerOp body' interfaceMap outputs'
    declared wouter calls nodes outs nodes' outs' h hnocall name value

/-- A semantics family `S` (indexed by the evaluation environment) makes graph `g` flatten
to `g'` under the base semantics in every environment. -/
def FlattensTo (base : Sem Val) (S : (Str → Option Val) → Sem Val) (g : List (GNode Val))
    (outs : List (GOutput Val)) (g' : List (GNode Val)) (outs' : List (GOutput Val)) : Prop :=
  ∀ env name v, DenotesGraphOutput (S env) g env outs name v ↔
    DenotesGraphOutput base g' env outs' name v

/-- Base level: one call operation flattened by the checked flattener in every environment. -/
theorem FlattensTo.of_calls (sig : GraphSignatures) (sem : Sem Val) (op : Str)
    (body : List (GNode Val)) (map : List (Str × Str)) (bodyOuts : List (GOutput Val))
    (declared : List (Str × Ty)) (w : ∀ env, CallBodyWellFormed sig op body env map bodyOuts declared)
    (calls : List Str) (g : List (GNode Val)) (outs : List (GOutput Val))
    (g' : List (GNode Val)) (outs' : List (GOutput Val))
    (h : ∀ env, tryFlattenCalls sig env op body map bodyOuts declared calls g outs = some (g', outs'))
    (hnocall : ∀ n nd, findNode g' n = some nd → nd.op ≠ op) :
    FlattensTo (totalizeSem sig sem)
      (fun env => graphCallSemWithInputs (totalizeSem sig sem) op body env map bodyOuts)
      g outs g' outs' :=
  fun env n v => tryFlattenCalls_preserves_of_wellFormed sig env sem op body map bodyOuts
    declared (w env) calls g outs g' outs' (h env) hnocall n v

/-- Step: if a body flattens under `S`, a caller of that body flattens under the next nesting
level `nestedCallSem base S`, given the checks on the flattened body. -/
theorem FlattensTo.nest (sig : GraphSignatures) (sem : Sem Val)
    (S : (Str → Option Val) → Sem Val) (op : Str) (body body' : List (GNode Val))
    (map : List (Str × Str)) (bodyOuts bodyOuts' : List (GOutput Val))
    (declared : List (Str × Ty))
    (hbody : FlattensTo (totalizeSem sig sem) S body bodyOuts body' bodyOuts')
    (w : ∀ env, CallBodyWellFormed sig op body' env map bodyOuts' declared)
    (calls : List Str) (g : List (GNode Val)) (outs : List (GOutput Val))
    (g' : List (GNode Val)) (outs' : List (GOutput Val))
    (h : ∀ env, tryFlattenCalls sig env op body' map bodyOuts' declared calls g outs =
      some (g', outs'))
    (hnocall : ∀ n nd, findNode g' n = some nd → nd.op ≠ op) :
    FlattensTo (totalizeSem sig sem)
      (fun env => nestedCallSem (totalizeSem sig sem) S op body env map bodyOuts)
      g outs g' outs' := by
  intro env n v
  show DenotesGraphOutput (nestedCallSem (totalizeSem sig sem) S op body env map bodyOuts)
    g env outs n v ↔ _
  rw [nestedCallSem_eq_flattened (totalizeSem sig sem) S op body body' env map bodyOuts
    bodyOuts' hbody]
  exact tryFlattenCalls_preserves_of_wellFormed sig env sem op body' map bodyOuts' declared
    (w env) calls g outs g' outs' (h env) hnocall n v

/-- SPEC: MaterialX.Specification.md L1157-1224.
Nesting of arbitrary depth: a derivation of checked flattenings, one per level, where each
level's body is the previous level's graph. -/
inductive NestedFlattening (sig : GraphSignatures) (sem : Sem Val) :
    ((Str → Option Val) → Sem Val) → List (GNode Val) → List (GOutput Val) →
      List (GNode Val) → List (GOutput Val) → Prop
  | base (op : Str) (body : List (GNode Val)) (map : List (Str × Str))
      (bodyOuts : List (GOutput Val)) (declared : List (Str × Ty))
      (w : ∀ env, CallBodyWellFormed sig op body env map bodyOuts declared)
      (calls : List Str) (g : List (GNode Val)) (outs : List (GOutput Val))
      (g' : List (GNode Val)) (outs' : List (GOutput Val))
      (h : ∀ env, tryFlattenCalls sig env op body map bodyOuts declared calls g outs =
        some (g', outs'))
      (hnocall : ∀ n nd, findNode g' n = some nd → nd.op ≠ op) :
      NestedFlattening sig sem
        (fun env => graphCallSemWithInputs (totalizeSem sig sem) op body env map bodyOuts)
        g outs g' outs'
  | nest {S : (Str → Option Val) → Sem Val} {body body' : List (GNode Val)}
      {bodyOuts bodyOuts' : List (GOutput Val)}
      (inner : NestedFlattening sig sem S body bodyOuts body' bodyOuts')
      (op : Str) (map : List (Str × Str)) (declared : List (Str × Ty))
      (w : ∀ env, CallBodyWellFormed sig op body' env map bodyOuts' declared)
      (calls : List Str) (g : List (GNode Val)) (outs : List (GOutput Val))
      (g' : List (GNode Val)) (outs' : List (GOutput Val))
      (h : ∀ env, tryFlattenCalls sig env op body' map bodyOuts' declared calls g outs =
        some (g', outs'))
      (hnocall : ∀ n nd, findNode g' n = some nd → nd.op ≠ op) :
      NestedFlattening sig sem
        (fun env => nestedCallSem (totalizeSem sig sem) S op body env map bodyOuts)
        g outs g' outs'

/-- SPEC: MaterialX.Specification.md L1157-1224.
Any depth: every checked nested flattening preserves every output in every environment. -/
theorem NestedFlattening.preserves {sig : GraphSignatures} {sem : Sem Val}
    {S : (Str → Option Val) → Sem Val} {g : List (GNode Val)} {outs : List (GOutput Val)}
    {g' : List (GNode Val)} {outs' : List (GOutput Val)}
    (d : NestedFlattening sig sem S g outs g' outs') :
    FlattensTo (totalizeSem sig sem) S g outs g' outs' := by
  induction d with
  | base op body map bodyOuts declared w calls g outs g' outs' h hnocall =>
    exact FlattensTo.of_calls sig sem op body map bodyOuts declared w calls g outs g' outs' h
      hnocall
  | nest inner op map declared w calls g outs g' outs' h hnocall ih =>
    exact FlattensTo.nest sig sem _ op _ _ map _ _ declared ih w calls g outs g' outs' h hnocall

end MtlxSpec
