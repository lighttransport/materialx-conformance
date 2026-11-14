import MtlxSpec.GraphFlattenCheck
import MtlxSpec.GraphSequence
import MtlxSpec.GraphOutputCheck

/-!
# Multiple and nested graph-call flattening

SPEC: MaterialX.Specification.md L110, L629-658, L1157-1224
`tryFlattenCalls` flattens every call of one graph-implemented operation by
iterating the checked single-call step; `FlattenedBody` lets a body that was
itself flattened (nested calls) replace the original body inside a caller's
call semantics.
-/
namespace MtlxSpec
variable {V : Type}

/-- Two graph/output descriptions denote the same named outputs under every
interface environment. -/
def FlattenedBody (sem : Sem V) (body : List (GNode V)) (outputs : List (GOutput V))
    (sem' : Sem V) (body' : List (GNode V)) (outputs' : List (GOutput V)) : Prop :=
  ∀ (iface : Str → Option V) name v,
    DenotesGraphOutput sem body iface outputs name v ↔
      DenotesGraphOutput sem' body' iface outputs' name v

theorem graphOutputValue_congr (sem sem' : Sem V) (g g' : List (GNode V))
    (iface : Str → Option V) (outputs outputs' : List (GOutput V)) (name : Str)
    (h : ∀ v, DenotesGraphOutput sem g iface outputs name v ↔
      DenotesGraphOutput sem' g' iface outputs' name v) :
    graphOutputValue sem g iface outputs name = graphOutputValue sem' g' iface outputs' name := by
  cases hl : graphOutputValue sem g iface outputs name with
  | none =>
    cases hr : graphOutputValue sem' g' iface outputs' name with
    | none => rfl
    | some v =>
      have := (graphOutputValue_spec sem' g' iface outputs' name v).mp hr
      have := (h v).mpr this
      have := (graphOutputValue_spec sem g iface outputs name v).mpr this
      rw [hl] at this; cases this
  | some v =>
    have h1 := (graphOutputValue_spec sem g iface outputs name v).mp hl
    exact ((graphOutputValue_spec sem' g' iface outputs' name v).mpr ((h v).mp h1)).symm

/-- Replacing a call body by an output-equivalent (e.g. internally flattened)
body leaves the wrapped call semantics unchanged. -/
theorem graphCallSemWithInputs_body_congr (sem : Sem V) (callOp : Str)
    (body body' : List (GNode V)) (iface : Str → Option V) (interfaceMap : List (Str × Str))
    (outputs outputs' : List (GOutput V))
    (h : FlattenedBody sem body outputs sem body' outputs') :
    graphCallSemWithInputs sem callOp body iface interfaceMap outputs =
      graphCallSemWithInputs sem callOp body' iface interfaceMap outputs' := by
  funext op args out
  unfold graphCallSemWithInputs
  by_cases hop : (op == callOp) = true
  · simp only [hop, ite_true]
    exact graphOutputValue_congr sem sem body body' _ outputs outputs' out
      (fun v => h _ out v)
  · simp only [hop]
    simp

/-- A nested-call body flattened by a verified sequence (for every interface
environment) is output-equivalent to the original body. -/
theorem FlattenedBody.of_sequence (sem : Sem V) (body : List (GNode V)) (outputs : List (GOutput V))
    (final : GraphOutputState V)
    (hseq : ∀ iface : Str → Option V,
      VerifiedPortFlattenSequence iface ⟨sem, body, outputs⟩ final) :
    FlattenedBody sem body outputs final.sem final.nodes final.outputs := by
  intro iface name v
  exact (hseq iface).preserves iface _ _ name v

/-- Nested calls: if the implementation body was first flattened (for all
interfaces), a caller's flattening step over the flattened body is still
output-preserving for the *original* caller semantics over the original body. -/
theorem flatten_nested_preserves (iface : Str → Option V) (sem : Sem V) (callOp : Str)
    (body body' : List (GNode V)) (interfaceMap : List (Str × Str))
    (outputs outputs' : List (GOutput V))
    (hbody : FlattenedBody sem body outputs sem body' outputs')
    (caller : List (GNode V)) (callerOutputs : List (GOutput V))
    (after : GraphOutputState V)
    (hstep : VerifiedPortFlattenStep iface
      ⟨graphCallSemWithInputs sem callOp body' iface interfaceMap outputs', caller, callerOutputs⟩ after)
    (name : Str) (value : V) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller iface callerOutputs name value ↔
    DenotesGraphOutput after.sem after.nodes iface after.outputs name value := by
  rw [graphCallSemWithInputs_body_congr sem callOp body body' iface interfaceMap outputs outputs' hbody]
  exact hstep.preserves iface _ _ name value

/-- Flatten each named call of one operation in order, using the checked step. -/
def tryFlattenCalls (sig : GraphSignatures) (iface : Str → Option Val) (callOp : Str)
    (body : List (GNode Val)) (interfaceMap : List (Str × Str))
    (bodyOutputs : List (GOutput Val)) (declared : List (Str × Ty)) :
    List Str → List (GNode Val) → List (GOutput Val) →
      Option (List (GNode Val) × List (GOutput Val))
  | [], nodes, outs => some (nodes, outs)
  | c :: cs, nodes, outs =>
    match findNode nodes c with
    | none => none
    | some nd =>
      if nd.op = callOp then
        match tryFlattenCall sig iface nodes c body interfaceMap bodyOutputs outs declared with
        | none => none
        | some (nodes', outs') => tryFlattenCalls sig iface callOp body interfaceMap bodyOutputs declared cs nodes' outs'
      else none

/-- Iterating the checked step yields a verified sequence, given the semantic
contracts for every graph the checked procedure can accept. -/
theorem tryFlattenCalls_sequence (sig : GraphSignatures) (iface : Str → Option Val)
    (sem : Sem Val) (callOp : Str) (body : List (GNode Val)) (interfaceMap : List (Str × Str))
    (bodyOutputs : List (GOutput Val)) (declared : List (Str × Ty))
    (hsound : GraphSemOutputSound sig (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs))
    (hprogress : ∀ caller callNode, checkGraphInputTypes sig caller iface = true →
      findNode caller callNode.name = some callNode → callNode.op = callOp →
      GraphDemandTypedProgress sig (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs)
        caller callNode.name) :
    ∀ (calls : List Str) (nodes : List (GNode Val)) (outs : List (GOutput Val))
      (nodes' : List (GNode Val)) (outs' : List (GOutput Val)),
      tryFlattenCalls sig iface callOp body interfaceMap bodyOutputs declared calls nodes outs =
        some (nodes', outs') →
      VerifiedPortFlattenSequence iface
        ⟨graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs, nodes, outs⟩
        ⟨graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs, nodes', outs'⟩ := by
  intro calls
  induction calls with
  | nil =>
    intro nodes outs nodes' outs' h
    simp only [tryFlattenCalls, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact VerifiedPortFlattenSequence.refl _
  | cons c cs ih =>
    intro nodes outs nodes' outs' h
    unfold tryFlattenCalls at h
    cases hf : findNode nodes c with
    | none => simp [hf] at h
    | some nd =>
      simp only [hf] at h
      split at h
      · rename_i hop
        cases ht : tryFlattenCall sig iface nodes c body interfaceMap bodyOutputs outs declared with
        | none => simp [ht] at h
        | some r =>
          obtain ⟨n1, o1⟩ := r
          simp only [ht] at h
          have hchk : checkGraphInputTypes sig nodes iface = true := by
            unfold tryFlattenCall at ht
            rw [hf] at ht
            simp only at ht
            split at ht
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              exact hc.1.1.2
            · simp at ht
          have hnd : nd.name = c := (findNode_some hf).2
          have hfn : findNode nodes nd.name = some nd := by rw [hnd]; exact hf
          obtain ⟨cn, hcn, hstep⟩ := tryFlattenCall_sound sig iface sem nodes c body interfaceMap
            bodyOutputs outs declared n1 o1 ht
            (fun cn hcn => by
              rw [hf] at hcn; cases hcn; rw [hop]; exact hsound)
            (fun cn hcn => by
              rw [hf] at hcn; cases hcn; rw [hop]
              exact hprogress nodes nd hchk hfn hop)
          rw [hf] at hcn; cases hcn
          rw [hop] at hstep
          exact VerifiedPortFlattenSequence.step hstep (ih n1 o1 nodes' outs' h)
      · simp at h

/-- Multi-call flattening, with the wrapper dropped once no call remains: every
named output of the original caller under the plain semantics `sem` is
preserved. -/
theorem tryFlattenCalls_preserves_drop (sig : GraphSignatures) (iface : Str → Option Val)
    (sem : Sem Val) (callOp : Str) (body : List (GNode Val)) (interfaceMap : List (Str × Str))
    (bodyOutputs : List (GOutput Val)) (declared : List (Str × Ty))
    (hsound : GraphSemOutputSound sig (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs))
    (hprogress : ∀ caller callNode, checkGraphInputTypes sig caller iface = true →
      findNode caller callNode.name = some callNode → callNode.op = callOp →
      GraphDemandTypedProgress sig (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs)
        caller callNode.name)
    (calls : List Str) (nodes : List (GNode Val)) (outs : List (GOutput Val))
    (nodes' : List (GNode Val)) (outs' : List (GOutput Val))
    (h : tryFlattenCalls sig iface callOp body interfaceMap bodyOutputs declared calls nodes outs =
      some (nodes', outs'))
    (hnocall : ∀ n nd, findNode nodes' n = some nd → nd.op ≠ callOp)
    (name : Str) (value : Val) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs)
      nodes iface outs name value ↔
    DenotesGraphOutput sem nodes' iface outs' name value := by
  have hseq := tryFlattenCalls_sequence sig iface sem callOp body interfaceMap bodyOutputs declared
    hsound hprogress calls nodes outs nodes' outs' h
  exact (hseq.preserves iface _ _ name value).trans
    (DenotesGraphOutput_drop_unused_call_semantics sem callOp body iface interfaceMap bodyOutputs
      nodes' outs' hnocall name value)

/-- The wrapped call semantics is output-sound exactly when the base semantics
is and every declared call output, as denoted by the body under any
call-argument interface environment, has its declared type. This reduces the
`GraphSemOutputSound` premise of `tryFlattenCalls_sequence` to typing of the
implementation body's outputs. -/
theorem graphCallSemWithInputs_sound (sig : GraphSignatures) (sem : Sem Val) (callOp : Str)
    (body : List (GNode Val)) (iface : Str → Option Val) (interfaceMap : List (Str × Str))
    (outputs : List (GOutput Val))
    (hbase : GraphSemOutputSound sig sem)
    (hbody : ∀ args out ty v, sig.outputType callOp out = some ty →
      DenotesGraphOutput sem body (graphCallIface iface interfaceMap args) outputs out v →
      v.hasType ty = true) :
    GraphSemOutputSound sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs) := by
  intro op args out ty value hty hval
  unfold graphCallSemWithInputs at hval
  by_cases hop : (op == callOp) = true
  · simp only [hop, ite_true] at hval
    have hcall : op = callOp := by simpa using hop
    subst hcall
    exact hbody args out ty value hty
      ((graphOutputValue_spec sem body _ outputs out value).mp hval)
  · simp only [hop] at hval
    simpa using hbase op args out ty value hty (by simpa [hop] using hval)

/-- Progress of the wrapped call semantics: base progress for non-call nodes
plus definedness of the implementation body's declared outputs on typed
call arguments. This replaces the opaque `GraphDemandTypedProgress` premise by
two named obligations (library totality and body-output definedness). -/
theorem graphCallSemWithInputs_progress_of_body_defined (sig : GraphSignatures) (sem : Sem Val) (callOp : Str)
    (body : List (GNode Val)) (iface : Str → Option Val) (interfaceMap : List (Str × Str))
    (outputs : List (GOutput Val)) (caller : List (GNode Val)) (root : Str)
    (hbase : GraphDemandTypedProgress sig sem caller root)
    (hbody : ∀ args out ty, GraphArgsTyped sig callOp args → sig.outputType callOp out = some ty →
      ∃ v, DenotesGraphOutput sem body (graphCallIface iface interfaceMap args) outputs out v) :
    GraphDemandTypedProgress sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller root := by
  intro name out hd nd hfind args ty hshape hargs hty
  by_cases hop : (nd.op == callOp) = true
  · have hc : nd.op = callOp := by simpa using hop
    rw [hc] at hargs hty
    obtain ⟨v, hv⟩ := hbody args out ty hargs hty
    refine ⟨v, ?_⟩
    unfold graphCallSemWithInputs
    rw [hc]
    simp only [beq_self_eq_true, ite_true]
    exact (graphOutputValue_spec sem body _ outputs out v).mpr hv
  · obtain ⟨v, hv⟩ := hbase name out hd nd hfind args ty hshape hargs hty
    refine ⟨v, ?_⟩
    unfold graphCallSemWithInputs
    simp only [hop]
    simpa using hv

/-- The body-definedness obligation of `graphCallSemWithInputs_progress_of_body_defined` is
discharged by the executable checks (input typing, output typing, coverage,
rank discovery) on the implementation body under each typed call-argument
interface, for bodies inside the proven float-binary subset of the standard
library. No semantic totality assumption on the body remains. -/
theorem graphCall_body_defined_of_checks
    (lib : List NodeDef) (callOp : Str) (body : List (GNode Val)) (iface : Str → Option Val)
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val)) (declared : List (Str × Ty))
    (hlib : FloatBinaryLibrary lib)
    (hchecks : ∀ args, GraphArgsTyped (resolvedGraphSignatures lib) callOp args →
      checkGraphInputTypes (resolvedGraphSignatures lib) body (graphCallIface iface interfaceMap args) = true ∧
      checkGraphOutputTypes (resolvedGraphSignatures lib) body (graphCallIface iface interfaceMap args)
        declared outputs = true ∧
      checkGraphOutputCoverage declared outputs = true ∧
      (discoverGraphRanking body (graphCallIface iface interfaceMap args)).isSome = true ∧
      GraphFloatBinaryInputs lib body)
    (hdecl : ∀ out ty, (resolvedGraphSignatures lib).outputType callOp out = some ty →
      declared.lookup out = some ty) :
    ∀ args out ty, GraphArgsTyped (resolvedGraphSignatures lib) callOp args →
      (resolvedGraphSignatures lib).outputType callOp out = some ty →
      ∃ v, DenotesGraphOutput (stdSem lib) body (graphCallIface iface interfaceMap args) outputs out v := by
  intro args out ty hargs hty
  obtain ⟨h1, h2, h3, h4, h5⟩ := hchecks args hargs
  obtain ⟨v, hv, _⟩ := (floatBinaryGraph_declared_output_existsUnique_of_checks lib body
    (graphCallIface iface interfaceMap args) declared outputs h1 h2 h3 h4 hlib h5 out ty
    (hdecl out ty hty)).exists
  exact ⟨v, hv⟩

end MtlxSpec
