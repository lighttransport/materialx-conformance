import MtlxSpec.GraphNested
import MtlxSpec.GraphRankCheck
import MtlxSpec.GraphOutputCheck

/-!
# Total standard semantics and premise-free call progress

SPEC: MaterialX.StandardNodes.md L868-1030 (operations are specified for typed
arguments; behaviour outside a node's domain is left to the implementation)

`totalizeSem` fixes the model's convention for operations that have no defined
result on typed arguments (for example an unmodelled category or a zero
divisor): the result is the declared output type's default value. With that
convention every declared output is defined, so the progress premise of
graph-call flattening holds for any body that passes the executable structure
checks. Nothing here changes results that `sem` already defines.
-/
namespace MtlxSpec

/-- Total completion of a semantics: undefined results become the declared
output type's default. Defined results are unchanged. -/
def totalizeSem (sig : GraphSignatures) (sem : Sem Val) : Sem Val :=
  fun op args out =>
    match sem op args out with
    | some v => some v
    | none => (sig.outputType op out).bind Ty.defaultVal

theorem totalizeSem_extends (sig : GraphSignatures) (sem : Sem Val) (op : Str) (args : List (Str × Val)) (out : Str) (v : Val)
    (h : sem op args out = some v) : totalizeSem sig sem op args out = some v := by
  simp [totalizeSem, h]

/-- Totalization preserves output soundness. -/
theorem totalizeSem_sound (sig : GraphSignatures) (sem : Sem Val)
    (h : GraphSemOutputSound sig sem) : GraphSemOutputSound sig (totalizeSem sig sem) := by
  intro op args out ty value hty hval
  unfold totalizeSem at hval
  cases hs : sem op args out with
  | some v => rw [hs] at hval; have hv : v = value := Option.some.inj hval; subst hv; exact h op args out ty _ hty hs
  | none =>
    rw [hs] at hval
    simp only [hty, Option.bind_some] at hval
    exact Ty.defaultVal_typed ty value hval

/-- Declared output types all have defaults (no custom output types). -/
def SigDefaultable (sig : GraphSignatures) : Prop :=
  ∀ op out ty, sig.outputType op out = some ty → ∃ d, ty.defaultVal = some d

/-- A totalized semantics makes every declared output defined, for any args. -/
theorem totalizeSem_progress (sig : GraphSignatures) (sem : Sem Val)
    (hd : SigDefaultable sig) (g : List (GNode Val)) :
    GraphNodeTypedProgress sig (totalizeSem sig sem) g := by
  intro name nd _ args out ty _ _ hty
  obtain ⟨d, hdef⟩ := hd nd.op out ty hty
  unfold totalizeSem
  cases hs : sem nd.op args out with
  | some v => exact ⟨v, rfl⟩
  | none => exact ⟨d, by simp [hty, hdef]⟩

/-- Generic form of `floatBinaryGraph_node_total_of_checked`: a checked, ranked
graph with a sound semantics that has typed progress evaluates declared outputs. -/
theorem graph_node_total_of_checked
    (sig : GraphSignatures) (sem : Sem Val) (g : List (GNode Val)) (iface : Str → Option Val)
    (root : GNode Val) (rank : Str → Nat) (out : Str) (ty : Ty)
    (hcheck : checkGraphInputTypes sig g iface = true)
    (hsound : GraphSemOutputSound sig sem) (hprog : GraphNodeTypedProgress sig sem g)
    (hfind : findNode g root.name = some root) (hwf : WellRanked g iface rank)
    (hout : sig.outputType root.op out = some ty) :
    ∃ value, ∃ fuel, evalNode sem g iface fuel root.name out = some value := by
  obtain ⟨args, fuel, ha⟩ : ∃ args, ∃ fuel, evalGraphInputs sem g iface fuel root.ins = some args := by
    apply graphInputs_total_of_typed sig sem g iface root hfind rank hwf hsound
      (checkGraphInputTypes_sound sig g iface hcheck)
      (hprog.demand sig sem g root.name)
    intro name o hd nd hnd
    exact checkGraphInputTypes_demand_declared sig g iface hcheck root.name name o hd nd hnd
  have htyped := evalGraphInputs_args_typed sig sem g iface hsound
    (checkGraphInputTypes_sound sig g iface hcheck) root.name root hfind fuel args ha
  have hshape := evalGraphInputs_preserves_names sem g iface fuel root.ins args ha
  obtain ⟨value, hv⟩ := hprog root.name root hfind args out ty hshape htyped hout
  have hinput : allSome (fun (p : Str × Src Val) =>
      match p.2 with
      | .val v => some (p.1, v)
      | .iface i => (iface i).map fun v => (p.1, v)
      | .node n o => (evalNode sem g iface fuel n o).map fun v => (p.1, v)) root.ins = some args := by
    unfold evalGraphInputs at ha
    convert ha using 1
    apply allSome_congruent
    intro p
    cases p with
    | mk key src => cases src <;> rfl
  refine ⟨value, fuel + 1, ?_⟩
  rw [evalNode, hfind]
  simp only
  split
  · rename_i hn
    have impossible : some args = none := hinput.symm.trans (by
      convert hn using 1
      apply allSome_congruent
      intro p
      cases p with | mk key src => cases src <;> rfl)
    contradiction
  · rename_i args' hs
    have heq : some args = some args' := hinput.symm.trans (by
      convert hs using 1
      apply allSome_congruent
      intro p
      cases p with | mk key src => cases src <;> rfl)
    cases heq
    exact hv

/-- Generic checked-output definedness (see `floatBinaryGraph_output_total_of_checks`). -/
theorem graph_output_defined_of_checks
    (sig : GraphSignatures) (sem : Sem Val) (g : List (GNode Val)) (iface : Str → Option Val)
    (declared : List (Str × Ty)) (outputs : List (GOutput Val)) (name : Str) (ty : Ty)
    (htypes : checkGraphInputTypes sig g iface = true)
    (houtputs : checkGraphOutputTypes sig g iface declared outputs = true)
    (hcoverage : checkGraphOutputCoverage declared outputs = true)
    (hrank : (discoverGraphRanking g iface).isSome = true)
    (hsound : GraphSemOutputSound sig sem) (hprog : GraphNodeTypedProgress sig sem g)
    (htype : declared.lookup name = some ty) :
    ∃ value, DenotesGraphOutput sem g iface outputs name value := by
  obtain ⟨output, hfind⟩ := checkGraphOutputCoverage_resolved declared outputs hcoverage name ty htype
  have hs := checkGraphOutputTypes_resolved sig g iface declared outputs houtputs name output ty hfind htype
  cases hsrc : output.src with
  | val value =>
    refine ⟨value, ⟨0, ?_⟩⟩
    simp [evalGraphOutput, hfind, evalSource, hsrc]
  | iface i =>
    simp only [hsrc, GraphSourceTyped] at hs
    obtain ⟨value, hv, _⟩ := hs
    refine ⟨value, ⟨0, ?_⟩⟩
    simp [evalGraphOutput, hfind, evalSource, hsrc, hv]
  | node n out =>
    simp only [hsrc, GraphSourceTyped] at hs
    obtain ⟨nd, hnode, hout⟩ := hs
    have hname := (findNode_some hnode).2
    cases hr : discoverGraphRanking g iface with
    | none => simp [hr] at hrank
    | some rank =>
      obtain ⟨value, fuel, heval⟩ := graph_node_total_of_checked sig sem g iface nd rank out ty htypes
        hsound hprog (by simpa [hname] using hnode) (discoverGraphRanking_sound g iface rank hr) hout
      refine ⟨value, ⟨fuel, ?_⟩⟩
      simp only [evalGraphOutput, hfind, evalSource, hsrc]
      simpa [hname] using heval

/-- Premise-free progress for graph-call flattening under the total semantics:
for any implementation body that passes the executable structure checks under
every typed call-argument interface, the wrapped call semantics over
`totalizeSem` has typed progress on every demanded node of any caller.
Only decidable checks and `SigDefaultable` remain; no semantic totality or
body-definedness assumption. -/
theorem graphCallSemWithInputs_progress
    (sig : GraphSignatures) (sem : Sem Val) (callOp : Str)
    (body : List (GNode Val)) (iface : Str → Option Val) (interfaceMap : List (Str × Str))
    (outputs : List (GOutput Val)) (declared : List (Str × Ty))
    (caller : List (GNode Val)) (root : Str)
    (hd : SigDefaultable sig) (hsound : GraphSemOutputSound sig sem)
    (hdecl : ∀ out ty, sig.outputType callOp out = some ty → declared.lookup out = some ty)
    (hchecks : ∀ args, GraphArgsTyped sig callOp args →
      checkGraphInputTypes sig body (graphCallIface iface interfaceMap args) = true ∧
      checkGraphOutputTypes sig body (graphCallIface iface interfaceMap args) declared outputs = true ∧
      checkGraphOutputCoverage declared outputs = true ∧
      (discoverGraphRanking body (graphCallIface iface interfaceMap args)).isSome = true) :
    GraphDemandTypedProgress sig
      (graphCallSemWithInputs (totalizeSem sig sem) callOp body iface interfaceMap outputs) caller root := by
  apply graphCallSemWithInputs_progress_of_body_defined sig (totalizeSem sig sem) callOp body iface interfaceMap
    outputs caller root
  · exact (totalizeSem_progress sig sem hd caller).demand sig _ caller root
  · intro args out ty hargs hty
    obtain ⟨h1, h2, h3, h4⟩ := hchecks args hargs
    exact graph_output_defined_of_checks sig (totalizeSem sig sem) body
      (graphCallIface iface interfaceMap args) declared outputs out ty h1 h2 h3 h4
      (totalizeSem_sound sig sem hsound) (totalizeSem_progress sig sem hd body) (hdecl out ty hty)

/-- A denoted checked output has its declared type. -/
theorem graph_output_typed_of_checks
    (sig : GraphSignatures) (sem : Sem Val) (g : List (GNode Val)) (iface : Str → Option Val)
    (declared : List (Str × Ty)) (outputs : List (GOutput Val)) (name : Str) (ty : Ty) (v : Val)
    (houtputs : checkGraphOutputTypes sig g iface declared outputs = true)
    (hcoverage : checkGraphOutputCoverage declared outputs = true)
    (hsound : GraphSemOutputSound sig sem)
    (htype : declared.lookup name = some ty)
    (hden : DenotesGraphOutput sem g iface outputs name v) : v.hasType ty = true := by
  obtain ⟨output, hfind⟩ := checkGraphOutputCoverage_resolved declared outputs hcoverage name ty htype
  have hs := checkGraphOutputTypes_resolved sig g iface declared outputs houtputs name output ty hfind htype
  obtain ⟨fuel, hev⟩ := hden
  simp only [evalGraphOutput, hfind] at hev
  cases hsrc : output.src with
  | val value =>
    simp only [hsrc, GraphSourceTyped] at hs
    simp [evalSource, hsrc] at hev; subst hev; exact hs
  | iface i =>
    simp only [hsrc, GraphSourceTyped] at hs
    obtain ⟨value, hv, ht⟩ := hs
    simp [evalSource, hsrc, hv] at hev; subst hev; exact ht
  | node n out =>
    simp only [hsrc, GraphSourceTyped] at hs
    obtain ⟨nd, hnode, hout⟩ := hs
    simp only [evalSource, hsrc] at hev
    exact evalNode_output_typed sig sem g iface hsound fuel n out nd ty v hnode hout hev

/-- Soundness of the wrapped call semantics over the totalized base, from the
same decidable body checks. -/
theorem graphCallSemWithInputs_sound_total
    (sig : GraphSignatures) (sem : Sem Val) (callOp : Str)
    (body : List (GNode Val)) (iface : Str → Option Val) (interfaceMap : List (Str × Str))
    (outputs : List (GOutput Val)) (declared : List (Str × Ty))
    (hsound : GraphSemOutputSound sig sem)
    (hdecl : ∀ out ty, sig.outputType callOp out = some ty → declared.lookup out = some ty)
    (hchecks : ∀ args,
      checkGraphOutputTypes sig body (graphCallIface iface interfaceMap args) declared outputs = true ∧
      checkGraphOutputCoverage declared outputs = true) :
    GraphSemOutputSound sig
      (graphCallSemWithInputs (totalizeSem sig sem) callOp body iface interfaceMap outputs) := by
  apply graphCallSemWithInputs_sound sig (totalizeSem sig sem) callOp body iface interfaceMap outputs
    (totalizeSem_sound sig sem hsound)
  intro args out ty v hty hden
  obtain ⟨h2, h3⟩ := hchecks args
  exact graph_output_typed_of_checks sig (totalizeSem sig sem) body
    (graphCallIface iface interfaceMap args) declared outputs out ty v h2 h3
    (totalizeSem_sound sig sem hsound) (hdecl out ty hty) hden

/-- The resolved signatures' output types are the standard evaluator's. -/
theorem resolvedGraphSignatures_outputType_eq (lib : List NodeDef) (op out : Str) :
    (resolvedGraphSignatures lib).outputType op out = stdOutputType lib op out := rfl

/-- The model's standard-node semantics `stdSem` is total on every declared
output whose type has a default: it never gets stuck on typed progress. -/
theorem stdSem_progress (lib : List NodeDef)
    (hd : SigDefaultable (resolvedGraphSignatures lib)) (g : List (GNode Val)) :
    GraphNodeTypedProgress (resolvedGraphSignatures lib) (stdSem lib) g := by
  intro name nd _ args out ty _ _ hty
  obtain ⟨d, hdef⟩ := hd nd.op out ty hty
  have hty' : stdOutputType lib nd.op out = some ty := hty
  unfold stdSem
  cases hs : stdSemPartial lib nd.op args out with
  | some v => exact ⟨v, rfl⟩
  | none => exact ⟨d, by simp [hty', hdef]⟩

/-- Premise-free call progress for the model's standard semantics: for any
implementation body passing the executable checks under every typed
call-argument interface, the graph-call semantics over `stdSem lib` has typed
progress. Only output soundness of the library (a typing fact, proved for the
float subsets) and the absence of custom output types are assumed. -/
theorem graphCallSemWithInputs_progress_stdSem
    (lib : List NodeDef) (callOp : Str)
    (body : List (GNode Val)) (iface : Str → Option Val) (interfaceMap : List (Str × Str))
    (outputs : List (GOutput Val)) (declared : List (Str × Ty))
    (caller : List (GNode Val)) (root : Str)
    (hd : SigDefaultable (resolvedGraphSignatures lib))
    (hsound : GraphSemOutputSound (resolvedGraphSignatures lib) (stdSem lib))
    (hdecl : ∀ out ty, (resolvedGraphSignatures lib).outputType callOp out = some ty →
      declared.lookup out = some ty)
    (hchecks : ∀ args, GraphArgsTyped (resolvedGraphSignatures lib) callOp args →
      checkGraphInputTypes (resolvedGraphSignatures lib) body (graphCallIface iface interfaceMap args) = true ∧
      checkGraphOutputTypes (resolvedGraphSignatures lib) body (graphCallIface iface interfaceMap args)
        declared outputs = true ∧
      checkGraphOutputCoverage declared outputs = true ∧
      (discoverGraphRanking body (graphCallIface iface interfaceMap args)).isSome = true) :
    GraphDemandTypedProgress (resolvedGraphSignatures lib)
      (graphCallSemWithInputs (stdSem lib) callOp body iface interfaceMap outputs) caller root := by
  apply graphCallSemWithInputs_progress_of_body_defined _ (stdSem lib) callOp body iface interfaceMap
    outputs caller root
  · exact (stdSem_progress lib hd caller).demand _ _ caller root
  · intro args out ty hargs hty
    obtain ⟨h1, h2, h3, h4⟩ := hchecks args hargs
    exact graph_output_defined_of_checks _ (stdSem lib) body
      (graphCallIface iface interfaceMap args) declared outputs out ty h1 h2 h3 h4
      hsound (stdSem_progress lib hd body) (hdecl out ty hty)

end MtlxSpec
