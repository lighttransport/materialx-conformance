import MtlxSpec.GraphSequence
import MtlxSpec.GraphAcyclic
namespace MtlxSpec
variable {V : Type}

def flattenFreshPrefix (g : List (GNode V)) : Str :=
  List.replicate ((g.map (fun nd => nd.name.length)).sum + 1) '_'

def flattenFreshName (g : List (GNode V)) (name : Str) : Str :=
  flattenFreshPrefix g ++ 'c' :: name

def flattenMissingName (g : List (GNode V)) : Str :=
  flattenFreshPrefix g ++ ['m']

theorem flattenFreshName_injective (g : List (GNode V)) : Function.Injective (flattenFreshName g) := by
  intro a b h
  have h' := List.append_cancel_left h
  exact List.cons.inj h' |>.2

theorem graphName_length_lt_prefix (g : List (GNode V)) (nd : GNode V) (hnd : nd ∈ g) :
    nd.name.length < (flattenFreshPrefix g).length := by
  have h : nd.name.length ≤ (g.map (fun node => node.name.length)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨nd, hnd, rfl⟩)
  simp only [flattenFreshPrefix, List.length_replicate]
  omega

theorem flattenFreshName_fresh (g : List (GNode V)) (nd : GNode V) (hnd : nd ∈ g) (name : Str) :
    nd.name ≠ flattenFreshName g name := by
  intro heq
  have h := graphName_length_lt_prefix g nd hnd
  have hl := congrArg List.length heq
  simp only [flattenFreshName, List.length_append, List.length_cons] at hl
  omega

theorem flattenMissingName_fresh (g : List (GNode V)) (nd : GNode V) (hnd : nd ∈ g) :
    nd.name ≠ flattenMissingName g := by
  intro heq
  have h := graphName_length_lt_prefix g nd hnd
  have hl := congrArg List.length heq
  simp only [flattenMissingName, List.length_append, List.length_cons, List.length_nil] at hl
  omega

theorem flattenFreshName_ne_missing (g : List (GNode V)) (name : Str) :
    flattenFreshName g name ≠ flattenMissingName g := by
  intro heq
  simp only [flattenFreshName, flattenMissingName] at heq
  have h := List.append_cancel_left heq
  simp at h

/-- Acyclic, source-bound callers need no supplied rank or freshness witness
for a repeated-operation flattening step. Semantic progress and body/output
conditions remain explicit. -/
theorem VerifiedPortFlattenStep.retainSameOp_acyclic_fresh
    (iface : Str → Option Val) (sem : Sem Val) (callOp : Str)
    (caller : List (GNode Val)) (callNode : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val))
    (callerOutputs : List (GOutput Val))
    (hfind : findNode caller callNode.name = some callNode) (hop : callNode.op = callOp)
    (hbodyNonCall : ∀ n nd, findNode body n = some nd → nd.op ≠ callOp)
    (hu : UniqueNodeDefinitions caller) (bound : GraphSourcesBound caller iface)
    (acyclic : ∀ name, ¬ GraphUpstream caller name name)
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
        flattenCallPorts callNode.name (flattenFreshName caller) interfaceMap callNode.ins outputs
          (flattenMissingName caller) caller body,
        rewriteCallPortOutputs callNode.name
          (graphCallOutputRoute outputs (flattenFreshName caller)
            (graphCallSourceMap interfaceMap callNode.ins) (flattenMissingName caller)) callerOutputs⟩ := by
  apply VerifiedPortFlattenStep.retainSameOp_ranked iface sem callOp caller callNode body
    interfaceMap outputs (flattenFreshName caller) (flattenMissingName caller) (upstreamRank caller)
    callerOutputs hfind hop hbodyNonCall (flattenFreshName_injective caller)
  · intro nd hnd _ n
    exact flattenFreshName_fresh caller nd hnd n
  · intro nd hnd _
    exact flattenMissingName_fresh caller nd hnd
  · intro nd _
    exact flattenFreshName_ne_missing caller nd.name
  · exact upstreamRank_wellRanked caller iface hu bound acyclic
  · exact hsem
  · exact houtputs

end MtlxSpec
