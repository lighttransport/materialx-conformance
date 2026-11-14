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

/-- The resolved signatures' output types are the standard evaluator's. -/
theorem resolvedGraphSignatures_outputType_eq (lib : List NodeDef) (op out : Str) :
    (resolvedGraphSignatures lib).outputType op out = stdOutputType lib op out := rfl

/-- `stdSem` is the generic sound totalization of the partial evaluator. -/
theorem stdSem_eq_totalizeSem (lib : List NodeDef) :
    stdSem lib = totalizeSem (resolvedGraphSignatures lib) (stdSemPartial lib) := by
  funext op args out
  rfl

/-- The model's standard-node semantics `stdSem` is output-sound for every
library, unconditionally. -/
theorem stdSem_sound (lib : List NodeDef) :
    GraphSemOutputSound (resolvedGraphSignatures lib) (stdSem lib) := by
  rw [stdSem_eq_totalizeSem]
  exact totalizeSem_sound _ _

/-- The model's standard-node semantics `stdSem` is total on every declared
output whose type has a default: it never gets stuck on typed progress. -/
theorem stdSem_progress (lib : List NodeDef)
    (hd : SigDefaultable (resolvedGraphSignatures lib)) (g : List (GNode Val)) :
    GraphNodeTypedProgress (resolvedGraphSignatures lib) (stdSem lib) g := by
  rw [stdSem_eq_totalizeSem]
  exact totalizeSem_progress _ _ hd g

/-- Premise-free call progress for the model's standard semantics: for any
implementation body passing the executable checks under every typed
call-argument interface, the graph-call semantics over `stdSem lib` has typed
progress. Only decidable checks and the absence of custom output types are
assumed; output soundness of `stdSem` is proved (`stdSem_sound`). -/
theorem graphCallSemWithInputs_progress_stdSem
    (lib : List NodeDef) (callOp : Str)
    (body : List (GNode Val)) (iface : Str → Option Val) (interfaceMap : List (Str × Str))
    (outputs : List (GOutput Val)) (declared : List (Str × Ty))
    (caller : List (GNode Val)) (root : Str)
    (hd : SigDefaultable (resolvedGraphSignatures lib))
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
      (stdSem_sound lib) (stdSem_progress lib hd body) (hdecl out ty hty)

end MtlxSpec
