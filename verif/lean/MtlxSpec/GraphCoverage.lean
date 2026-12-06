import MtlxSpec.GraphBodyTyping
namespace MtlxSpec

/-- GNode inputs are resolved bindings, so even defaulted nodedef inputs must
be present by this stage. Missing definitions and bindings are rejected. -/
def checkNodeInputCoverage (lib : List NodeDef) (node : GNode Val) : Bool :=
  match lib.find? (·.name == node.op) with
  | none => false
  | some defn => (activeInputs lib lib.length defn).all fun port => (node.ins.lookup port.name).isSome

def checkGraphInputCoverage (lib : List NodeDef) (nodes : List (GNode Val)) : Bool :=
  nodes.all (checkNodeInputCoverage lib)

theorem checkNodeInputCoverage_iff (lib : List NodeDef) (node : GNode Val) :
    checkNodeInputCoverage lib node = true ↔
      ∃ defn, lib.find? (·.name == node.op) = some defn ∧
        ∀ port ∈ activeInputs lib lib.length defn, ∃ src, node.ins.lookup port.name = some src := by
  cases hd : lib.find? (·.name == node.op) with
  | none => simp [checkNodeInputCoverage, hd]
  | some defn => simp [checkNodeInputCoverage, hd, List.all_eq_true, Option.isSome_iff_exists]

theorem checkGraphInputCoverage_iff (lib : List NodeDef) (nodes : List (GNode Val)) :
    checkGraphInputCoverage lib nodes = true ↔
      ∀ node ∈ nodes, ∃ defn, lib.find? (·.name == node.op) = some defn ∧
        ∀ port ∈ activeInputs lib lib.length defn, ∃ src, node.ins.lookup port.name = some src := by
  simp [checkGraphInputCoverage, List.all_eq_true, checkNodeInputCoverage_iff]

/-- Check body and caller resolved input coverage, and every inherited output
of the selected call definition. Output and input typing are checked by the
underlying typed-body constructor. -/
def tryFlattenCallWithCoverage (lib : List NodeDef) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (bodyOutputs callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) : Option (List (GNode Val) × List (GOutput Val)) := do
  let call ← findNode caller callName
  let defn ← lib.find? (·.name == call.op)
  if checkGraphInputCoverage lib caller && checkGraphInputCoverage lib body &&
      checkGraphOutputCoverage (nodeDefOutputDeclarations lib defn) bodyOutputs then
    tryFlattenCallWithTypedBody (resolvedGraphSignatures lib) iface caller callName body
      interfaceMap bodyOutputs callerOutputs declared
  else none

theorem tryFlattenCallWithCoverage_sound (lib : List NodeDef) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (bodyOutputs callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) (nodes : List (GNode Val)) (outputs : List (GOutput Val))
    (h : tryFlattenCallWithCoverage lib iface caller callName body interfaceMap bodyOutputs callerOutputs declared =
      some (nodes, outputs)) :
    ∃ call defn, findNode caller callName = some call ∧ lib.find? (·.name == call.op) = some defn ∧
      checkGraphInputCoverage lib caller = true ∧ checkGraphInputCoverage lib body = true ∧
      checkGraphOutputCoverage (nodeDefOutputDeclarations lib defn) bodyOutputs = true ∧
      tryFlattenCallWithTypedBody (resolvedGraphSignatures lib) iface caller callName body
        interfaceMap bodyOutputs callerOutputs declared = some (nodes, outputs) := by
  unfold tryFlattenCallWithCoverage at h
  cases hc : findNode caller callName with
  | none => simp [hc] at h
  | some call =>
    cases hd : lib.find? (·.name == call.op) with
    | none => simp [hc, hd] at h
    | some defn =>
      simp only [hc, Option.bind_eq_bind, Option.bind_some, hd] at h
      split at h
      · rename_i hchecks
        simp only [Bool.and_eq_true] at hchecks
        exact ⟨call, defn, rfl, hd, hchecks.1.1, hchecks.1.2, hchecks.2, h⟩
      · simp at h

/-- Every declared output of the selected definition is routed on success,
including inherited declarations. -/
theorem tryFlattenCallWithCoverage_output (lib : List NodeDef) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (bodyOutputs callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) (nodes : List (GNode Val)) (outputs : List (GOutput Val))
    (h : tryFlattenCallWithCoverage lib iface caller callName body interfaceMap bodyOutputs callerOutputs declared =
      some (nodes, outputs)) :
    ∃ call defn, findNode caller callName = some call ∧ lib.find? (·.name == call.op) = some defn ∧
      ∀ name ty, (resolvedGraphSignatures lib).outputType call.op name = some ty →
        ∃ out, findGraphOutput bodyOutputs name = some out := by
  obtain ⟨call, defn, hc, hd, _, _, hcover, _⟩ :=
    tryFlattenCallWithCoverage_sound lib iface caller callName body interfaceMap bodyOutputs callerOutputs
      declared nodes outputs h
  refine ⟨call, defn, hc, hd, ?_⟩
  intro name ty ht
  apply checkGraphOutputCoverage_resolved (nodeDefOutputDeclarations lib defn) bodyOutputs hcover name ty
  rw [nodeDefOutputDeclarations_lookup lib call.op defn hd]
  exact ht
end MtlxSpec
