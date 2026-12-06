import MtlxSpec.GraphBodyCheck
namespace MtlxSpec

/-- Check a body source using caller input signatures for mapped interfaces. -/
def checkMappedBodySource (sig : GraphSignatures) (caller : List (GNode Val))
    (iface : Str → Option Val) (call : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (src : Src Val) (ty : Ty) : Bool :=
  match src with
  | .iface name =>
    match interfaceMap.lookup name with
    | none => false
    | some key =>
      match call.ins.lookup key, sig.inputType call.op key with
      | some actual, some actualTy => decide (actualTy = ty) && checkGraphSource sig caller iface actual ty
      | _, _ => false
  | _ => checkGraphSource sig body (fun _ => none) src ty

/-- Semantic interpretation of a checked source across the call boundary. -/
def MappedBodySourceTyped (sig : GraphSignatures) (caller : List (GNode Val))
    (iface : Str → Option Val) (call : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (src : Src Val) (ty : Ty) : Prop :=
  match src with
  | .iface name => ∃ key actual, interfaceMap.lookup name = some key ∧
      call.ins.lookup key = some actual ∧ sig.inputType call.op key = some ty ∧
      GraphSourceTyped sig caller iface actual ty
  | _ => GraphSourceTyped sig body (fun _ => none) src ty

theorem checkMappedBodySource_iff (sig : GraphSignatures) (caller : List (GNode Val))
    (iface : Str → Option Val) (call : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (src : Src Val) (ty : Ty) :
    checkMappedBodySource sig caller iface call body interfaceMap src ty = true ↔
      MappedBodySourceTyped sig caller iface call body interfaceMap src ty := by
  cases src with
  | val v => exact checkGraphSource_iff sig body (fun _ => none) (.val v) ty
  | node n out => exact checkGraphSource_iff sig body (fun _ => none) (.node n out) ty
  | iface name =>
    simp only [checkMappedBodySource, MappedBodySourceTyped]
    cases hm : interfaceMap.lookup name with
    | none => simp
    | some key =>
      cases hc : call.ins.lookup key with
      | none => simp [hc]
      | some actual =>
        cases ht : sig.inputType call.op key with
        | none => simp [hc, ht]
        | some actualTy =>
          simp [hc, ht, checkGraphSource_iff]

def checkMappedBodyBinding (sig : GraphSignatures) (caller : List (GNode Val))
    (iface : Str → Option Val) (call : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (nd : GNode Val) (binding : Str × Src Val) : Bool :=
  match sig.inputType nd.op binding.1 with
  | none => false
  | some ty => checkMappedBodySource sig caller iface call body interfaceMap binding.2 ty

/-- Check body bindings and outputs against operation signatures. Each stored
body output is checked against the selected call operation's output type. -/
def checkMappedBodyTypes (sig : GraphSignatures) (caller : List (GNode Val))
    (iface : Str → Option Val) (call : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val)) : Bool :=
  (body.all fun nd => nd.ins.all (checkMappedBodyBinding sig caller iface call body interfaceMap nd)) &&
  (outputs.all fun out => match sig.outputType call.op out.name with
    | none => false
    | some ty => checkMappedBodySource sig caller iface call body interfaceMap out.src ty)

theorem checkMappedBodyBinding_iff (sig : GraphSignatures) (caller : List (GNode Val))
    (iface : Str → Option Val) (call : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (nd : GNode Val) (binding : Str × Src Val) :
    checkMappedBodyBinding sig caller iface call body interfaceMap nd binding = true ↔
      ∃ ty, sig.inputType nd.op binding.1 = some ty ∧
        MappedBodySourceTyped sig caller iface call body interfaceMap binding.2 ty := by
  cases hi : sig.inputType nd.op binding.1 with
  | none => simp [checkMappedBodyBinding, hi]
  | some ty => simp [checkMappedBodyBinding, hi, checkMappedBodySource_iff]

theorem checkMappedBodyTypes_iff (sig : GraphSignatures) (caller : List (GNode Val))
    (iface : Str → Option Val) (call : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val)) :
    checkMappedBodyTypes sig caller iface call body interfaceMap outputs = true ↔
      (∀ nd ∈ body, ∀ binding ∈ nd.ins, ∃ ty, sig.inputType nd.op binding.1 = some ty ∧
        MappedBodySourceTyped sig caller iface call body interfaceMap binding.2 ty) ∧
      (∀ out ∈ outputs, ∃ ty, sig.outputType call.op out.name = some ty ∧
        MappedBodySourceTyped sig caller iface call body interfaceMap out.src ty) := by
  simp only [checkMappedBodyTypes, Bool.and_eq_true, List.all_eq_true, checkMappedBodyBinding_iff]
  constructor
  · rintro ⟨hinputs, houtputs⟩
    refine ⟨hinputs, ?_⟩
    intro out ho
    have h' := houtputs out ho
    cases ht : sig.outputType call.op out.name with
    | none => simp [ht] at h'
    | some ty => exact ⟨ty, rfl, (checkMappedBodySource_iff _ _ _ _ _ _ _ _).mp (by simpa [ht] using h')⟩
  · rintro ⟨hinputs, houtputs⟩
    refine ⟨hinputs, ?_⟩
    intro out ho
    obtain ⟨ty, ht, hs⟩ := houtputs out ho
    simp only [ht]
    exact (checkMappedBodySource_iff _ _ _ _ _ _ _ _).mpr hs

/-- Type-checked variant of the structurally checked flattening step. -/
def tryFlattenCallWithTypedBody (sig : GraphSignatures) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (bodyOutputs callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) : Option (List (GNode Val) × List (GOutput Val)) := do
  let callNode ← findNode caller callName
  if checkMappedBodyTypes sig caller iface callNode body interfaceMap bodyOutputs then
    tryFlattenCallWithBodyCheck sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared
  else none

theorem tryFlattenCallWithTypedBody_sound (sig : GraphSignatures) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (bodyOutputs callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) (nodes : List (GNode Val)) (outputs : List (GOutput Val))
    (h : tryFlattenCallWithTypedBody sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared =
      some (nodes, outputs)) :
    (∃ callNode, findNode caller callName = some callNode ∧
      checkMappedBodyTypes sig caller iface callNode body interfaceMap bodyOutputs = true) ∧
    tryFlattenCallWithBodyCheck sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared =
      some (nodes, outputs) := by
  unfold tryFlattenCallWithTypedBody at h
  cases hf : findNode caller callName with
  | none => simp [hf] at h
  | some nd =>
    simp only [hf] at h
    change (if checkMappedBodyTypes sig caller iface nd body interfaceMap bodyOutputs then
      tryFlattenCallWithBodyCheck sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared
      else none) = some (nodes, outputs) at h
    split at h
    · rename_i hc
      exact ⟨⟨nd, rfl, hc⟩, h⟩
    · simp at h

end MtlxSpec
