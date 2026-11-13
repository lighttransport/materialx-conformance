import MtlxSpec.GraphFlattenCheck
namespace MtlxSpec

/-- Look up a body interface in the explicit map and the selected call inputs. -/
def bodyInterfaceSource (callInputs : List (Str × Src Val)) (interfaceMap : List (Str × Str))
    (name : Str) : Option (Src Val) := do
  let key ← interfaceMap.lookup name
  callInputs.lookup key

/-- Check that a body source can be routed to a literal, mapped call input, or
an existing body node. The source's value type is a separate obligation. -/
def checkBodySource (body : List (GNode Val)) (callInputs : List (Str × Src Val))
    (interfaceMap : List (Str × Str)) (source : Src Val) : Bool :=
  match source with
  | .val _ => true
  | .iface name => (bodyInterfaceSource callInputs interfaceMap name).isSome
  | .node name _ => (findNode body name).isSome

def BodySourceBound (body : List (GNode Val)) (callInputs : List (Str × Src Val))
    (interfaceMap : List (Str × Str)) (source : Src Val) : Prop :=
  match source with
  | .val _ => True
  | .iface name => ∃ key src, interfaceMap.lookup name = some key ∧ callInputs.lookup key = some src
  | .node name _ => ∃ nd, findNode body name = some nd

theorem checkBodySource_iff (body : List (GNode Val)) (callInputs : List (Str × Src Val))
    (interfaceMap : List (Str × Str)) (source : Src Val) :
    checkBodySource body callInputs interfaceMap source = true ↔
      BodySourceBound body callInputs interfaceMap source := by
  cases source with
  | val v => simp [checkBodySource, BodySourceBound]
  | iface n =>
    simp [checkBodySource, BodySourceBound, bodyInterfaceSource, Option.isSome_iff_exists, Option.bind_eq_some_iff]
    aesop
  | node n out => simp [checkBodySource, BodySourceBound, Option.isSome_iff_exists]

/-- Supply a placeholder for each explicitly mapped body interface; only
presence is used by rank discovery, never the placeholder's type or value. -/
def bodyRankIface (callInputs : List (Str × Src Val)) (interfaceMap : List (Str × Str))
    (name : Str) : Option Val :=
  (bodyInterfaceSource callInputs interfaceMap name).map fun _ => .num 0

def checkFlattenBody (body : List (GNode Val)) (callInputs : List (Str × Src Val))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val)) : Bool :=
  (body.all fun nd => nd.ins.all fun p => checkBodySource body callInputs interfaceMap p.2) &&
  (outputs.all fun out => checkBodySource body callInputs interfaceMap out.src) &&
  (discoverGraphRanking body (bodyRankIface callInputs interfaceMap)).isSome

/-- A passing check implies every stored body input and output is routable. -/
theorem checkFlattenBody_sources (body : List (GNode Val)) (callInputs : List (Str × Src Val))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val))
    (h : checkFlattenBody body callInputs interfaceMap outputs = true) :
    (∀ nd ∈ body, ∀ p ∈ nd.ins, BodySourceBound body callInputs interfaceMap p.2) ∧
    (∀ out ∈ outputs, BodySourceBound body callInputs interfaceMap out.src) := by
  simp only [checkFlattenBody, Bool.and_eq_true, List.all_eq_true] at h
  constructor
  · intro nd hn p hp
    exact (checkBodySource_iff body callInputs interfaceMap p.2).mp (h.1.1 nd hn p hp)
  · intro out ho
    exact (checkBodySource_iff body callInputs interfaceMap out.src).mp (h.1.2 out ho)

/-- A passing check also excludes first-match body dependency cycles. -/
theorem checkFlattenBody_acyclic (body : List (GNode Val)) (callInputs : List (Str × Src Val))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val))
    (h : checkFlattenBody body callInputs interfaceMap outputs = true) :
    ∀ name, ¬ GraphUpstream body name name := by
  simp only [checkFlattenBody, Bool.and_eq_true] at h
  cases hr : discoverGraphRanking body (bodyRankIface callInputs interfaceMap) with
  | none => simp [hr] at h
  | some rank => exact discoverGraphRanking_no_cycle body _ rank hr

def tryFlattenCallWithBodyCheck (sig : GraphSignatures) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (bodyOutputs callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) : Option (List (GNode Val) × List (GOutput Val)) := do
  let callNode ← findNode caller callName
  if checkFlattenBody body callNode.ins interfaceMap bodyOutputs then
    tryFlattenCall sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared
  else none

theorem tryFlattenCallWithBodyCheck_subsumes (sig : GraphSignatures) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (bodyOutputs callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) (nodes : List (GNode Val)) (outputs : List (GOutput Val))
    (h : tryFlattenCallWithBodyCheck sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared =
      some (nodes, outputs)) :
    tryFlattenCall sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared =
      some (nodes, outputs) := by
  unfold tryFlattenCallWithBodyCheck at h
  cases hf : findNode caller callName with
  | none => simp [hf] at h
  | some nd =>
    simp only [hf] at h
    change (if checkFlattenBody body nd.ins interfaceMap bodyOutputs then
      tryFlattenCall sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared else none) =
        some (nodes, outputs) at h
    split at h
    · exact h
    · simp at h

/-- Success certifies the selected call's body bindings and dependency check. -/
theorem tryFlattenCallWithBodyCheck_body (sig : GraphSignatures) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (bodyOutputs callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) (nodes : List (GNode Val)) (outputs : List (GOutput Val))
    (h : tryFlattenCallWithBodyCheck sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared =
      some (nodes, outputs)) :
    ∃ callNode, findNode caller callName = some callNode ∧
      checkFlattenBody body callNode.ins interfaceMap bodyOutputs = true := by
  unfold tryFlattenCallWithBodyCheck at h
  cases hf : findNode caller callName with
  | none => simp [hf] at h
  | some nd =>
    simp only [hf] at h
    change (if checkFlattenBody body nd.ins interfaceMap bodyOutputs then
      tryFlattenCall sig iface caller callName body interfaceMap bodyOutputs callerOutputs declared else none) =
        some (nodes, outputs) at h
    split at h
    · rename_i hc
      exact ⟨nd, rfl, hc⟩
    · simp at h

end MtlxSpec
