import MtlxSpec.GraphCoverage
namespace MtlxSpec

/-- Select the sole untargeted direct nodegraph whose nodedef attribute is the
exact selected definition name. Ambiguity is rejected; target selection,
namespaces and linked implementation elements are outside this subset. -/
def selectDirectNodeGraph (root : Elem) (defName : Str) : Option Elem :=
  match root.children.filter (fun e => e.tag == ("nodegraph" : Str) &&
      e.attr? "nodedef" == some defName && (e.attrD "target").isEmpty) with
  | [graph] => some graph
  | _ => none

theorem selectDirectNodeGraph_member (root : Elem) (defName : Str) (graph : Elem)
    (h : selectDirectNodeGraph root defName = some graph) :
    graph ∈ root.children ∧ graph.tag = "nodegraph" ∧ graph.attr? "nodedef" = some defName ∧
      (graph.attrD "target").isEmpty = true := by
  unfold selectDirectNodeGraph at h
  split at h
  · rename_i heq
    cases h
    have hm : graph ∈ root.children.filter (fun e => e.tag == ("nodegraph" : Str) &&
        e.attr? "nodedef" == some defName && (e.attrD "target").isEmpty) := by rw [heq]; simp
    have hm := List.mem_filter.mp hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact ⟨hm.1, hm.2.1.1, hm.2.1.2, hm.2.2⟩
  · contradiction

/-- Inputs accepted by the direct adapter use one supported source form.
An absent source is allowed because `buildGraph` may supply a nodedef default. -/
def directInputSupported (input : Elem) : Bool :=
  (input.attr? "channels").isNone && (input.attr? "nodegraph").isNone &&
  match input.attr? "interfacename", input.attr? "nodename", input.attr? "value", input.attr? "output" with
  | none, none, none, none => true
  | some _, none, none, none => true
  | none, some _, none, _ => true
  | none, none, some _, none => true
  | _, _, _, _ => false

/-- Reject authored ports the graph builder would discard or shadow. -/
def directNodeSupported (lib : List NodeDef) (root graph node : Elem) : Bool :=
  match resolveRef lib (NodeInst.ofElem node [graph, root]) with
  | none => false
  | some nd =>
    let inputs := node.childrenOf "input"
    (node.attrD "type" == nd.outType lib) &&
      decide ((inputs.map Elem.name).Nodup) &&
      inputs.all (fun input => directInputSupported input &&
        (activeInputs lib lib.length nd).any (fun port =>
          port.name == input.name && port.ty == input.attrD "type"))

/-- Parse the supported direct source forms of a nodegraph output. -/
def graphOutputOfElem (output : Elem) : Option (GOutput Val) := do
  if (output.attr? "channels").isSome then none else
  let source ← match output.attr? "interfacename", output.attr? "nodename", output.attr? "nodegraph", output.attr? "value" with
    | some i, none, none, none => some (.iface i)
    | none, some n, none, none => some (.node n ((output.attr? "output").getD "out"))
    | none, none, none, some value => (parseValue (Ty.ofString (String.ofList (output.attrD "type"))) value).map .val
    | _, _, _, _ => none
  pure ⟨output.name, source⟩

structure DirectGraphBody where
  nodes : List (GNode Val)
  interfaceMap : List (Str × Str)
  outputs : List (GOutput Val)

/-- Build a direct graph only if every syntactic node was resolved and every
output uses a supported source. Defaults come from `buildGraph`. -/
def buildDirectGraphBody (lib : List NodeDef) (root graph : Elem) (defn : NodeDef) : Option DirectGraphBody := do
  let syntaxNodes := graph.children.filter isNodeElem
  if !(syntaxNodes.all (directNodeSupported lib root graph)) then none else
  let nodes := buildGraph lib graph.children [graph, root]
  if nodes.length != syntaxNodes.length then none else
    let outputElems := graph.childrenOf "output"
    if !(decide ((outputElems.map Elem.name).Nodup)) ||
        !(outputElems.all fun output => (activeOutputs lib lib.length defn).any fun port =>
          port.name == output.name && port.ty == output.attrD "type") then none else
    let outputs ← allSome graphOutputOfElem outputElems
    pure ⟨nodes, (activeInputs lib lib.length defn).map fun p => (p.name, p.name), outputs⟩

/-- Select and build an untargeted implementation directly from the supplied
document, then run the checked flattening constructor. -/
def tryFlattenDirectImplementation (lib : List NodeDef) (root : Elem) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) : Option (List (GNode Val) × List (GOutput Val)) := do
  let call ← findNode caller callName
  let defn ← lib.find? (·.name == call.op)
  let graph ← selectDirectNodeGraph root defn.name
  let body ← buildDirectGraphBody lib root graph defn
  tryFlattenCallWithCoverage lib iface caller callName body.nodes body.interfaceMap body.outputs callerOutputs declared

/-- A returned construction comes from a uniquely selected graph and the
existing checked flattening procedure. -/
theorem tryFlattenDirectImplementation_sound (lib : List NodeDef) (root : Elem) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) (nodes : List (GNode Val)) (outputs : List (GOutput Val))
    (h : tryFlattenDirectImplementation lib root iface caller callName callerOutputs declared = some (nodes, outputs)) :
    ∃ call defn graph body, findNode caller callName = some call ∧
      lib.find? (·.name == call.op) = some defn ∧ selectDirectNodeGraph root defn.name = some graph ∧
      buildDirectGraphBody lib root graph defn = some body ∧
      tryFlattenCallWithCoverage lib iface caller callName body.nodes body.interfaceMap body.outputs callerOutputs declared =
        some (nodes, outputs) := by
  unfold tryFlattenDirectImplementation at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨call, hc, defn, hd, graph, hg, body, hb, hr⟩
  exact ⟨call, defn, graph, body, hc, hd, hg, hb, hr⟩
end MtlxSpec
