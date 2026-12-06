import MtlxSpec.GraphImplementation
namespace MtlxSpec

/-- An untargeted candidate directly names a nodedef, either as a graph or as
an implementation. Multiple candidates are rejected rather than ordered. -/
def implementationCandidates (root : Elem) (defName : Str) : List Elem :=
  root.children.filter fun e =>
    (e.tag == ("nodegraph" : Str) || e.tag == ("implementation" : Str)) &&
      e.attr? "nodedef" == some defName && (e.attrD "target").isEmpty

/-- Resolve a unique direct graph or a unique implementation's graph link.
Only unqualified names, untargeted elements and top-level graphs are modeled. -/
def selectUniqueImplementationGraph (root : Elem) (defName : Str) : Option (Elem × Elem) := do
  let [impl] := implementationCandidates root defName | none
  if impl.tag == ("nodegraph" : Str) then some (impl, impl) else do
    let graphName ← impl.attr? "nodegraph"
    let [graph] := root.children.filter (fun e => e.tag == ("nodegraph" : Str) &&
      e.name == graphName && (e.attrD "target").isEmpty) | none
    pure (impl, graph)

/-- Successful selection identifies exactly one eligible implementation. -/
theorem selectUniqueImplementationGraph_candidate (root : Elem) (defName : Str) (impl graph : Elem)
    (h : selectUniqueImplementationGraph root defName = some (impl, graph)) :
    implementationCandidates root defName = [impl] := by
  unfold selectUniqueImplementationGraph at h
  split at h
  · rename_i heq
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact heq
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨name, _, h⟩ := h
      split at h
      · change some (_, _) = some (impl, graph) at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact heq
      · contradiction
  · contradiction

/-- Construct using the selected direct or linked body and the same checked
flattening algorithm. -/
def tryFlattenUniqueImplementation (lib : List NodeDef) (root : Elem) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) : Option (List (GNode Val) × List (GOutput Val)) := do
  let call ← findNode caller callName
  let defn ← lib.find? (·.name == call.op)
  let (_, graph) ← selectUniqueImplementationGraph root defn.name
  let body ← buildDirectGraphBody lib root graph defn
  tryFlattenCallWithCoverage lib iface caller callName body.nodes body.interfaceMap body.outputs callerOutputs declared

/-- Success supplies the actual selected and built graph plus the existing
checked flattening witness. -/
theorem tryFlattenUniqueImplementation_sound (lib : List NodeDef) (root : Elem) (iface : Str → Option Val)
    (caller : List (GNode Val)) (callName : Str) (callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty)) (nodes : List (GNode Val)) (outputs : List (GOutput Val))
    (h : tryFlattenUniqueImplementation lib root iface caller callName callerOutputs declared = some (nodes, outputs)) :
    ∃ call defn impl graph body, findNode caller callName = some call ∧
      lib.find? (·.name == call.op) = some defn ∧ selectUniqueImplementationGraph root defn.name = some (impl, graph) ∧
      buildDirectGraphBody lib root graph defn = some body ∧
      tryFlattenCallWithCoverage lib iface caller callName body.nodes body.interfaceMap body.outputs callerOutputs declared =
        some (nodes, outputs) := by
  unfold tryFlattenUniqueImplementation at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨call, hc, defn, hd, ⟨impl, graph⟩, hg, body, hb, hr⟩ := h
  exact ⟨call, defn, impl, graph, body, hc, hd, hg, hb, hr⟩
end MtlxSpec
