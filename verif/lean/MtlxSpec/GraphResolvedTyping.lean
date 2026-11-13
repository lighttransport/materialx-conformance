import MtlxSpec.GraphTyping
import MtlxSpec.Eval

/-!
# Resolved MaterialX signatures and literal input types

SPEC: MaterialX.Specification.md L134-235, L611-625, L950-972, L987-1020
These definitions connect the typed graph contracts to the same resolved
nodedefs and inherited port lists used by `buildGraph` and `stdSem`.
Connections and operation contracts remain separate obligations.
-/
namespace MtlxSpec

/-- The modeled standard float-add node is total for two correctly bound
float values; the result is the exact rational sum. -/
theorem stdNode_float_add_typed (x y : ℚ) :
    stdNode "add" "float" [("in1", .num x), ("in2", .num y)] "out" =
      some (.num (x + y)) := by
  simp [stdNode, Val.chans, bzip, mkVal, List.lookup]

/-- Any successful float-valued standard addition has a float result, even
when the caller supplies malformed or unexpectedly shaped arguments. -/
theorem stdNode_float_add_output_sound (args : List (Str × Val)) (out : Str) (value : Val)
    (h : stdNode "add" "float" args out = some value) : value.hasType .float = true := by
  simp only [stdNode, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases r with
  | nil => simp [mkVal] at h
  | cons head tail =>
    cases tail with
    | nil =>
      simp [mkVal] at h
      subst value
      rfl
    | cons other rest => simp [mkVal] at h

/-- Port types from the same first-match nodedef and inheritance lookup used
by graph construction and standard-node evaluation. -/
def resolvedGraphSignatures (lib : List NodeDef) : GraphSignatures where
  inputType := fun op key => do
    let nd ← lib.find? (·.name == op)
    let port ← lookupPort (activeInputs lib lib.length nd) key
    pure (Ty.ofString (String.ofList port.ty))
  outputType := fun op key => do
    let nd ← lib.find? (·.name == op)
    let port ← lookupPort (activeOutputs lib lib.length nd) key
    pure (Ty.ofString (String.ofList port.ty))

/-- A first-match resolved input port supplies its declared type to the
graph signature, including inherited ports. -/
theorem resolvedGraphSignatures_input (lib : List NodeDef) (op key : Str)
    (nd : NodeDef) (port : Port) (hnd : lib.find? (·.name == op) = some nd)
    (hport : lookupPort (activeInputs lib lib.length nd) key = some port) :
    (resolvedGraphSignatures lib).inputType op key = some (Ty.ofString (String.ofList port.ty)) := by
  simp [resolvedGraphSignatures, hnd, hport]

/-- A first-match resolved output port supplies its declared type to the
graph signature, including inherited and multi-output definitions. -/
theorem resolvedGraphSignatures_output (lib : List NodeDef) (op key : Str)
    (nd : NodeDef) (port : Port) (hnd : lib.find? (·.name == op) = some nd)
    (hport : lookupPort (activeOutputs lib lib.length nd) key = some port) :
    (resolvedGraphSignatures lib).outputType op key = some (Ty.ofString (String.ofList port.ty)) := by
  simp [resolvedGraphSignatures, hnd, hport]

/-- When an authored input or its inherited/default port resolves to a
literal, parsing guarantees the literal has the port's declared type. -/
theorem inputSrc_literal_typed (e : Elem) (p : Port) (value : Val)
    (h : inputSrc e p = some (.val value)) :
    value.hasType (Ty.ofString (String.ofList p.ty)) = true := by
  unfold inputSrc at h
  split at h
  next i hi =>
    split at h
    all_goals
      first
      | cases h
      | (rename_i hv; obtain ⟨s, hs, hv'⟩ := Option.map_eq_some_iff.mp h;
         cases hv'; first
         | exact parseValue_hasType _ _ _ hs
         | (obtain ⟨text, _, hp⟩ := Option.bind_eq_some_iff.mp hs;
            exact parseValue_hasType _ text _ hp))
  next hi =>
    obtain ⟨s, hs, hv⟩ := Option.map_eq_some_iff.mp h
    cases hv
    obtain ⟨text, _, hp⟩ := Option.bind_eq_some_iff.mp hs
    exact parseValue_hasType _ text _ hp

/-- Reference resolution selects a definition from the supplied library. -/
theorem resolveRef_mem (lib : List NodeDef) (inst : NodeInst) (nd : NodeDef)
    (h : resolveRef lib inst = some nd) : nd ∈ lib := by
  unfold resolveRef at h
  cases hn : inst.nodedef with
  | some name =>
    simp only [hn] at h
    unfold findNamed at h
    rcases Option.or_eq_some_iff.mp h with hfirst | ⟨_, hsecond⟩
    · exact List.mem_of_find?_eq_some hfirst
    · exact List.mem_of_find?_eq_some hsecond
  | none =>
    simp only [hn] at h
    have hc : nd ∈ exactCandidates lib inst := by
      cases he : exactCandidates lib inst with
      | nil => simp [he] at h
      | cons first rest =>
        simp [he] at h
        subst nd
        simp
    have hc' : nd ∈ candidates lib inst := (List.mem_filter.mp hc).1
    unfold candidates at hc'
    obtain ⟨xs, hxs, hnd⟩ := List.mem_flatten.mp hc'
    obtain ⟨key, _, hkey⟩ := List.mem_map.mp hxs
    subst xs
    exact (List.mem_filter.mp hnd).1

/-- A library has unambiguous definition lookup if same-named entries agree. -/
def UniqueNodeDefinitionsByName (lib : List NodeDef) : Prop :=
  ∀ a ∈ lib, ∀ b ∈ lib, a.name = b.name → a = b

/-- A duplicate-free list of nodedef names gives unambiguous lookup. -/
theorem uniqueNodeDefinitionsByName_of_nodup (lib : List NodeDef)
    (hn : (lib.map NodeDef.name).Nodup) : UniqueNodeDefinitionsByName lib := by
  induction lib with
  | nil => simp [UniqueNodeDefinitionsByName]
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    intro a ha b hb hab
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact False.elim (hn.1 (by apply List.mem_map.mpr; exact ⟨b, hb, hab.symm⟩))
    · exact False.elim (hn.1 (by apply List.mem_map.mpr; exact ⟨a, ha, hab⟩))
    · exact ih hn.2 a ha b hb hab

/-- Unique nodedef names ensure the evaluator retrieves the very definition
selected by reference resolution. -/
theorem resolveRef_name_coherent (lib : List NodeDef) (inst : NodeInst) (nd : NodeDef)
    (hu : UniqueNodeDefinitionsByName lib) (h : resolveRef lib inst = some nd) :
    lib.find? (·.name == nd.name) = some nd := by
  have hmem := resolveRef_mem lib inst nd h
  cases hf : lib.find? (·.name == nd.name) with
  | none =>
    have hn := List.find?_eq_none.mp hf nd hmem
    exact False.elim (hn (by simp))
  | some found =>
    have hm := List.mem_of_find?_eq_some hf
    have hname : found.name = nd.name := by simpa using List.find?_some hf
    have heq : found = nd := hu found hm nd hmem hname
    subst found
    rfl

/-- Each binding produced while resolving ports comes from an actual declared
port whose source was successfully resolved. -/
theorem resolvedInput_member (e : Elem) (ports : List Port) (ins : List (Str × Src Val))
    (h : allSome (fun p => (inputSrc e p).map fun src => (p.name, src)) ports = some ins)
    (key : Str) (src : Src Val) (hmem : (key, src) ∈ ins) :
    ∃ p ∈ ports, p.name = key ∧ inputSrc e p = some src := by
  induction ports generalizing ins with
  | nil =>
    simp [allSome] at h
    subst ins
    simp at hmem
  | cons p ps ih =>
    simp only [allSome] at h
    cases hs : inputSrc e p with
    | none => simp [hs] at h
    | some source =>
      cases ht : allSome (fun p => (inputSrc e p).map fun src => (p.name, src)) ps with
      | none => simp [hs, ht] at h
      | some rest =>
        simp only [hs, Option.map_some, ht, Option.some.injEq] at h
        subst ins
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | htail
        · cases heq
          exact ⟨p, by simp, rfl, hs⟩
        · obtain ⟨q, hq, hname, hsrc⟩ := ih rest ht htail
          exact ⟨q, by simp [hq], hname, hsrc⟩

/-- Lookup of a built input binding agrees with first-match nodedef-port
lookup, even when the port list contains duplicate names. -/
theorem resolvedInput_lookup (e : Elem) (ports : List Port) (ins : List (Str × Src Val))
    (h : allSome (fun p => (inputSrc e p).map fun src => (p.name, src)) ports = some ins)
    (key : Str) :
    ins.lookup key = (lookupPort ports key).bind (inputSrc e) := by
  induction ports generalizing ins with
  | nil => simp [allSome] at h; subst ins; rfl
  | cons p ps ih =>
    simp only [allSome] at h
    cases hs : inputSrc e p with
    | none => simp [hs] at h
    | some source =>
      cases ht : allSome (fun p => (inputSrc e p).map fun src => (p.name, src)) ps with
      | none => simp [hs, ht] at h
      | some rest =>
        simp only [hs, Option.map_some, ht, Option.some.injEq] at h
        subst ins
        simp only [lookupPort, List.find?_cons, List.lookup]
        by_cases he : key = p.name
        · subst key; simp [hs]
        · have h1 : (key == p.name) = false := beq_eq_false_iff_ne.mpr he
          have h2 : (p.name == key) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
          simp [h1, h2, ih rest ht, lookupPort]

/-- Every literal binding in a constructed graph is parsed against a port of
the actual resolved definition, including inherited and defaulted inputs. -/
theorem buildGraph_literal_has_declared_port (lib : List NodeDef) (elems outer : List Elem)
    (nd : GNode Val) (hnode : nd ∈ buildGraph lib elems outer)
    (key : Str) (value : Val) (hinput : (key, .val value) ∈ nd.ins) :
    ∃ e ∈ elems, ∃ defn, resolveRef lib (NodeInst.ofElem e outer) = some defn ∧
      nd.op = defn.name ∧ ∃ port ∈ activeInputs lib lib.length defn,
        port.name = key ∧ value.hasType (Ty.ofString (String.ofList port.ty)) = true := by
  unfold buildGraph at hnode
  obtain ⟨e, he, hbuild⟩ := List.mem_filterMap.mp hnode
  have helem := (List.mem_filter.mp he).1
  cases hresolve : resolveRef lib (NodeInst.ofElem e outer) with
  | none => simp [hresolve] at hbuild
  | some defn =>
    simp only [hresolve] at hbuild
    obtain ⟨ins, hins, hnd⟩ := Option.map_eq_some_iff.mp hbuild
    subst nd
    obtain ⟨port, hport, hname, hsrc⟩ := resolvedInput_member e
      (activeInputs lib lib.length defn) ins hins key (.val value) hinput
    exact ⟨e, helem, defn, hresolve, rfl, port, hport, hname, inputSrc_literal_typed e port value hsrc⟩

/-- Under coherent nodedef-name lookup, a constructed first-match literal
binding has the type recorded in the resolved graph signatures. -/
theorem buildGraph_literal_matches_signature (lib : List NodeDef) (elems outer : List Elem)
    (hcoherent : ∀ e ∈ elems, ∀ defn,
      resolveRef lib (NodeInst.ofElem e outer) = some defn →
        lib.find? (·.name == defn.name) = some defn)
    (nd : GNode Val) (hnode : nd ∈ buildGraph lib elems outer)
    (key : Str) (value : Val) (hinput : nd.ins.lookup key = some (.val value)) :
    ∃ ty, (resolvedGraphSignatures lib).inputType nd.op key = some ty ∧
      value.hasType ty = true := by
  unfold buildGraph at hnode
  obtain ⟨e, he, hbuild⟩ := List.mem_filterMap.mp hnode
  have helem := (List.mem_filter.mp he).1
  cases hresolve : resolveRef lib (NodeInst.ofElem e outer) with
  | none => simp [hresolve] at hbuild
  | some defn =>
    simp only [hresolve] at hbuild
    obtain ⟨ins, hins, hnd⟩ := Option.map_eq_some_iff.mp hbuild
    subst nd
    have hlookup := resolvedInput_lookup e (activeInputs lib lib.length defn) ins hins key
    rw [hinput] at hlookup
    cases hp : lookupPort (activeInputs lib lib.length defn) key with
    | none => simp [hp] at hlookup
    | some port =>
      have hsrc : inputSrc e port = some (.val value) := by simpa [hp] using hlookup.symm
      refine ⟨Ty.ofString (String.ofList port.ty), ?_, inputSrc_literal_typed e port value hsrc⟩
      exact resolvedGraphSignatures_input lib defn.name key defn port
        (hcoherent e helem defn hresolve) hp

/-- In a library with unique nodedef names, no separate resolver/evaluator
coherence assumption is needed for constructed literal input types. -/
theorem buildGraph_literal_matches_signature_of_unique (lib : List NodeDef) (elems outer : List Elem)
    (hu : UniqueNodeDefinitionsByName lib)
    (nd : GNode Val) (hnode : nd ∈ buildGraph lib elems outer)
    (key : Str) (value : Val) (hinput : nd.ins.lookup key = some (.val value)) :
    ∃ ty, (resolvedGraphSignatures lib).inputType nd.op key = some ty ∧
      value.hasType ty = true := by
  apply buildGraph_literal_matches_signature lib elems outer ?_ nd hnode key value hinput
  intro e _ defn hresolve
  exact resolveRef_name_coherent lib (NodeInst.ofElem e outer) defn hu hresolve

end MtlxSpec
