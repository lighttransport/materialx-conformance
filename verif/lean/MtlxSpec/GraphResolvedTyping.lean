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

/-- A shaped and typed float-add argument list contains exactly two floats,
so the modeled standard node has a result for every such list. -/
theorem stdNode_float_add_typed_progress (sig : GraphSignatures) (op : Str)
    (args : List (Str × Val))
    (hin1 : sig.inputType op "in1" = some .float)
    (hin2 : sig.inputType op "in2" = some .float)
    (hnames : args.map Prod.fst = ["in1", "in2"])
    (htyped : GraphArgsTyped sig op args) :
    ∃ value, stdNode "add" "float" args "out" = some value := by
  cases args with
  | nil => simp at hnames
  | cons a rest =>
    cases rest with
    | nil => simp at hnames
    | cons b rest =>
      cases rest with
      | cons c tail => simp at hnames
      | nil =>
        rcases a with ⟨k1, v1⟩
        rcases b with ⟨k2, v2⟩
        simp only [List.map_cons, List.map_nil] at hnames
        obtain ⟨hk1, hk2, _⟩ := hnames
        obtain ⟨t1, hi1, hv1⟩ := htyped "in1" v1 (by simp [List.lookup])
        obtain ⟨t2, hi2, hv2⟩ := htyped "in2" v2 (by simp [List.lookup])
        rw [hin1] at hi1
        rw [hin2] at hi2
        have ht1 : t1 = .float := (Option.some.inj hi1).symm
        have ht2 : t2 = .float := (Option.some.inj hi2).symm
        subst t1
        subst t2
        cases v1 <;> simp [Val.hasType, Ty.arity, Ty.arrayStride] at hv1
        case num x =>
          cases v2 <;> simp [Val.hasType, Ty.arity, Ty.arrayStride] at hv2
          case num y => exact ⟨.num (x+y), stdNode_float_add_typed x y⟩

/-- A resolved float-add definition makes progress for typed, correctly
shaped arguments under the actual `stdSem` dispatch. -/
theorem stdSem_float_add_typed_progress (lib : List NodeDef) (op : Str) (nd : NodeDef)
    (args : List (Str × Val)) (sig : GraphSignatures)
    (hfind : lib.find? (·.name == op) = some nd)
    (hcat : nd.node = "add") (hty : nd.outType lib = "float")
    (hin1 : sig.inputType op "in1" = some .float)
    (hin2 : sig.inputType op "in2" = some .float)
    (hnames : args.map Prod.fst = ["in1", "in2"]) (htyped : GraphArgsTyped sig op args)
    (hd : ∀ ty, stdOutputType lib op "out" = some ty → ∃ d, ty.defaultVal = some d) :
    ∃ value, stdSem lib op args "out" = some value := by
  obtain ⟨value, hv⟩ := stdNode_float_add_typed_progress sig op args hin1 hin2 hnames htyped
  have hpart : stdSemPartial lib op args "out" = some value := by
    unfold stdSemPartial
    rw [hfind]
    simp only
    rw [hcat, hty, hv]
    rfl
  exact stdSem_defined lib op args "out" hd (Or.inl (by rw [hpart]; simp))

/-- A resolved float-add operation cannot return a value of the wrong type. -/
theorem stdSem_float_add_output_sound (lib : List NodeDef) (op : Str) (nd : NodeDef)
    (args : List (Str × Val)) (out : Str) (value : Val)
    (hfind : lib.find? (·.name == op) = some nd)
    (hcat : nd.node = "add") (hty : nd.outType lib = "float")
    (h : stdSemPartial lib op args out = some value) : value.hasType .float = true := by
  unfold stdSemPartial at h
  rw [hfind] at h
  simp only at h
  rw [hcat, hty] at h
  cases hs : stdNode "add" "float" args out with
  | none =>
    rw [hs] at h
    simp [noiseNode] at h
  | some v =>
    rw [hs] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst value
    exact stdNode_float_add_output_sound args out v hs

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

/-- A resolved library consists of the proven float-add subset. Output port
signatures are required to declare float types when present. -/
def FloatAddLibrary (lib : List NodeDef) : Prop :=
  ∀ op nd, lib.find? (·.name == op) = some nd →
    nd.node = "add" ∧ nd.outType lib = "float" ∧
    (∀ out ty, (resolvedGraphSignatures lib).outputType op out = some ty → ty = .float)

/-- Standard evaluation is type sound for the proven float-add library subset. -/
theorem floatAddLibrary_output_sound (lib : List NodeDef) (hlib : FloatAddLibrary lib) :
    GraphSemOutputSound (resolvedGraphSignatures lib) (stdSem lib) := by
  intro op args out ty value hty heval
  cases hf : lib.find? (·.name == op) with
  | none => simp [resolvedGraphSignatures, hf] at hty
  | some nd =>
    obtain ⟨hcat, hout, htype⟩ := hlib op nd hf
    have ht : ty = .float := htype out ty hty
    subst ty
    exact stdSem_sound_of lib op args out value .float
      (by simpa [stdOutputType, resolvedGraphSignatures] using hty) heval

/-- A graph node uses the expected two-input float-add shape and types. -/
def GraphFloatAddInputs (lib : List NodeDef) (g : List (GNode Val)) : Prop :=
  ∀ name nd, findNode g name = some nd →
    (∃ defn, lib.find? (·.name == nd.op) = some defn) ∧
    nd.ins.map Prod.fst = ["in1", "in2"] ∧
    (resolvedGraphSignatures lib).inputType nd.op "in1" = some .float ∧
    (resolvedGraphSignatures lib).inputType nd.op "in2" = some .float

/-- Graphs in the proven float-add subset satisfy shape-aware progress for all
declared output ports, while malformed inputs may remain undefined. -/
theorem floatAddGraph_typed_progress (lib : List NodeDef) (g : List (GNode Val))
    (hlib : FloatAddLibrary lib) (hgraph : GraphFloatAddInputs lib g) :
    GraphNodeTypedProgress (resolvedGraphSignatures lib) (stdSem lib) g := by
  intro name nd hfind args out ty hnames htyped hout
  obtain ⟨⟨defn, hdef⟩, hshape, hin1, hin2⟩ := hgraph name nd hfind
  obtain ⟨hcat, hty, _⟩ := hlib nd.op defn hdef
  have ha : args.map Prod.fst = ["in1", "in2"] := hnames.trans hshape
  obtain ⟨value, hv⟩ := stdNode_float_add_typed_progress (resolvedGraphSignatures lib)
    nd.op args hin1 hin2 ha htyped
  have hpart : stdSemPartial lib nd.op args out = some value := by
    unfold stdSemPartial
    rw [hdef]
    simp only
    rw [hcat, hty]
    have hvout : stdNode "add" "float" args out = stdNode "add" "float" args "out" := by
      simp [stdNode]
    rw [hvout, hv]
    rfl
  refine stdSem_defined lib nd.op args out ?_ (Or.inl (by rw [hpart]; simp))
  intro ty' hty'
  obtain ⟨_, _, hall⟩ := hlib nd.op defn hdef
  have : ty' = .float := hall out ty' hty'
  subst this
  exact ⟨.num 0, rfl⟩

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

/-- Under unambiguous nodedef names, every constructed first-match input
binding has a declared input signature, irrespective of its source kind. -/
theorem buildGraph_input_has_signature (lib : List NodeDef) (elems outer : List Elem)
    (hu : UniqueNodeDefinitionsByName lib)
    (nd : GNode Val) (hnode : nd ∈ buildGraph lib elems outer)
    (key : Str) (src : Src Val) (hinput : nd.ins.lookup key = some src) :
    ∃ ty, (resolvedGraphSignatures lib).inputType nd.op key = some ty := by
  unfold buildGraph at hnode
  obtain ⟨e, he, hbuild⟩ := List.mem_filterMap.mp hnode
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
      refine ⟨Ty.ofString (String.ofList port.ty), ?_⟩
      exact resolvedGraphSignatures_input lib defn.name key defn port
        (resolveRef_name_coherent lib (NodeInst.ofElem e outer) defn hu hresolve) hp

/-- Nonliteral sources agree with their declared input type. Literal typing
is deliberately omitted here because the graph builder proves it itself. -/
def GraphConnectionsCompatible (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) : Prop :=
  ∀ name nd, findNode g name = some nd → ∀ key src, nd.ins.lookup key = some src →
    ∀ ty, sig.inputType nd.op key = some ty →
      match src with
      | .val _ => True
      | _ => GraphSourceTyped sig g iface src ty

/-- A constructed graph is input-typed once its node and interface connections
are compatible; its literal types and port declarations follow from the builder. -/
theorem buildGraph_inputs_typed_of_compatible_connections
    (lib : List NodeDef) (elems outer : List Elem) (iface : Str → Option Val)
    (hu : UniqueNodeDefinitionsByName lib)
    (hconnections : GraphConnectionsCompatible (resolvedGraphSignatures lib)
      (buildGraph lib elems outer) iface) :
    GraphInputsTyped (resolvedGraphSignatures lib) (buildGraph lib elems outer) iface := by
  intro name nd hfind key src hlookup
  have hmem := (findNode_some hfind).1
  obtain ⟨ty, hsig⟩ := buildGraph_input_has_signature lib elems outer hu nd hmem key src hlookup
  refine ⟨ty, hsig, ?_⟩
  cases hs : src with
  | val value =>
    obtain ⟨actual, ha, hv⟩ := buildGraph_literal_matches_signature_of_unique lib elems outer hu
      nd hmem key value (by simpa [hs] using hlookup)
    rw [hsig] at ha
    cases ha
    exact hv
  | iface i =>
    simpa [hs] using hconnections name nd hfind key src hlookup ty hsig
  | node n port =>
    simpa [hs] using hconnections name nd hfind key src hlookup ty hsig

/-- A ranked, connection-compatible constructed float-add graph has
evaluable inputs on every declared root, under demanded output declarations. -/
theorem buildGraph_connected_floatAdd_inputs_total
    (lib : List NodeDef) (elems outer : List Elem) (iface : Str → Option Val)
    (root : GNode Val) (rank : Str → Nat) (hu : UniqueNodeDefinitionsByName lib)
    (hconnections : GraphConnectionsCompatible (resolvedGraphSignatures lib)
      (buildGraph lib elems outer) iface)
    (hlib : FloatAddLibrary lib) (hgraph : GraphFloatAddInputs lib (buildGraph lib elems outer))
    (hfind : findNode (buildGraph lib elems outer) root.name = some root)
    (hwf : WellRanked (buildGraph lib elems outer) iface rank)
    (houtputs : ∀ name out, GraphDemand (buildGraph lib elems outer) root.name name out → ∀ nd,
      findNode (buildGraph lib elems outer) name = some nd →
        ∃ ty, (resolvedGraphSignatures lib).outputType nd.op out = some ty) :
    ∃ args, ∃ fuel, evalGraphInputs (stdSem lib) (buildGraph lib elems outer) iface fuel root.ins = some args := by
  apply graphInputs_total_of_typed (resolvedGraphSignatures lib) (stdSem lib)
    (buildGraph lib elems outer) iface root hfind rank hwf
    (floatAddLibrary_output_sound lib hlib)
    (buildGraph_inputs_typed_of_compatible_connections lib elems outer iface hu hconnections)
    ((floatAddGraph_typed_progress lib (buildGraph lib elems outer) hlib hgraph).demand
      (resolvedGraphSignatures lib) (stdSem lib) (buildGraph lib elems outer) root.name)
    houtputs

/-- Every looked-up input binding in a graph is a literal. -/
def GraphAllLiteralInputs (g : List (GNode Val)) : Prop :=
  ∀ name nd, findNode g name = some nd → ∀ key src,
    nd.ins.lookup key = some src → ∃ value, src = .val value

/-- With unambiguous nodedef names, the builder's literal inputs satisfy the
graph typing predicate without an additional per-binding type assumption. -/
theorem buildGraph_literal_inputs_typed (lib : List NodeDef) (elems outer : List Elem)
    (iface : Str → Option Val) (hu : UniqueNodeDefinitionsByName lib)
    (hliteral : GraphAllLiteralInputs (buildGraph lib elems outer)) :
    GraphInputsTyped (resolvedGraphSignatures lib) (buildGraph lib elems outer) iface := by
  intro name nd hfind key src hlookup
  obtain ⟨value, hsrc⟩ := hliteral name nd hfind key src hlookup
  subst src
  obtain ⟨ty, hsig, htype⟩ := buildGraph_literal_matches_signature_of_unique lib elems outer hu
    nd (findNode_some hfind).1 key value hlookup
  exact ⟨ty, hsig, htype⟩

/-- A ranked literal-input float-add graph constructed from unambiguous
nodedefs evaluates each node input list without assuming semantic totality on
malformed arguments. -/
theorem buildGraph_floatAdd_inputs_total
    (lib : List NodeDef) (elems outer : List Elem) (iface : Str → Option Val)
    (root : GNode Val) (rank : Str → Nat)
    (hu : UniqueNodeDefinitionsByName lib)
    (hliteral : GraphAllLiteralInputs (buildGraph lib elems outer))
    (hlib : FloatAddLibrary lib) (hgraph : GraphFloatAddInputs lib (buildGraph lib elems outer))
    (hfind : findNode (buildGraph lib elems outer) root.name = some root)
    (hwf : WellRanked (buildGraph lib elems outer) iface rank)
    (houtputs : ∀ name out, GraphDemand (buildGraph lib elems outer) root.name name out → ∀ nd,
      findNode (buildGraph lib elems outer) name = some nd →
        ∃ ty, (resolvedGraphSignatures lib).outputType nd.op out = some ty) :
    ∃ args, ∃ fuel, evalGraphInputs (stdSem lib) (buildGraph lib elems outer) iface fuel root.ins = some args := by
  apply graphInputs_total_of_typed (resolvedGraphSignatures lib) (stdSem lib)
    (buildGraph lib elems outer) iface root hfind rank hwf
    (floatAddLibrary_output_sound lib hlib)
    (buildGraph_literal_inputs_typed lib elems outer iface hu hliteral)
    ((floatAddGraph_typed_progress lib (buildGraph lib elems outer) hlib hgraph).demand
      (resolvedGraphSignatures lib) (stdSem lib) (buildGraph lib elems outer) root.name)
    houtputs

end MtlxSpec
