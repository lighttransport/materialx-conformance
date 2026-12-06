import MtlxSpec.GraphFloatBinary
import MtlxSpec.GraphOrder

/-!
# Computable typed-connection checking

SPEC: MaterialX.Specification.md L134-235, L611-658
The checker uses resolved signature maps and the evaluator's first-match node
lookup. It checks every stored declaration and every stored input binding,
including declarations or duplicate bindings shadowed by first-match lookup.
It does not check operation availability, required ports, cycles, output
connections, node-name uniqueness, or graph implementation recursion.
-/
namespace MtlxSpec

/-- Check one source against the expected resolved input type. -/
def checkGraphSource (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (src : Src Val) (ty : Ty) : Bool :=
  match src with
  | .val v => v.hasType ty
  | .iface name => match iface name with
      | none => false
      | some v => v.hasType ty
  | .node name port => match findNode g name with
      | none => false
      | some nd => match sig.outputType nd.op port with
          | none => false
          | some actual => decide (actual = ty)

/-- Check a stored input against its node's resolved input signature. -/
def checkGraphBinding (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (nd : GNode Val) (binding : Str × Src Val) : Bool :=
  match sig.inputType nd.op binding.1 with
  | none => false
  | some ty => checkGraphSource sig g iface binding.2 ty

/-- Check every stored node and every stored input binding. -/
def checkGraphInputTypes (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) : Bool :=
  g.all fun nd => nd.ins.all (checkGraphBinding sig g iface nd)

/-- The source checker is exactly the corresponding source typing predicate. -/
theorem checkGraphSource_iff (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (src : Src Val) (ty : Ty) :
    checkGraphSource sig g iface src ty = true ↔ GraphSourceTyped sig g iface src ty := by
  cases src with
  | val v => rfl
  | iface name =>
    cases hi : iface name with
    | none => simp [checkGraphSource, GraphSourceTyped, hi]
    | some value => simp [checkGraphSource, GraphSourceTyped, hi]
  | node name port =>
    cases hn : findNode g name with
    | none => simp [checkGraphSource, GraphSourceTyped, hn]
    | some nd =>
      cases ho : sig.outputType nd.op port with
      | none => simp [checkGraphSource, GraphSourceTyped, hn, ho]
      | some actual => simp [checkGraphSource, GraphSourceTyped, hn, ho, eq_comm]

/-- The binding checker succeeds exactly when its port exists and its source
has the declared type. -/
theorem checkGraphBinding_iff (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (nd : GNode Val) (binding : Str × Src Val) :
    checkGraphBinding sig g iface nd binding = true ↔
      ∃ ty, sig.inputType nd.op binding.1 = some ty ∧ GraphSourceTyped sig g iface binding.2 ty := by
  cases hi : sig.inputType nd.op binding.1 with
  | none => simp [checkGraphBinding, hi]
  | some ty => simp [checkGraphBinding, hi, checkGraphSource_iff]

/-- The Boolean checker exactly checks every stored binding, including any
that may be shadowed by a duplicate name. -/
theorem checkGraphInputTypes_iff (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) :
    checkGraphInputTypes sig g iface = true ↔
      ∀ nd ∈ g, ∀ binding ∈ nd.ins, ∃ ty,
        sig.inputType nd.op binding.1 = some ty ∧ GraphSourceTyped sig g iface binding.2 ty := by
  simp [checkGraphInputTypes, List.all_eq_true, checkGraphBinding_iff]

/-- An accepted graph satisfies the first-match typing predicate used by the
typed evaluator and flattening theorems. -/
theorem checkGraphInputTypes_sound (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (h : checkGraphInputTypes sig g iface = true) :
    GraphInputsTyped sig g iface := by
  have hall := (checkGraphInputTypes_iff sig g iface).mp h
  intro name nd hf key src hlookup
  obtain ⟨before, after, heq, _⟩ := List.lookup_eq_some_iff.mp hlookup
  have hmem : (key, src) ∈ nd.ins := by rw [heq]; simp
  exact hall nd (findNode_some hf).1 (key, src) hmem

/-- Every node-output connection in an accepted graph resolves to a
declared output type; this includes shadowed stored bindings. -/
theorem checkGraphInputTypes_node_port (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (h : checkGraphInputTypes sig g iface = true)
    (parent : GNode Val) (hparent : parent ∈ g) (binding : Str × Src Val)
    (hbinding : binding ∈ parent.ins) (node out : Str)
    (hsource : binding.2 = .node node out) :
    ∃ nd ty, findNode g node = some nd ∧ sig.outputType nd.op out = some ty := by
  obtain ⟨ty, _, hs⟩ := (checkGraphInputTypes_iff sig g iface).mp h parent hparent binding hbinding
  rw [hsource] at hs
  obtain ⟨nd, hf, ht⟩ := hs
  exact ⟨nd, ty, hf, ht⟩

/-- Every demanded upstream port in an accepted graph is declared by its
first-match source node. -/
theorem checkGraphInputTypes_demand_declared (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (h : checkGraphInputTypes sig g iface = true)
    (root name out : Str) (hd : GraphDemand g root name out) (nd : GNode Val)
    (hfind : findNode g name = some nd) : ∃ ty, sig.outputType nd.op out = some ty := by
  cases hd with
  | direct hf hp hs =>
    obtain ⟨actual, ty, ha, ht⟩ := checkGraphInputTypes_node_port sig g iface h _
      (findNode_some hf).1 _ hp name out hs
    rw [hfind] at ha
    cases ha
    exact ⟨ty, ht⟩
  | step _ hf hp hs =>
    obtain ⟨actual, ty, ha, ht⟩ := checkGraphInputTypes_node_port sig g iface h _
      (findNode_some hf).1 _ hp name out hs
    rw [hfind] at ha
    cases ha
    exact ⟨ty, ht⟩

/-- For a checked, ranked binary-float graph, operation contracts and demanded
output declarations follow from the checker and the proven library subset. -/
theorem floatBinaryGraph_inputs_total_of_checked
    (lib : List NodeDef) (g : List (GNode Val)) (iface : Str → Option Val)
    (root : GNode Val) (rank : Str → Nat)
    (hcheck : checkGraphInputTypes (resolvedGraphSignatures lib) g iface = true)
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib g)
    (hfind : findNode g root.name = some root) (hwf : WellRanked g iface rank) :
    ∃ args, ∃ fuel, evalGraphInputs (stdSem lib) g iface fuel root.ins = some args := by
  apply graphInputs_total_of_typed (resolvedGraphSignatures lib) (stdSem lib) g iface root hfind rank hwf
    (floatBinaryLibrary_output_sound lib hlib)
    (checkGraphInputTypes_sound (resolvedGraphSignatures lib) g iface hcheck)
    ((floatBinaryGraph_typed_progress lib g hlib hgraph).demand
      (resolvedGraphSignatures lib) (stdSem lib) g root.name)
  intro name out hd nd hnd
  exact checkGraphInputTypes_demand_declared (resolvedGraphSignatures lib) g iface hcheck root.name name out hd nd hnd

/-- A checked, ranked binary-float graph evaluates a declared root output
to a value of the declared type. No totality assumption is made for malformed
arguments or undeclared outputs. -/
theorem floatBinaryGraph_node_total_of_checked
    (lib : List NodeDef) (g : List (GNode Val)) (iface : Str → Option Val)
    (root : GNode Val) (rank : Str → Nat) (out : Str) (ty : Ty)
    (hcheck : checkGraphInputTypes (resolvedGraphSignatures lib) g iface = true)
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib g)
    (hfind : findNode g root.name = some root) (hwf : WellRanked g iface rank)
    (hout : (resolvedGraphSignatures lib).outputType root.op out = some ty) :
    ∃ value, ∃ fuel, evalNode (stdSem lib) g iface fuel root.name out = some value ∧
      value.hasType ty = true := by
  obtain ⟨args, fuel, ha⟩ := floatBinaryGraph_inputs_total_of_checked lib g iface root rank
    hcheck hlib hgraph hfind hwf
  have htyped := evalGraphInputs_args_typed (resolvedGraphSignatures lib) (stdSem lib) g iface
    (floatBinaryLibrary_output_sound lib hlib)
    (checkGraphInputTypes_sound (resolvedGraphSignatures lib) g iface hcheck)
    root.name root hfind fuel args ha
  have hshape := evalGraphInputs_preserves_names (stdSem lib) g iface fuel root.ins args ha
  obtain ⟨value, hv⟩ := floatBinaryGraph_typed_progress lib g hlib hgraph
    root.name root hfind args out ty hshape htyped hout
  have hinput : allSome (fun (p : Str × Src Val) =>
      match p.2 with
      | .val v => some (p.1, v)
      | .iface i => (iface i).map fun v => (p.1, v)
      | .node n o => (evalNode (stdSem lib) g iface fuel n o).map fun v => (p.1, v)) root.ins = some args := by
    unfold evalGraphInputs at ha
    convert ha using 1
    apply allSome_congruent
    intro p
    cases p with
    | mk key src => cases src <;> rfl
  refine ⟨value, fuel + 1, ?_, ?_⟩
  · rw [evalNode, hfind]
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
  · exact floatBinaryLibrary_output_sound lib hlib root.op args out ty value hout hv

/-- In an unambiguous graph, every stored node is its own first-match lookup. -/
theorem findNode_of_member_unique (g : List (GNode Val)) (hu : UniqueNodeDefinitions g)
    (nd : GNode Val) (hmem : nd ∈ g) : findNode g nd.name = some nd := by
  cases hf : findNode g nd.name with
  | none =>
    have hn := List.find?_eq_none.mp hf nd hmem
    exact False.elim (hn (by simp))
  | some found =>
    have ⟨hm, hname⟩ := findNode_some hf
    have heq := hu found hm nd hmem hname
    subst found
    rfl

/-- Unique input names ensure that each stored pair is returned by lookup. -/
theorem lookup_of_member_nodup (inputs : List (Str × Src Val))
    (hn : (inputs.map Prod.fst).Nodup) (key : Str) (src : Src Val)
    (hmem : (key, src) ∈ inputs) : inputs.lookup key = some src := by
  induction inputs with
  | nil => simp at hmem
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | htail
    · subst head
      simp [List.lookup]
    · have hneq : key ≠ head.1 := by
        intro heq
        apply hn.1
        apply List.mem_map.mpr
        exact ⟨(key, src), htail, heq⟩
      have hb : (key == head.1) = false := beq_eq_false_iff_ne.mpr hneq
      simp [List.lookup, hb, ih hn.2 htail]

/-- With unambiguous node names and unique input names, the checker is also
complete for the evaluator's first-match input typing predicate. -/
theorem checkGraphInputTypes_complete (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (hu : UniqueNodeDefinitions g)
    (hn : ∀ nd ∈ g, (nd.ins.map Prod.fst).Nodup)
    (htyped : GraphInputsTyped sig g iface) : checkGraphInputTypes sig g iface = true := by
  apply (checkGraphInputTypes_iff sig g iface).mpr
  intro nd hnd binding hb
  cases binding with
  | mk key src =>
    exact htyped nd.name nd (findNode_of_member_unique g hu nd hnd) key src
      (lookup_of_member_nodup nd.ins (hn nd hnd) key src hb)

/-- Under ordinary unique-name conditions, the Boolean checker and the graph
typing predicate are equivalent. -/
theorem checkGraphInputTypes_iff_typed (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (hu : UniqueNodeDefinitions g)
    (hn : ∀ nd ∈ g, (nd.ins.map Prod.fst).Nodup) :
    checkGraphInputTypes sig g iface = true ↔ GraphInputsTyped sig g iface := by
  constructor
  · exact checkGraphInputTypes_sound sig g iface
  · exact checkGraphInputTypes_complete sig g iface hu hn

end MtlxSpec
