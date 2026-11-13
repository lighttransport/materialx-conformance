import MtlxSpec.GraphRankCheck

/-!
# Checkable graph output types

SPEC: MaterialX.Specification.md L629-658 (Node Graph Outputs)
Output declarations are supplied separately because `GOutput` stores only
name and source. The checker follows the evaluator's first-match node lookup,
but inspects every stored output, including shadowed duplicate names.
-/
namespace MtlxSpec

/-- Extract named output types from a resolved nodedef, including inherited
ports. First-match lookup follows the same stored port order. -/
def nodeDefOutputDeclarations (lib : List NodeDef) (nd : NodeDef) : List (Str × Ty) :=
  (activeOutputs lib lib.length nd).map fun port => (port.name, Ty.ofString (String.ofList port.ty))

/-- Mapping port declarations to name/type pairs preserves first-match lookup. -/
theorem portTypeDeclarations_lookup (ports : List Port) (name : Str) :
    ((ports.map fun port => (port.name, Ty.ofString (String.ofList port.ty))).lookup name) =
      (lookupPort ports name).map (fun port => Ty.ofString (String.ofList port.ty)) := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.lookup, lookupPort, List.find?_cons]
    by_cases he : name = p.name
    · subst name; simp
    · have h1 : (name == p.name) = false := beq_eq_false_iff_ne.mpr he
      have h2 : (p.name == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
      simp only [h1, h2]
      exact ih

/-- An extracted graph-interface declaration agrees with the resolved
nodedef output signature, including inherited and duplicate-name ports. -/
theorem nodeDefOutputDeclarations_lookup (lib : List NodeDef) (op : Str) (nd : NodeDef)
    (hnd : lib.find? (·.name == op) = some nd) (name : Str) :
    (nodeDefOutputDeclarations lib nd).lookup name = (resolvedGraphSignatures lib).outputType op name := by
  unfold nodeDefOutputDeclarations
  rw [portTypeDeclarations_lookup]
  unfold resolvedGraphSignatures
  simp only
  rw [hnd]
  change (lookupPort (activeOutputs lib lib.length nd) name).map _ =
    (lookupPort (activeOutputs lib lib.length nd) name >>= fun port => some (Ty.ofString (String.ofList port.ty)))
  cases lookupPort (activeOutputs lib lib.length nd) name <;> rfl

/-- Check each stored output against its declared graph-interface type. -/
def checkGraphOutputTypes (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (declared : List (Str × Ty)) (outputs : List (GOutput Val)) : Bool :=
  outputs.all fun output =>
    match declared.lookup output.name with
    | none => false
    | some ty => checkGraphSource sig g iface output.src ty

/-- Every declared output name must have a first-match graph output. -/
def checkGraphOutputCoverage (declared : List (Str × Ty)) (outputs : List (GOutput Val)) : Bool :=
  declared.all fun declaration => (findGraphOutput outputs declaration.1).isSome

/-- Coverage is exactly existence of a selected output for each stored declaration. -/
theorem checkGraphOutputCoverage_iff (declared : List (Str × Ty)) (outputs : List (GOutput Val)) :
    checkGraphOutputCoverage declared outputs = true ↔
      ∀ declaration ∈ declared, ∃ output, findGraphOutput outputs declaration.1 = some output := by
  simp only [checkGraphOutputCoverage, List.all_eq_true, Option.isSome_iff_exists]

/-- In particular, a successfully looked-up declaration selects a graph output. -/
theorem checkGraphOutputCoverage_resolved (declared : List (Str × Ty)) (outputs : List (GOutput Val))
    (hcoverage : checkGraphOutputCoverage declared outputs = true) (name : Str) (ty : Ty)
    (htype : declared.lookup name = some ty) : ∃ output, findGraphOutput outputs name = some output := by
  obtain ⟨before, after, heq, _⟩ := List.lookup_eq_some_iff.mp htype
  have hm : (name, ty) ∈ declared := by rw [heq]; simp
  exact (checkGraphOutputCoverage_iff declared outputs).mp hcoverage (name, ty) hm

/-- The output checker is exactly the all-stored-outputs typing condition. -/
theorem checkGraphOutputTypes_iff (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (declared : List (Str × Ty)) (outputs : List (GOutput Val)) :
    checkGraphOutputTypes sig g iface declared outputs = true ↔
      ∀ output ∈ outputs, ∃ ty, declared.lookup output.name = some ty ∧
        GraphSourceTyped sig g iface output.src ty := by
  simp only [checkGraphOutputTypes, List.all_eq_true]
  constructor
  · intro h output hmem
    have hc := h output hmem
    cases hd : declared.lookup output.name with
    | none => simp [hd] at hc
    | some ty =>
      exact ⟨ty, rfl, (checkGraphSource_iff sig g iface output.src ty).mp (by simpa [hd] using hc)⟩
  · intro h output hmem
    obtain ⟨ty, hd, hs⟩ := h output hmem
    simp only [hd]
    exact (checkGraphSource_iff sig g iface output.src ty).mpr hs

/-- A checked first-match graph output has the type declared for its name. -/
theorem checkGraphOutputTypes_resolved (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (declared : List (Str × Ty)) (outputs : List (GOutput Val))
    (hcheck : checkGraphOutputTypes sig g iface declared outputs = true)
    (name : Str) (output : GOutput Val) (ty : Ty)
    (hfind : findGraphOutput outputs name = some output) (htype : declared.lookup name = some ty) :
    GraphSourceTyped sig g iface output.src ty := by
  have hm := List.mem_of_find?_eq_some hfind
  have hn : output.name = name := by
    have hp := List.find?_some hfind
    simpa using hp
  obtain ⟨actual, ha, hs⟩ := (checkGraphOutputTypes_iff sig g iface declared outputs).mp hcheck output hm
  rw [hn, htype] at ha
  cases ha
  exact hs

/-- A checked node-connected graph output resolves to a declared node. -/
theorem checkGraphOutputTypes_node_declared (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (declared : List (Str × Ty)) (outputs : List (GOutput Val))
    (hcheck : checkGraphOutputTypes sig g iface declared outputs = true)
    (name : Str) (output : GOutput Val) (hfind : findGraphOutput outputs name = some output)
    (node port : Str) (hsource : output.src = .node node port) :
    ∃ nd, findNode g node = some nd := by
  have hm := List.mem_of_find?_eq_some hfind
  obtain ⟨ty, _, hs⟩ := (checkGraphOutputTypes_iff sig g iface declared outputs).mp hcheck output hm
  rw [hsource] at hs
  obtain ⟨nd, hf, _⟩ := hs
  exact ⟨nd, hf⟩

/-- Input and output type checks plus discovered ranking discharge caller
closure and output-declaration premises for a repeated-call flattening step.
Semantic soundness, demanded progress, freshness and body nonrecursion remain
explicit. -/
theorem VerifiedPortFlattenStep.retainSameOp_outputs_checked
    (sig : GraphSignatures) (iface : Str → Option Val) (sem : Sem Val) (callOp : Str)
    (caller : List (GNode Val)) (callNode : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val))
    (f : Str → Str) (missing : Str) (rank : Str → Nat) (callerOutputs : List (GOutput Val))
    (declared : List (Str × Ty))
    (hfind : findNode caller callNode.name = some callNode) (hop : callNode.op = callOp)
    (hbodyNonCall : ∀ n nd, findNode body n = some nd → nd.op ≠ callOp)
    (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
    (htypes : checkGraphInputTypes sig caller iface = true)
    (houtputTypes : checkGraphOutputTypes sig caller iface declared callerOutputs = true)
    (hrank : discoverGraphRanking caller iface = some rank)
    (hsound : GraphSemOutputSound sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs))
    (hprogress : GraphDemandTypedProgress sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller callNode.name) :
    VerifiedPortFlattenStep iface
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs, caller, callerOutputs⟩
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs,
        flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body,
        rewriteCallPortOutputs callNode.name
          (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs⟩ := by
  apply VerifiedPortFlattenStep.retainSameOp_checked sig iface sem callOp caller callNode body interfaceMap
    outputs f missing rank callerOutputs hfind hop hbodyNonCall hinj hfresh hcallerMissing hbodyMissing
    htypes hrank hsound hprogress
  intro name output hf n port hsrc _
  exact checkGraphOutputTypes_node_declared sig caller iface declared callerOutputs houtputTypes
    name output hf n port hsrc

/-- A checked graph output denotes a value of its declared type when graph
inputs pass type checking, rank discovery succeeds, and all node operations
are within the proven float-binary subset. -/
theorem floatBinaryGraph_output_total_of_checks
    (lib : List NodeDef) (g : List (GNode Val)) (iface : Str → Option Val)
    (declared : List (Str × Ty)) (outputs : List (GOutput Val))
    (name : Str) (output : GOutput Val) (ty : Ty)
    (htypes : checkGraphInputTypes (resolvedGraphSignatures lib) g iface = true)
    (houtputs : checkGraphOutputTypes (resolvedGraphSignatures lib) g iface declared outputs = true)
    (hrank : (discoverGraphRanking g iface).isSome = true)
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib g)
    (hfind : findGraphOutput outputs name = some output) (htype : declared.lookup name = some ty) :
    ∃ value, DenotesGraphOutput (stdSem lib) g iface outputs name value ∧ value.hasType ty = true := by
  have hs := checkGraphOutputTypes_resolved (resolvedGraphSignatures lib) g iface declared outputs
    houtputs name output ty hfind htype
  cases hsrc : output.src with
  | val value =>
    simp only [hsrc, GraphSourceTyped] at hs
    refine ⟨value, ⟨0, ?_⟩, hs⟩
    simp [evalGraphOutput, hfind, evalSource, hsrc]
  | iface i =>
    simp only [hsrc, GraphSourceTyped] at hs
    obtain ⟨value, hv, ht⟩ := hs
    refine ⟨value, ⟨0, ?_⟩, ht⟩
    simp [evalGraphOutput, hfind, evalSource, hsrc, hv]
  | node n out =>
    simp only [hsrc, GraphSourceTyped] at hs
    obtain ⟨nd, hnode, hout⟩ := hs
    have hname := (findNode_some hnode).2
    obtain ⟨value, fuel, heval, ht⟩ := floatBinaryGraph_node_total_of_discovery_success
      lib g iface nd out ty htypes hrank hlib hgraph (by simpa [hname] using hnode) hout
    refine ⟨value, ⟨fuel, ?_⟩, ht⟩
    simp only [evalGraphOutput, hfind, evalSource, hsrc]
    simpa [hname] using heval

/-- The checked output's typed denotation is unique, independently of fuel. -/
theorem floatBinaryGraph_output_existsUnique_of_checks
    (lib : List NodeDef) (g : List (GNode Val)) (iface : Str → Option Val)
    (declared : List (Str × Ty)) (outputs : List (GOutput Val))
    (name : Str) (output : GOutput Val) (ty : Ty)
    (htypes : checkGraphInputTypes (resolvedGraphSignatures lib) g iface = true)
    (houtputs : checkGraphOutputTypes (resolvedGraphSignatures lib) g iface declared outputs = true)
    (hrank : (discoverGraphRanking g iface).isSome = true)
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib g)
    (hfind : findGraphOutput outputs name = some output) (htype : declared.lookup name = some ty) :
    ∃! value, DenotesGraphOutput (stdSem lib) g iface outputs name value ∧ value.hasType ty = true := by
  obtain ⟨value, hv, ht⟩ := floatBinaryGraph_output_total_of_checks lib g iface declared outputs
    name output ty htypes houtputs hrank hlib hgraph hfind htype
  refine ⟨value, ⟨hv, ht⟩, ?_⟩
  intro other ⟨ho, _⟩
  exact DenotesGraphOutput_unique (stdSem lib) g iface outputs name other value ho hv

/-- All resolved declarations denote unique values of their declared type when
coverage, type checks, ranking discovery, and float-binary contracts hold. -/
theorem floatBinaryGraph_declared_output_existsUnique_of_checks
    (lib : List NodeDef) (g : List (GNode Val)) (iface : Str → Option Val)
    (declared : List (Str × Ty)) (outputs : List (GOutput Val))
    (htypes : checkGraphInputTypes (resolvedGraphSignatures lib) g iface = true)
    (houtputs : checkGraphOutputTypes (resolvedGraphSignatures lib) g iface declared outputs = true)
    (hcoverage : checkGraphOutputCoverage declared outputs = true)
    (hrank : (discoverGraphRanking g iface).isSome = true)
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib g)
    (name : Str) (ty : Ty) (htype : declared.lookup name = some ty) :
    ∃! value, DenotesGraphOutput (stdSem lib) g iface outputs name value ∧ value.hasType ty = true := by
  obtain ⟨output, hfind⟩ := checkGraphOutputCoverage_resolved declared outputs hcoverage name ty htype
  exact floatBinaryGraph_output_existsUnique_of_checks lib g iface declared outputs name output ty
    htypes houtputs hrank hlib hgraph hfind htype

/-- For unambiguous names, every checked declared output has the same unique
correctly typed denotation after any permutation of node declarations. -/
theorem floatBinaryGraph_declared_output_perm_existsUnique
    (lib : List NodeDef) (g₁ g₂ : List (GNode Val)) (iface : Str → Option Val)
    (declared : List (Str × Ty)) (outputs : List (GOutput Val))
    (hp : g₁.Perm g₂) (hu : UniqueNodeDefinitions g₁)
    (htypes : checkGraphInputTypes (resolvedGraphSignatures lib) g₁ iface = true)
    (houtputs : checkGraphOutputTypes (resolvedGraphSignatures lib) g₁ iface declared outputs = true)
    (hcoverage : checkGraphOutputCoverage declared outputs = true)
    (hrank : (discoverGraphRanking g₁ iface).isSome = true)
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib g₁)
    (name : Str) (ty : Ty) (htype : declared.lookup name = some ty) :
    ∃! value, DenotesGraphOutput (stdSem lib) g₁ iface outputs name value ∧
      DenotesGraphOutput (stdSem lib) g₂ iface outputs name value ∧ value.hasType ty = true := by
  obtain ⟨value, ⟨hv, ht⟩, huniq⟩ := floatBinaryGraph_declared_output_existsUnique_of_checks
    lib g₁ iface declared outputs htypes houtputs hcoverage hrank hlib hgraph name ty htype
  refine ⟨value, ⟨hv, (DenotesGraphOutput_perm_of_unique (stdSem lib) g₁ g₂ iface outputs hp hu name value).mp hv, ht⟩, ?_⟩
  intro other ⟨ho, _, hot⟩
  exact huniq other ⟨ho, hot⟩

end MtlxSpec
