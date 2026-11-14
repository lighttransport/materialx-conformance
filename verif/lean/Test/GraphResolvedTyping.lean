import MtlxSpec.GraphResolvedTyping
open MtlxSpec

namespace GraphResolvedTypingTest

deriving instance DecidableEq for Src
deriving instance DecidableEq for GNode

def addFloat : NodeDef := ⟨"ND_add_float", "add", "add", none, false, [], none,
  [⟨"in1", "float", some "0.0", none⟩, ⟨"in2", "float", some "0.0", none⟩],
  [⟨"out", "float", none, none⟩]⟩
def lib : List NodeDef := [addFloat]
def input : Elem := .mk "input" [("name", "in1"), ("type", "float"), ("value", "2.0")] []
def node : Elem := .mk "add" [("name", "n"), ("type", "float"), ("nodedef", "ND_add_float")] [input]
def built : GNode Val := ⟨"n", "ND_add_float", [("in1", .val (.num 2)), ("in2", .val (.num 0))]⟩

theorem signatures :
    (resolvedGraphSignatures lib).inputType "ND_add_float" "in1" = some .float ∧
    (resolvedGraphSignatures lib).inputType "ND_add_float" "in2" = some .float ∧
    (resolvedGraphSignatures lib).outputType "ND_add_float" "out" = some .float := by decide +kernel

theorem inputAuthored : inputSrc node (⟨"in1", "float", some "0.0", none⟩ : Port) = some (.val (.num 2)) := by decide +kernel

theorem inputDefault : inputSrc node (⟨"in2", "float", some "0.0", none⟩ : Port) = some (.val (.num 0)) := by decide +kernel

theorem constructed : built ∈ buildGraph lib [node] [] := by decide +kernel

theorem uniqueLib : UniqueNodeDefinitionsByName lib := by
  apply uniqueNodeDefinitionsByName_of_nodup
  decide

theorem constructedAuthoredTyped : ∃ ty,
    (resolvedGraphSignatures lib).inputType built.op "in1" = some ty ∧ (Val.num 2).hasType ty = true := by
  apply buildGraph_literal_matches_signature_of_unique lib [node] [] uniqueLib built constructed "in1" (.num 2)
  rfl

theorem constructedDefaultTyped : ∃ ty,
    (resolvedGraphSignatures lib).inputType built.op "in2" = some ty ∧ (Val.num 0).hasType ty = true := by
  apply buildGraph_literal_matches_signature_of_unique lib [node] [] uniqueLib built constructed "in2" (.num 0)
  rfl

/-- The actual modeled standard evaluator executes the float-add definition
for arbitrary rational inputs, not just the fixture's concrete values. -/
theorem addFloatStdSem (x y : ℚ) :
    stdSem lib "ND_add_float" [("in1", .num x), ("in2", .num y)] "out" =
      some (.num (x+y)) := by
  have hpart : stdSemPartial lib "ND_add_float" [("in1", .num x), ("in2", .num y)] "out" =
      some (.num (x+y)) := by
    simp [stdSemPartial, lib, addFloat, NodeDef.outType, activeOutputs, outTypeOf,
          stdNode, Val.chans, bzip, mkVal, List.lookup]
  apply stdSem_of_partial _ _ _ _ _ hpart
  intro ty hty
  have : ty = .float := by
    simpa [stdOutputType, lib, addFloat, activeOutputs, lookupPort, Ty.ofString, Ty.builtins,
      List.lookup] using hty.symm
  subst this
  rfl

/-- `stdSem` is total: malformed arguments to a declared float output yield the
float default, while `stdSemPartial` keeps the undefined result. -/
theorem stdSem_total_on_malformed :
    stdSemPartial lib "ND_add_float" [] "out" = none ∧
    stdSem lib "ND_add_float" [] "out" = some (.num 0) := by
  constructor <;>
    simp [stdSem, stdSemPartial, stdOutputType, lib, addFloat, NodeDef.outType, activeOutputs,
      outTypeOf, stdNode, noiseNode, Val.chans, bzip, mkVal, lookupPort, Ty.ofString,
      Ty.defaultVal, Ty.builtins, List.lookup, activeOutputs]

/-- The real float-add evaluator progresses for any two float-valued,
properly named inputs; other shapes and types are outside this premise. -/
theorem addFloatTypedProgress (args : List (Str × Val))
    (hnames : args.map Prod.fst = ["in1", "in2"])
    (htyped : GraphArgsTyped (resolvedGraphSignatures lib) "ND_add_float" args) :
    ∃ value, stdSem lib "ND_add_float" args "out" = some value := by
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
        simp only [List.map_cons, Prod.fst, List.map_nil, List.cons.injEq] at hnames
        obtain ⟨hk1, hk2, _⟩ := hnames
        obtain ⟨t1, hi1, hv1⟩ := htyped "in1" v1 (by simp [List.lookup])
        obtain ⟨t2, hi2, hv2⟩ := htyped "in2" v2 (by simp [List.lookup])
        have ht1 : t1 = .float := by
          rw [signatures.1] at hi1
          exact (Option.some.inj hi1).symm
        have ht2 : t2 = .float := by
          rw [signatures.2.1] at hi2
          exact (Option.some.inj hi2).symm
        subst t1
        subst t2
        cases v1 <;> simp [Val.hasType, Ty.arity, Ty.arrayStride] at hv1
        case num x =>
          cases v2 <;> simp [Val.hasType, Ty.arity, Ty.arrayStride] at hv2
          case num y => exact ⟨.num (x+y), addFloatStdSem x y⟩

/-- Signature extraction follows inherited input and output declarations. -/
def derived : NodeDef := ⟨"ND_derived", "add", "add", none, false, [],
  some "ND_add_float", [], []⟩
def inheritedLib : List NodeDef := [derived, addFloat]

theorem inheritedSignatures :
    (resolvedGraphSignatures inheritedLib).inputType "ND_derived" "in2" = some .float ∧
    (resolvedGraphSignatures inheritedLib).outputType "ND_derived" "out" = some .float := by decide +kernel

def derivedNode : Elem := .mk "add" [("name", "d"), ("type", "float"), ("nodedef", "ND_derived")] []
def derivedBuilt : GNode Val := ⟨"d", "ND_derived", [("in1", .val (.num 0)), ("in2", .val (.num 0))]⟩

theorem inheritedDefaultsConstructed : derivedBuilt ∈ buildGraph inheritedLib [derivedNode] [] := by decide +kernel

theorem inheritedDefaultsTyped : ∃ ty,
    (resolvedGraphSignatures inheritedLib).inputType derivedBuilt.op "in2" = some ty ∧
      (Val.num 0).hasType ty = true := by
  exact buildGraph_literal_matches_signature_of_unique inheritedLib [derivedNode] []
    (uniqueNodeDefinitionsByName_of_nodup inheritedLib (by decide +kernel))
    derivedBuilt inheritedDefaultsConstructed "in2" (.num 0) (by rfl)

/-- The same audited progress contract applies to an inherited nodedef, for
any correctly named and typed argument values. -/
theorem inheritedAddTypedProgress (args : List (Str × Val))
    (hnames : args.map Prod.fst = ["in1", "in2"])
    (htyped : GraphArgsTyped (resolvedGraphSignatures inheritedLib) "ND_derived" args) :
    ∃ value, stdSem inheritedLib "ND_derived" args "out" = some value := by
  apply stdSem_float_add_typed_progress inheritedLib "ND_derived" derived args
    (resolvedGraphSignatures inheritedLib)
  · decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel
  · exact inheritedSignatures.1
  · exact hnames
  · exact htyped
  · intro ty hty
    have h : stdOutputType inheritedLib "ND_derived".toList "out".toList = some .float := by
      decide +kernel
    rw [h] at hty
    cases hty
    exact ⟨.num 0, rfl⟩

/-- Even malformed arguments cannot make the inherited float-add evaluator
return a non-float value. -/
theorem inheritedAddOutputSound (args : List (Str × Val)) (out : Str) (value : Val)
    (h : stdSemPartial inheritedLib "ND_derived" args out = some value) : value.hasType .float = true := by
  apply stdSem_float_add_output_sound inheritedLib "ND_derived" derived args out value
  · decide +kernel
  · rfl
  · decide +kernel
  · exact h

/-- A second float-add node consumes the first node's result. -/
def connectedInput : Elem := .mk "input"
  [("name", "in1"), ("type", "float"), ("nodename", "n")] []
def connectedNode : Elem := .mk "add"
  [("name", "m"), ("type", "float"), ("nodedef", "ND_add_float")] [connectedInput]
def connectedBuilt : GNode Val := ⟨"m", "ND_add_float",
  [("in1", .node "n" "out"), ("in2", .val (.num 0))]⟩
def connectedGraph := buildGraph lib [node, connectedNode] []

theorem connectedGraphShape : connectedGraph = [built, connectedBuilt] := by decide +kernel

theorem connectedInputType : GraphInputsTyped (resolvedGraphSignatures lib) connectedGraph (fun _ => none) := by
  apply buildGraph_inputs_typed_of_compatible_connections lib [node, connectedNode] [] (fun _ => none) uniqueLib
  rw [show buildGraph lib [node, connectedNode] [] = [built, connectedBuilt] from connectedGraphShape]
  intro name nd hf key src hlookup ty hty
  have hm := (findNode_some hf).1
  simp at hm
  rcases hm with rfl | rfl
  · simp only [built, List.lookup] at hlookup
    split at hlookup
    · cases hlookup; trivial
    · split at hlookup
      · cases hlookup; trivial
      · simp at hlookup
  · simp only [connectedBuilt, List.lookup] at hlookup
    split at hlookup
    · rename_i heq
      cases hlookup
      have hkey : key = "in1".toList := by simpa using heq
      subst key
      have ht : ty = .float := by
        change (resolvedGraphSignatures lib).inputType "ND_add_float" "in1" = some ty at hty
        rw [signatures.1] at hty
        exact (Option.some.inj hty).symm
      subst ty
      exact ⟨built, by simp [findNode, built, connectedBuilt], signatures.2.2⟩
    · split at hlookup
      · cases hlookup; trivial
      · simp at hlookup


theorem floatAddLib : FloatAddLibrary lib := by
  intro op nd hf
  have hm := List.mem_of_find?_eq_some hf
  have hnd : nd = addFloat := by simpa [lib] using hm
  subst nd
  have hop : op = "ND_add_float".toList := by
    have h := List.find?_some hf
    simpa [addFloat] using (beq_iff_eq.mp h).symm
  subst op
  refine ⟨rfl, ?_, ?_⟩
  · decide +kernel
  · intro out ty hty
    by_cases he : out = "out".toList
    · subst out
      rw [signatures.2.2] at hty
      exact (Option.some.inj hty).symm
    · have hn : (resolvedGraphSignatures lib).outputType "ND_add_float" out = none := by
        simp [resolvedGraphSignatures, lib, addFloat, activeOutputs, lookupPort]
        intro eq
        apply he
        exact eq.symm
      rw [hn] at hty
      contradiction


theorem connectedFloatAddInputs : GraphFloatAddInputs lib connectedGraph := by
  intro name nd hf
  have hm := (findNode_some hf).1
  rw [connectedGraphShape] at hm
  simp at hm
  rcases hm with rfl | rfl
  · exact ⟨⟨addFloat, by decide +kernel⟩, rfl, signatures.1, signatures.2.1⟩
  · exact ⟨⟨addFloat, by decide +kernel⟩, rfl, signatures.1, signatures.2.1⟩

theorem connectedSemSound : GraphSemOutputSound (resolvedGraphSignatures lib) (stdSem lib) :=
  floatAddLibrary_output_sound lib floatAddLib

theorem connectedSemProgress : GraphNodeTypedProgress (resolvedGraphSignatures lib) (stdSem lib) connectedGraph :=
  floatAddGraph_typed_progress lib connectedGraph floatAddLib connectedFloatAddInputs


def connectedRank (name : Str) := if name == "m".toList then 1 else 0

theorem connectedRootFound : findNode connectedGraph connectedBuilt.name = some connectedBuilt := by
  rw [connectedGraphShape]
  simp [findNode, built, connectedBuilt]

theorem connectedLeafFound : findNode connectedGraph built.name = some built := by
  rw [connectedGraphShape]
  simp [findNode, built]

theorem connectedRanked : WellRanked connectedGraph (fun _ => none) connectedRank := by
  rw [connectedGraphShape]
  intro nd hnd p hp
  simp at hnd
  rcases hnd with rfl | rfl
  · simp [built] at hp
    rcases hp with rfl | rfl <;> trivial
  · simp [connectedBuilt] at hp
    rcases hp with rfl | rfl
    · simp [findNode, built, connectedBuilt, connectedRank]
    · trivial

theorem connectedDemandOnlyLeaf (name out : Str)
    (h : GraphDemand connectedGraph connectedBuilt.name name out) :
    name = built.name ∧ out = "out".toList := by
  induction h with
  | direct hf hp hs =>
    have hroot : _ = connectedBuilt := Option.some.inj (hf.symm.trans connectedRootFound)
    subst_vars
    simp [connectedBuilt] at hp
    rcases hp with rfl | rfl
    · simp [built] at hs ⊢
      exact ⟨hs.1.symm, hs.2.symm⟩
    · cases hs
  | step hn hf hp hs ih =>
    obtain ⟨hn, _⟩ := ih
    subst_vars
    rw [connectedLeafFound] at hf
    cases hf
    simp [built] at hp
    rcases hp with rfl | rfl <;> cases hs

theorem connectedDemandOutputs : ∀ name out,
    GraphDemand connectedGraph connectedBuilt.name name out → ∀ nd,
    findNode connectedGraph name = some nd →
      ∃ ty, (resolvedGraphSignatures lib).outputType nd.op out = some ty := by
  intro name out hd nd hf
  obtain ⟨hn, ho⟩ := connectedDemandOnlyLeaf name out hd
  subst name
  subst out
  rw [connectedLeafFound] at hf
  cases hf
  exact ⟨.float, signatures.2.2⟩

/-- Input evaluation of the constructed connected graph follows from the
real float-add semantics and typed graph contracts, not global totality. -/
theorem constructedConnectedInputsSucceed : ∃ args, ∃ fuel,
    evalGraphInputs (stdSem lib) connectedGraph (fun _ => none) fuel connectedBuilt.ins = some args := by
  exact graphInputs_total_of_typed (resolvedGraphSignatures lib) (stdSem lib) connectedGraph
    (fun _ => none) connectedBuilt connectedRootFound connectedRank connectedRanked connectedSemSound
    connectedInputType (connectedSemProgress.demand (resolvedGraphSignatures lib) (stdSem lib)
      connectedGraph connectedBuilt.name) connectedDemandOutputs

/-- The constructed graph evaluates the authored value through both add
nodes, including the defaulted zero inputs. -/
theorem constructedConnectedResult :
    evalNode (stdSem lib) connectedGraph (fun _ => none) 2 connectedBuilt.name "out" =
      some (.num 2) := by decide +kernel

/-- Missing required inputs with no default are not silently constructed. -/
def required : Port := ⟨"required", "float", none, none⟩
theorem missingRequired : inputSrc node required = none := by decide +kernel

end GraphResolvedTypingTest
