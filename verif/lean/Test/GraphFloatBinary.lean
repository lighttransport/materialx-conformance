import MtlxSpec.GraphFloatBinary
import Test.GraphResolvedTyping
open MtlxSpec

namespace GraphFloatBinaryTest

/-- Every selected category dispatches to the exact rational operation. -/
theorem allBinaryNodes (kind : FloatBinaryOp) (x y : ℚ) :
    stdNode kind.category "float" [("in1", .num x), ("in2", .num y)] "out" =
      some (.num (kind.apply x y)) := stdNode_float_binary_typed kind x y "out"

theorem examples :
    stdNode "add" "float" [("in1", .num 6), ("in2", .num 2)] "out" = some (.num 8) ∧
    stdNode "subtract" "float" [("in1", .num 6), ("in2", .num 2)] "out" = some (.num 4) ∧
    stdNode "multiply" "float" [("in1", .num 6), ("in2", .num 2)] "out" = some (.num 12) ∧
    stdNode "divide" "float" [("in1", .num 6), ("in2", .num 2)] "out" = some (.num 3) ∧
    stdNode "modulo" "float" [("in1", .num 7), ("in2", .num 2)] "out" = some (.num 1) ∧
    stdNode "min" "float" [("in1", .num 6), ("in2", .num 2)] "out" = some (.num 2) ∧
    stdNode "max" "float" [("in1", .num 6), ("in2", .num 2)] "out" = some (.num 6) := by
  decide +kernel

/-- The prior actual connected graph is also covered by the wider subset. -/
theorem addLibraryIsBinary : FloatBinaryLibrary GraphResolvedTypingTest.lib := by
  intro op nd hf
  obtain ⟨hcat, hty, hout⟩ := GraphResolvedTypingTest.floatAddLib op nd hf
  exact ⟨⟨.add, hcat⟩, hty, hout⟩

theorem connectedBinaryProgress : GraphNodeTypedProgress
    (resolvedGraphSignatures GraphResolvedTypingTest.lib)
    (stdSem GraphResolvedTypingTest.lib) GraphResolvedTypingTest.connectedGraph :=
  floatBinaryGraph_typed_progress GraphResolvedTypingTest.lib GraphResolvedTypingTest.connectedGraph
    addLibraryIsBinary GraphResolvedTypingTest.connectedFloatAddInputs

/-- An actual library may mix distinct proved scalar binary categories. -/
def multiplyFloat : NodeDef := ⟨"ND_multiply_float", "multiply", "multiply", none, false, [], none,
  [⟨"in1", "float", some "1.0", none⟩, ⟨"in2", "float", some "1.0", none⟩], [⟨"out", "float", none, none⟩]⟩
def mixedLib : List NodeDef := [GraphResolvedTypingTest.addFloat, multiplyFloat]

theorem mixedLibrary : FloatBinaryLibrary mixedLib := by
  apply FloatBinaryLibrary.of_members
  intro nd hm
  simp [mixedLib] at hm
  rcases hm with rfl | rfl
  · refine ⟨⟨.add, rfl⟩, ?_, ?_⟩
    · decide +kernel
    · intro port hp
      simp [activeOutputs, mixedLib, GraphResolvedTypingTest.addFloat] at hp
      subst port
      decide +kernel
  · refine ⟨⟨.multiply, rfl⟩, ?_, ?_⟩
    · decide +kernel
    · intro port hp
      simp [activeOutputs, mixedLib, multiplyFloat] at hp
      subst port
      decide +kernel

/-- Each selected operation is correct after real nodedef dispatch. -/
theorem mixedSemantics (x y : ℚ) :
    stdSem mixedLib "ND_add_float" [("in1", .num x), ("in2", .num y)] "out" = some (.num (x+y)) ∧
    stdSem mixedLib "ND_multiply_float" [("in1", .num x), ("in2", .num y)] "out" = some (.num (x*y)) := by
  have ha : stdSemPartial mixedLib "ND_add_float".toList [("in1".toList, .num x), ("in2".toList, .num y)] "out".toList =
      some (.num (x+y)) := by
    simp [stdSemPartial, mixedLib, GraphResolvedTypingTest.addFloat, multiplyFloat,
      NodeDef.outType, activeOutputs, outTypeOf, stdNode, Val.chans, bzip, mkVal, List.lookup, isMatrixTy]
  have hm : stdSemPartial mixedLib "ND_multiply_float".toList [("in1".toList, .num x), ("in2".toList, .num y)] "out".toList =
      some (.num (x*y)) := by
    simp [stdSemPartial, mixedLib, GraphResolvedTypingTest.addFloat, multiplyFloat,
      NodeDef.outType, activeOutputs, outTypeOf, stdNode, Val.chans, bzip, mkVal, List.lookup, isMatrixTy]
  have ta : stdOutputType mixedLib "ND_add_float".toList "out".toList = some .float := by decide +kernel
  have tm : stdOutputType mixedLib "ND_multiply_float".toList "out".toList = some .float := by decide +kernel
  constructor
  · apply stdSem_of_partial _ _ _ _ _ ha
    intro ty hty; rw [ta] at hty; cases hty; rfl
  · apply stdSem_of_partial _ _ _ _ _ hm
    intro ty hty; rw [tm] at hty; cases hty; rfl


def fromAdd : Elem := .mk "input" [("name", "in1"), ("type", "float"), ("nodename", "n")] []
def factor : Elem := .mk "input" [("name", "in2"), ("type", "float"), ("value", "3.0")] []
def multiplyNode : Elem := .mk "multiply"
  [("name", "m"), ("type", "float"), ("nodedef", "ND_multiply_float")] [fromAdd, factor]
def multiplyBuilt : GNode Val := ⟨"m", "ND_multiply_float",
  [("in1", .node "n" "out"), ("in2", .val (.num 3))]⟩
def mixedGraph := buildGraph mixedLib [GraphResolvedTypingTest.node, multiplyNode] []

theorem mixedGraphShape : mixedGraph = [GraphResolvedTypingTest.built, multiplyBuilt] := by decide +kernel

theorem mixedGraphInputs : GraphFloatBinaryInputs mixedLib mixedGraph := by
  intro name nd hf
  have hm := (findNode_some hf).1
  rw [mixedGraphShape] at hm
  simp at hm
  rcases hm with rfl | rfl
  · refine ⟨⟨GraphResolvedTypingTest.addFloat, ?_⟩, rfl, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨⟨multiplyFloat, ?_⟩, rfl, ?_, ?_⟩ <;> decide +kernel

theorem mixedGraphProgress : GraphNodeTypedProgress (resolvedGraphSignatures mixedLib)
    (stdSem mixedLib) mixedGraph :=
  floatBinaryGraph_typed_progress mixedLib mixedGraph mixedLibrary mixedGraphInputs

theorem mixedGraphSound : GraphSemOutputSound (resolvedGraphSignatures mixedLib) (stdSem mixedLib) :=
  floatBinaryLibrary_output_sound mixedLib mixedLibrary

theorem mixedLibUnique : UniqueNodeDefinitionsByName mixedLib := by
  apply uniqueNodeDefinitionsByName_of_nodup
  decide +kernel

theorem mixedGraphInputsTyped : GraphInputsTyped (resolvedGraphSignatures mixedLib) mixedGraph (fun _ => none) := by
  apply buildGraph_inputs_typed_of_compatible_connections mixedLib
    [GraphResolvedTypingTest.node, multiplyNode] [] (fun _ => none) mixedLibUnique
  rw [show buildGraph mixedLib [GraphResolvedTypingTest.node, multiplyNode] [] =
    [GraphResolvedTypingTest.built, multiplyBuilt] from mixedGraphShape]
  intro name nd hf key src hlookup ty hty
  have hm := (findNode_some hf).1
  simp at hm
  rcases hm with rfl | rfl
  · simp only [GraphResolvedTypingTest.built, List.lookup] at hlookup
    split at hlookup
    · cases hlookup; trivial
    · split at hlookup
      · cases hlookup; trivial
      · simp at hlookup
  · simp only [multiplyBuilt, List.lookup] at hlookup
    split at hlookup
    · rename_i heq
      cases hlookup
      have hkey : key = "in1".toList := by simpa using heq
      subst key
      have hin : (resolvedGraphSignatures mixedLib).inputType "ND_multiply_float" "in1" = some .float := by decide +kernel
      have ht : ty = .float := by
        change (resolvedGraphSignatures mixedLib).inputType "ND_multiply_float" "in1" = some ty at hty
        rw [hin] at hty
        exact (Option.some.inj hty).symm
      subst ty
      refine ⟨GraphResolvedTypingTest.built, ?_, ?_⟩
      · simp [findNode, GraphResolvedTypingTest.built, multiplyBuilt]
      · decide +kernel
    · split at hlookup
      · cases hlookup; trivial
      · simp at hlookup

def mixedRank (name : Str) := if name == "m".toList then 1 else 0

theorem mixedRootFound : findNode mixedGraph multiplyBuilt.name = some multiplyBuilt := by
  rw [mixedGraphShape]
  simp [findNode, GraphResolvedTypingTest.built, multiplyBuilt]

theorem mixedLeafFound : findNode mixedGraph GraphResolvedTypingTest.built.name = some GraphResolvedTypingTest.built := by
  rw [mixedGraphShape]
  simp [findNode, GraphResolvedTypingTest.built]

theorem mixedRanked : WellRanked mixedGraph (fun _ => none) mixedRank := by
  rw [mixedGraphShape]
  intro nd hnd p hp
  simp at hnd
  rcases hnd with rfl | rfl
  · simp [GraphResolvedTypingTest.built] at hp
    rcases hp with rfl | rfl <;> trivial
  · simp [multiplyBuilt] at hp
    rcases hp with rfl | rfl
    · simp [findNode, GraphResolvedTypingTest.built, multiplyBuilt, mixedRank]
    · trivial

theorem mixedDemandOnlyLeaf (name out : Str)
    (h : GraphDemand mixedGraph multiplyBuilt.name name out) :
    name = GraphResolvedTypingTest.built.name ∧ out = "out".toList := by
  induction h with
  | direct hf hp hs =>
    have hroot : _ = multiplyBuilt := Option.some.inj (hf.symm.trans mixedRootFound)
    subst_vars
    simp [multiplyBuilt] at hp
    rcases hp with rfl | rfl
    · simp [GraphResolvedTypingTest.built] at hs ⊢
      exact ⟨hs.1.symm, hs.2.symm⟩
    · cases hs
  | step hn hf hp hs ih =>
    obtain ⟨hn, _⟩ := ih
    subst_vars
    rw [mixedLeafFound] at hf
    cases hf
    simp [GraphResolvedTypingTest.built] at hp
    rcases hp with rfl | rfl <;> cases hs

theorem mixedDemandOutputs : ∀ name out, GraphDemand mixedGraph multiplyBuilt.name name out → ∀ nd,
    findNode mixedGraph name = some nd → ∃ ty, (resolvedGraphSignatures mixedLib).outputType nd.op out = some ty := by
  intro name out hd nd hf
  obtain ⟨hn, ho⟩ := mixedDemandOnlyLeaf name out hd
  subst name
  subst out
  rw [mixedLeafFound] at hf
  cases hf
  exact ⟨.float, by decide +kernel⟩

theorem mixedInputsSucceed : ∃ args, ∃ fuel,
    evalGraphInputs (stdSem mixedLib) mixedGraph (fun _ => none) fuel multiplyBuilt.ins = some args := by
  exact graphInputs_total_of_typed (resolvedGraphSignatures mixedLib) (stdSem mixedLib) mixedGraph
    (fun _ => none) multiplyBuilt mixedRootFound mixedRank mixedRanked mixedGraphSound
    mixedGraphInputsTyped (mixedGraphProgress.demand (resolvedGraphSignatures mixedLib) (stdSem mixedLib)
      mixedGraph multiplyBuilt.name) mixedDemandOutputs

/-- The authored add node feeds a multiply node: (2 + 0) × 3 = 6. -/
theorem mixedGraphResult :
    evalNode (stdSem mixedLib) mixedGraph (fun _ => none) 2 multiplyBuilt.name "out" =
      some (.num 6) := by decide +kernel

/-- Typed progress does not assert that malformed input values are accepted. -/
theorem malformedInputsRejected :
    stdNode "multiply" "float" [("in1", .str "bad"), ("in2", .num 2)] "out" = none := by
  decide +kernel

end GraphFloatBinaryTest
