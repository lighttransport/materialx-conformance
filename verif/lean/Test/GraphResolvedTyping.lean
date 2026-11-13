import MtlxSpec.GraphResolvedTyping
open MtlxSpec

namespace GraphResolvedTypingTest

deriving instance DecidableEq for Src
deriving instance DecidableEq for GNode

def addFloat : NodeDef := ⟨"ND_add_float", "add", "add", none, false, [], none,
  [⟨"in1", "float", some "0.0"⟩, ⟨"in2", "float", some "0.0"⟩],
  [⟨"out", "float", none⟩]⟩
def lib : List NodeDef := [addFloat]
def input : Elem := .mk "input" [("name", "in1"), ("type", "float"), ("value", "2.0")] []
def node : Elem := .mk "add" [("name", "n"), ("type", "float"), ("nodedef", "ND_add_float")] [input]
def built : GNode Val := ⟨"n", "ND_add_float", [("in1", .val (.num 2)), ("in2", .val (.num 0))]⟩

theorem signatures :
    (resolvedGraphSignatures lib).inputType "ND_add_float" "in1" = some .float ∧
    (resolvedGraphSignatures lib).inputType "ND_add_float" "in2" = some .float ∧
    (resolvedGraphSignatures lib).outputType "ND_add_float" "out" = some .float := by decide +kernel

theorem inputAuthored : inputSrc node (⟨"in1", "float", some "0.0"⟩ : Port) = some (.val (.num 2)) := by decide +kernel

theorem inputDefault : inputSrc node (⟨"in2", "float", some "0.0"⟩ : Port) = some (.val (.num 0)) := by decide +kernel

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
  simp [stdSem, lib, addFloat, NodeDef.outType, activeOutputs, outTypeOf,
        stdNode, Val.chans, bzip, mkVal, List.lookup]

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

/-- Missing required inputs with no default are not silently constructed. -/
def required : Port := ⟨"required", "float", none⟩
theorem missingRequired : inputSrc node required = none := by decide +kernel

end GraphResolvedTypingTest
