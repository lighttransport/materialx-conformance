import MtlxSpec.GraphCoverage
import Test.GraphBodyTyping
open MtlxSpec GraphFloatBinaryTest GraphTypeCheckTest GraphRankCheckTest GraphOutputCheckTest GraphFlattenCheckTest GraphBodyCheckTest GraphBodyTypingTest
namespace GraphCoverageTest

def missingDefault : GNode Val := ⟨"inner", "ND_add_float", [("in1", .val (.num 1))]⟩
def unknownOp : GNode Val := ⟨"inner", "unknown", []⟩
def base : NodeDef := ⟨"base", "x", "x", none, false, [], none,
  [⟨"baseInput", "float", none, none⟩], [⟨"baseOut", "float", none, none⟩]⟩
def derived : NodeDef := ⟨"derived", "x", "x", none, false, [], some "base",
  [⟨"ownInput", "float", none, none⟩], [⟨"ownOut", "float", none, none⟩]⟩
def inheritedLib : List NodeDef := [base, derived]
def incompleteDerived : GNode Val := ⟨"n", "derived", [("ownInput", .val (.num 1))]⟩
def completeDerived : GNode Val := ⟨"n", "derived", [("ownInput", .val (.num 1)), ("baseInput", .val (.num 2))]⟩
def ownOutput : GOutput Val := ⟨"ownOut", .val (.num 1)⟩
def baseOutput : GOutput Val := ⟨"baseOut", .val (.num 2)⟩

theorem validInputCoverage : checkGraphInputCoverage mixedLib mixedGraph = true ∧
    checkGraphInputCoverage mixedLib [bodyNode] = true := by decide +kernel

theorem rejectsMissingResolvedBindings :
    checkNodeInputCoverage mixedLib missingDefault = false ∧
    checkNodeInputCoverage mixedLib unknownOp = false ∧
    checkNodeInputCoverage inheritedLib incompleteDerived = false ∧
    checkNodeInputCoverage inheritedLib completeDerived = true := by decide +kernel

theorem inheritedOutputsNeedCoverage :
    checkGraphOutputCoverage (nodeDefOutputDeclarations inheritedLib derived) [ownOutput] = false ∧
    checkGraphOutputCoverage (nodeDefOutputDeclarations inheritedLib derived) [ownOutput, baseOutput] = true := by decide +kernel

theorem fullStepAccepts :
    (tryFlattenCallWithCoverage mixedLib goodIface mixedGraph "m" [bodyNode] interfaceMap [bodyResult]
      outputs declarations).isSome = true := by decide +kernel

theorem fullStepRejectsMissingOutput :
    (tryFlattenCallWithCoverage mixedLib goodIface mixedGraph "m" [bodyNode] interfaceMap []
      outputs declarations).isNone = true := by decide +kernel

theorem fullStepRejectsMissingBodyInput :
    (tryFlattenCallWithCoverage mixedLib goodIface mixedGraph "m" [missingDefault] interfaceMap [bodyResult]
      outputs declarations).isNone = true := by decide +kernel

def geomPortElem : Elem := .mk "input"
  [("name", "uv"), ("type", "vector2"), ("defaultgeomprop", "UV0")] []
def geomBase : NodeDef := ⟨"geom_base", "x", "x", none, false, [], none,
  [Port.ofElem geomPortElem], [⟨"out", "float", none, none⟩]⟩
def geomDerived : NodeDef := ⟨"geom_derived", "x", "x", none, false, [], some "geom_base",
  [], []⟩

theorem geompropParsed : (Port.ofElem geomPortElem).defaultGeomProp = some "UV0" := by
  decide +kernel

theorem geompropInherited :
    ((activeInputs [geomBase, geomDerived] 2 geomDerived).head?).bind (·.defaultGeomProp) =
      some "UV0" := by
  decide +kernel

end GraphCoverageTest
