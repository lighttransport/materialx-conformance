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


def geomNodeDef : NodeDef := ⟨"ND_geom", "geom", "geom", none, false, "", none,
  [Port.ofElem geomPortElem], [⟨"out", "vector2", none, none⟩]⟩
def geomNode : Elem := .mk "geom" [("name", "geom"), ("nodedef", "ND_geom")] []
def geomPoint : Val := .agg [1, 2]
def geomEnv : Str → Option Val := fun name => if name == "UV0" then some geomPoint else none

theorem geometryDefaultResolvesAtPoint :
    inputSrcWithGeom geomNode (Port.ofElem geomPortElem) geomEnv = some (.val geomPoint) := by
  decide +kernel

theorem authoredValueOverridesGeometryDefault :
    inputSrcWithGeom (.mk "geom" [] [.mk "input" [("name", "uv"), ("value", "3,4")] []])
      (Port.ofElem geomPortElem) geomEnv = some (.val (.agg [3, 4])) := by
  decide +kernel

theorem missingOrIllTypedGeometryDefaultIsUnbound :
    inputSrcWithGeom geomNode (Port.ofElem geomPortElem) (fun _ => none) = none ∧
    inputSrcWithGeom geomNode (Port.ofElem geomPortElem) (fun _ => some (.num 2)) = none := by
  decide +kernel

theorem geometryGraphCarriesPointValue :
    buildGraphWithGeom [geomNodeDef] [geomNode] [] geomEnv =
      [⟨"geom", "ND_geom", [("uv", .val geomPoint)]⟩] := by
  decide +kernel


def geomAddDef : NodeDef := ⟨"ND_add_vector2", "add", "add", none, false, "", none,
  [⟨"in1", "vector2", none, some "UV0"⟩, ⟨"in2", "vector2", some "1,1", none⟩],
  [⟨"out", "vector2", none, none⟩]⟩
def geomAddNode : Elem := .mk "add" [("name", "add1"), ("nodedef", "ND_add_vector2")] []
def geomGraph : Elem := .mk "nodegraph" [("name", "NG_geom")] [geomAddNode]
def geomRoot : Elem := .mk "materialx" [] []

theorem graphEvaluationUsesGeometryDefault :
    evalInGraphWithGeom [geomAddDef] geomRoot geomGraph "add1" "out"
      (fun name => if name == "UV0" then some (.agg [2, 3]) else none) =
      some (.agg [3, 4]) := by
  decide +kernel

end GraphCoverageTest
