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
def geomAddIndexedDef : NodeDef := { geomAddDef with
  inputs := [⟨"in1", "vector2", none, some "uv1"⟩, ⟨"in2", "vector2", some "1,1", none⟩] }
def geomAddNode : Elem := .mk "add" [("name", "add1"), ("nodedef", "ND_add_vector2")] []
def geomGraph : Elem := .mk "nodegraph" [("name", "NG_geom")] [geomAddNode]
def geomRoot : Elem := .mk "materialx" [] []

theorem graphEvaluationUsesGeometryDefault :
    evalInGraphWithGeom [geomAddDef] geomRoot geomGraph "add1" "out"
      (fun name => if name == "UV0" then some (.agg [2, 3]) else none) =
      some (.agg [3, 4]) := by
  decide +kernel

def indexedGeomElem : Elem := .mk "geompropdef"
  [("name", "uv1"), ("geomprop", "texcoord"), ("type", "vector2"),
   ("space", "object"), ("index", "1")] []
def indexedGeomDef : GeomPropDef := GeomPropDef.ofElem indexedGeomElem
def geomReqSample (req : GeomRequest) : Option Val :=
  if req.name == "uv1" && req.geomprop == some "texcoord" && req.ty == .vector2 &&
      req.space == some "object" && req.index == some "1"
  then some (.agg [5, 7]) else none

theorem geompropDefinitionPreservesSpaceAndIndex :
    indexedGeomDef = ⟨"uv1", some "texcoord", "vector2", some "object", some "1"⟩ := by
  decide +kernel

theorem indexedGeometryRequestUsesDeclarationMetadata :
    inputSrcWithGeomDefs geomNode
      ⟨"uv", "vector2", none, some "uv1"⟩ [indexedGeomDef] geomReqSample =
        some (.val (.agg [5, 7])) := by
  decide +kernel

theorem graphEvaluationPassesIndexedGeometryRequest :
    evalInGraphWithGeomDefs [geomAddIndexedDef] geomRoot geomGraph "add1" "out"
      [indexedGeomDef] geomReqSample = some (.agg [6, 8]) := by
  decide +kernel

theorem missingGeometryDeclarationDoesNotSample :
    inputSrcWithGeomDefs geomNode
      ⟨"uv", "vector2", none, some "missing"⟩ [indexedGeomDef] geomReqSample = none := by
  decide +kernel

theorem mismatchedDeclarationTypeIsRejected :
    inputSrcWithGeomDefs geomNode
      ⟨"uv", "vector2", none, some "uv1"⟩
      [{indexedGeomDef with ty := "vector3"}] geomReqSample = none := by
  decide +kernel

theorem authoredGeometryInputBindingTakesPrecedence :
    inputSrcWithGeomDefs
      (.mk "geom" [] [.mk "input" [("name", "uv"), ("value", "3,4")] []])
      ⟨"uv", "vector2", none, some "uv1"⟩ [indexedGeomDef] geomReqSample =
        some (.val (.agg [3, 4])) := by
  decide +kernel

def testSpaces : SpaceTransformsQ :=
  { modelToWorld := ⟨⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩, ⟨0, 0, 0⟩⟩
    worldToModel := ⟨⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩, ⟨0, 0, 0⟩⟩
    objectToWorld := ⟨⟨2, 0, 0, 0, 3, 0, 0, 0, 4⟩, ⟨1, 2, 3⟩⟩
    worldToObject := ⟨⟨1 / 2, 0, 0, 0, 1 / 3, 0, 0, 0, 1 / 4⟩,
      ⟨-1 / 2, -2 / 3, -3 / 4⟩⟩
    viewToWorld := ⟨⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩, ⟨0, 0, 0⟩⟩
    worldToView := ⟨⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩, ⟨0, 0, 0⟩⟩ }

theorem objectPointTransformsWithTranslation :
    transformSpace3Q testSpaces .point "object" "world" ⟨1, 2, 3⟩ = ⟨3, 8, 15⟩ := by
  decide +kernel

theorem objectDirectionIgnoresTranslation :
    transformSpace3Q testSpaces .direction "object" "world" ⟨1, 2, 3⟩ = ⟨2, 6, 12⟩ := by
  decide +kernel

theorem worldPointReturnsToObject :
    transformSpace3Q testSpaces .point "world" "object" ⟨3, 8, 15⟩ = ⟨1, 2, 3⟩ := by
  decide +kernel

theorem modelAndWorldIdentityContext :
    transformSpace3Q testSpaces .point "model" "world" ⟨1, 2, 3⟩ = ⟨1, 2, 3⟩ := by
  decide +kernel

theorem testSpaceTransformsAreConsistent :
    spaceTransformsConsistentQ testSpaces = true := by
  decide +kernel

theorem checkedTransformRejectsInconsistentPair :
    let badSpaces := { testSpaces with
      worldToObject := { testSpaces.worldToObject with
        linear := { testSpaces.worldToObject.linear with m00 := 1 } } }
    transformSpace3QChecked badSpaces .point "world" "object" ⟨3, 8, 15⟩ = none := by
  decide +kernel

theorem checkedTransformAcceptsConsistentPair :
    transformSpace3QChecked testSpaces .point "world" "object" ⟨3, 8, 15⟩ =
      some ⟨1, 2, 3⟩ := by
  decide +kernel

theorem worldNormalUsesInverseTransposeBeforeNormalization :
    transformSpace3Q testSpaces .normal "world" "object" ⟨3 / 2, 4 / 3, 0⟩ = ⟨3, 4, 0⟩ := by
  decide +kernel

theorem worldNormalUsesInverseTransposeAndNormalizes :
    transformSpace3QChecked testSpaces .normal "world" "object" ⟨3 / 2, 4 / 3, 0⟩ =
      some ⟨3 / 5, 4 / 5, 0⟩ := by
  decide +kernel

theorem zeroNormalRemainsZero :
    normalizeVec3QExact ⟨0, 0, 0⟩ = some ⟨0, 0, 0⟩ := by
  decide +kernel

theorem irrationalNormalMagnitudeIsOutsideExactModel :
    normalizeVec3QExact ⟨1, 1, 0⟩ = none := by
  decide +kernel

def positionAliasDef : GeomPropDef :=
  ⟨"Pobject", some "position", "vector3", some "object", none⟩
def positionNodeDef : NodeDef := ⟨"ND_add_position", "add", "add", none, false, "", none,
  [⟨"in1", "vector3", none, some "Pobject"⟩, ⟨"in2", "vector3", some "0,0,0", none⟩],
  [⟨"out", "vector3", none, none⟩]⟩
def positionNode : Elem := .mk "add" [("name", "addPosition"), ("nodedef", "ND_add_position")] []
def positionGraph : Elem := .mk "nodegraph" [("name", "NG_position")] [positionNode]

theorem documentGraphEvaluationTransformsPositionDefault :
    evalInGraphWithGeomDefs [positionNodeDef] geomRoot positionGraph "addPosition" "out"
      [positionAliasDef] (fun request =>
        if request.geomprop == some "position" then
          match transformSpace3QChecked testSpaces .point "world" (request.space.getD "object")
              ⟨3, 8, 15⟩ with
          | some p => some (Val.agg [p.x, p.y, p.z])
          | none => none
        else none) = some (.agg [1, 2, 3]) := by
  decide +kernel

end GraphCoverageTest
