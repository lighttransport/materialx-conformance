import MtlxSpec.GraphBodyTyping
import Test.GraphBodyCheck
open MtlxSpec GraphFloatBinaryTest GraphTypeCheckTest GraphRankCheckTest GraphOutputCheckTest GraphFlattenCheckTest GraphBodyCheckTest
namespace GraphBodyTypingTest

def wrongLiteral : GNode Val := ⟨"inner", "ND_add_float", [("in1", .val (.bool true))]⟩
def wrongInput : GNode Val := ⟨"inner", "ND_add_float", [("absent", .val (.num 1))]⟩
def wrongNodePort : GNode Val := ⟨"inner", "ND_add_float", [("in1", .node "other" "missing")]⟩
def producer : GNode Val := ⟨"other", "ND_add_float", []⟩
def wrongOutput : GOutput Val := ⟨"out", .node "inner" "missing"⟩
def missingCallOutput : GOutput Val := ⟨"missing", .node "inner" "out"⟩

theorem validBodyTypes :
    checkMappedBodyTypes sig mixedGraph goodIface multiplyBuilt [bodyNode] interfaceMap [bodyResult] = true := by decide +kernel

theorem typedStepAccepts :
    (tryFlattenCallWithTypedBody sig goodIface mixedGraph "m" [bodyNode] interfaceMap [bodyResult]
      outputs declarations).isSome = true := by decide +kernel

theorem rejectsWrongTypesAndPorts :
    checkMappedBodyTypes sig mixedGraph goodIface multiplyBuilt [wrongLiteral] interfaceMap [] = false ∧
    checkMappedBodyTypes sig mixedGraph goodIface multiplyBuilt [wrongInput] interfaceMap [] = false ∧
    checkMappedBodyTypes sig mixedGraph goodIface multiplyBuilt [producer, wrongNodePort] interfaceMap [] = false ∧
    checkMappedBodyTypes sig mixedGraph goodIface multiplyBuilt [bodyNode] interfaceMap [wrongOutput] = false ∧
    checkMappedBodyTypes sig mixedGraph goodIface multiplyBuilt [bodyNode] interfaceMap [missingCallOutput] = false ∧
    checkMappedBodyTypes sig mixedGraph goodIface multiplyBuilt [bodyNode] [("x", "missing")] [bodyResult] = false := by
  decide +kernel

theorem strictTypedStepRejectsWrongOutputPort :
    (tryFlattenCallWithTypedBody sig goodIface mixedGraph "m" [bodyNode] interfaceMap [wrongOutput]
      outputs declarations).isNone = true := by decide +kernel

end GraphBodyTypingTest
