import MtlxSpec.GraphBodyCheck
import Test.GraphFlattenCheck
open MtlxSpec GraphFloatBinaryTest GraphTypeCheckTest GraphRankCheckTest GraphOutputCheckTest GraphFlattenCheckTest
namespace GraphBodyCheckTest

def bodyNode : GNode Val := ⟨"inner", "ND_add_float", [("in1", .iface "x"), ("in2", .val (.num 1))]⟩
def bodyResult : GOutput Val := ⟨"out", .node "inner" "out"⟩
def interfaceMap : List (Str × Str) := [("x", "in1")]
def missingInterface : GNode Val := ⟨"inner", "ND_add_float", [("in1", .iface "absent")]⟩
def missingNode : GNode Val := ⟨"inner", "ND_add_float", [("in1", .node "absent" "out")]⟩
def cycleNode : GNode Val := ⟨"inner", "ND_add_float", [("in1", .node "inner" "out")]⟩

theorem acceptsBoundBody : checkFlattenBody [bodyNode] multiplyBuilt.ins interfaceMap [bodyResult] = true := by decide +kernel

theorem strictStepAccepts :
    (tryFlattenCallWithBodyCheck sig goodIface mixedGraph "m" [bodyNode] interfaceMap [bodyResult]
      outputs declarations).isSome = true := by decide +kernel

theorem rejectsDanglingSources :
    checkFlattenBody [missingInterface] multiplyBuilt.ins interfaceMap [bodyResult] = false ∧
    checkFlattenBody [missingNode] multiplyBuilt.ins interfaceMap [bodyResult] = false ∧
    checkFlattenBody [bodyNode] multiplyBuilt.ins [] [bodyResult] = false ∧
    checkFlattenBody [bodyNode] multiplyBuilt.ins [("x", "missing")] [bodyResult] = false ∧
    checkFlattenBody [bodyNode] multiplyBuilt.ins interfaceMap [⟨"out", .node "missing" "out"⟩] = false := by
  decide +kernel

theorem rejectsBodyCycle : checkFlattenBody [cycleNode] multiplyBuilt.ins interfaceMap [bodyResult] = false := by decide +kernel

theorem strictStepRejectsMissingInterface :
    (tryFlattenCallWithBodyCheck sig goodIface mixedGraph "m" [missingInterface] interfaceMap [bodyResult]
      outputs declarations).isNone = true := by decide +kernel

end GraphBodyCheckTest
