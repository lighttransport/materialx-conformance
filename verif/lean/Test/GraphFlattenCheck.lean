import MtlxSpec.GraphFlattenCheck
import Test.GraphOutputCheck
open MtlxSpec GraphFloatBinaryTest GraphTypeCheckTest GraphRankCheckTest GraphOutputCheckTest
namespace GraphFlattenCheckTest

def inner : GNode Val := ⟨"inner", "ND_add_float", []⟩
def recursive : GNode Val := ⟨"inner", "ND_multiply_float", []⟩
def sig := resolvedGraphSignatures mixedLib

theorem acceptsAndConstructs :
    (tryFlattenCall sig goodIface mixedGraph "m" [inner] [] [] outputs declarations).isSome = true := by
  decide +kernel

theorem rejectsMissingCall :
    (tryFlattenCall sig goodIface mixedGraph "missing" [inner] [] [] outputs declarations).isNone = true := by
  decide +kernel

theorem rejectsRecursiveBody :
    (tryFlattenCall sig goodIface mixedGraph "m" [recursive] [] [] outputs declarations).isNone = true := by
  decide +kernel

theorem rejectsInvalidOutput :
    (tryFlattenCall sig goodIface mixedGraph "m" [inner] [] [] [badNode] declarations).isNone = true := by
  decide +kernel

theorem bodyCheckerRejectsShadowedRecursion :
    checkGraphNoOperation [inner, recursive] "ND_multiply_float" = false := by decide +kernel

/-- The constructed body node is present under the automatically generated name. -/
theorem constructedBodyPresent :
    ∃ pair, tryFlattenCall sig goodIface mixedGraph "m" [inner] [] [] outputs declarations = some pair ∧
      (flattenFreshName mixedGraph inner.name) ∈ pair.1.map GNode.name := by
  decide +kernel

end GraphFlattenCheckTest
