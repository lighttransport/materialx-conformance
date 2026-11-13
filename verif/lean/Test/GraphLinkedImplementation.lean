import MtlxSpec.GraphLinkedImplementation
import Test.GraphImplementation
open MtlxSpec GraphFloatBinaryTest GraphTypeCheckTest GraphOutputCheckTest GraphImplementationTest
namespace GraphLinkedImplementationTest

def linkedGraph : Elem := .mk "nodegraph" [("name", "NG_shared")] [bodyElem, outElem]
def impl : Elem := .mk "implementation" [("name", "IM_link"), ("nodedef", "ND_multiply_float"), ("nodegraph", "NG_shared")] []
def linkedRoot : Elem := .mk "materialx" [] [impl, linkedGraph]
def missingRoot : Elem := .mk "materialx" [] [impl]
def ambiguousRoot : Elem := .mk "materialx" [] [impl, impl, linkedGraph]
def duplicateGraphRoot : Elem := .mk "materialx" [] [impl, linkedGraph, linkedGraph]
def mixedRoot : Elem := .mk "materialx" [] [graph, impl, linkedGraph]
def targetImpl : Elem := .mk "implementation" [("name", "IM_link"), ("nodedef", "ND_multiply_float"), ("nodegraph", "NG_shared"), ("target", "genglsl")] []

theorem directAndLinkedSelect :
    (selectUniqueImplementationGraph root "ND_multiply_float").isSome = true ∧
    (selectUniqueImplementationGraph linkedRoot "ND_multiply_float").isSome = true := by decide +kernel

theorem linkedFlattenAccepted :
    (tryFlattenUniqueImplementation mixedLib linkedRoot goodIface mixedGraph "m" outputs declarations).isSome = true := by decide +kernel

theorem rejectsUnresolvedAndAmbiguous :
    (selectUniqueImplementationGraph missingRoot "ND_multiply_float").isNone = true ∧
    (selectUniqueImplementationGraph ambiguousRoot "ND_multiply_float").isNone = true ∧
    (selectUniqueImplementationGraph duplicateGraphRoot "ND_multiply_float").isNone = true ∧
    (selectUniqueImplementationGraph mixedRoot "ND_multiply_float").isNone = true ∧
    (selectUniqueImplementationGraph (.mk "materialx" [] [targetImpl, linkedGraph]) "ND_multiply_float").isNone = true := by decide +kernel

end GraphLinkedImplementationTest
