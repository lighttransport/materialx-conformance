import MtlxSpec.GraphImplementation
import Test.GraphCoverage
open MtlxSpec GraphFloatBinaryTest GraphTypeCheckTest GraphRankCheckTest GraphOutputCheckTest GraphFlattenCheckTest GraphBodyCheckTest GraphBodyTypingTest GraphCoverageTest
namespace GraphImplementationTest

def bodyInput : Elem := .mk "input" [("name", "in1"), ("type", "float"), ("interfacename", "in1")] []
def bodyLiteral : Elem := .mk "input" [("name", "in2"), ("type", "float"), ("value", "1")] []
def bodyElem : Elem := .mk "add" [("name", "inner"), ("type", "float"), ("nodedef", "ND_add_float")] [bodyInput, bodyLiteral]
def outElem : Elem := .mk "output" [("name", "out"), ("type", "float"), ("nodename", "inner")] []
def graph : Elem := .mk "nodegraph" [("name", "NG_m"), ("nodedef", "ND_multiply_float")] [bodyElem, outElem]
def root : Elem := .mk "materialx" [] [graph]
def duplicateRoot : Elem := .mk "materialx" [] [graph, graph]
def unresolvedNode : Elem := .mk "unknown" [("name", "missing"), ("type", "float")] []
def badGraph : Elem := .mk "nodegraph" [("name", "NG_m"), ("nodedef", "ND_multiply_float")] [unresolvedNode, outElem]
def badRoot : Elem := .mk "materialx" [] [badGraph]
def targetGraph : Elem := .mk "nodegraph" [("name", "NG_target"), ("nodedef", "ND_multiply_float"), ("target", "genglsl")] [bodyElem, outElem]

theorem documentFlattenAccepts :
    (tryFlattenDirectImplementation mixedLib root goodIface mixedGraph "m" outputs declarations).isSome = true := by decide +kernel

theorem rejectsAmbiguousAndMissing :
    (tryFlattenDirectImplementation mixedLib duplicateRoot goodIface mixedGraph "m" outputs declarations).isNone = true ∧
    (tryFlattenDirectImplementation mixedLib (.mk "materialx" [] [targetGraph]) goodIface mixedGraph "m" outputs declarations).isNone = true ∧
    (tryFlattenDirectImplementation mixedLib badRoot goodIface mixedGraph "m" outputs declarations).isNone = true := by decide +kernel

theorem rejectsUnsupportedOutput :
    (graphOutputOfElem (.mk "output" [("name", "out"), ("nodegraph", "other")] [])).isNone = true := by decide +kernel

end GraphImplementationTest
