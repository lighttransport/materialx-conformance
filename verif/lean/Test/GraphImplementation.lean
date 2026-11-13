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

def channelInput : Elem := .mk "input" [("name", "in1"), ("type", "float"),
  ("interfacename", "in1"), ("channels", "r")] []
def graphInput : Elem := .mk "input" [("name", "in1"), ("type", "float"),
  ("nodegraph", "other")] []
def unknownInput : Elem := .mk "input" [("name", "unknown"), ("type", "float"), ("value", "1")] []
def conflictInput : Elem := .mk "input" [("name", "in1"), ("type", "float"),
  ("interfacename", "in1"), ("value", "1")] []
def mkBody (inputs : List Elem) : Elem := .mk "add"
  [("name", "inner"), ("type", "float"), ("nodedef", "ND_add_float")] inputs

theorem rejectsInputsBuilderWouldIgnore :
    directNodeSupported mixedLib root graph (mkBody [channelInput]) = false ∧
    directNodeSupported mixedLib root graph (mkBody [graphInput]) = false ∧
    directNodeSupported mixedLib root graph (mkBody [unknownInput]) = false ∧
    directNodeSupported mixedLib root graph (mkBody [bodyInput, bodyInput]) = false ∧
    directNodeSupported mixedLib root graph (mkBody [conflictInput]) = false := by decide +kernel

def badChannelGraph : Elem := .mk "nodegraph" [("name", "NG_m"), ("nodedef", "ND_multiply_float")]
  [mkBody [channelInput, bodyLiteral], outElem]
def badChannelRoot : Elem := .mk "materialx" [] [badChannelGraph]

theorem directFlattenRejectsChannelInput :
    (tryFlattenDirectImplementation mixedLib badChannelRoot goodIface mixedGraph "m" outputs declarations).isNone = true := by
  decide +kernel

theorem rejectsOutputChannels :
    (graphOutputOfElem (.mk "output" [("name", "out"), ("nodename", "inner"), ("channels", "r")] [])).isNone = true := by
  decide +kernel

def wrongAnnotatedInput : Elem := .mk "input" [("name", "in1"), ("type", "boolean"), ("value", "1")] []
def wrongAnnotatedNode : Elem := .mk "add" [("name", "inner"), ("type", "boolean"), ("nodedef", "ND_add_float")] [bodyInput, bodyLiteral]
def wrongCategoryNode : Elem := .mk "subtract" [("name", "inner"), ("type", "float"), ("nodedef", "ND_add_float")] [bodyInput, bodyLiteral]
def wrongAnnotatedOutput : Elem := .mk "output" [("name", "out"), ("type", "boolean"), ("nodename", "inner")] []

theorem rejectsIncorrectAuthoredTypes :
    directNodeSupported mixedLib root graph (mkBody [wrongAnnotatedInput, bodyLiteral]) = false ∧
    directNodeSupported mixedLib root graph wrongAnnotatedNode = false := by decide +kernel

def wrongOutputGraph : Elem := .mk "nodegraph" [("name", "NG_m"), ("nodedef", "ND_multiply_float")] [bodyElem, wrongAnnotatedOutput]
def wrongOutputRoot : Elem := .mk "materialx" [] [wrongOutputGraph]

theorem rejectsIncorrectOutputAnnotation :
    (tryFlattenDirectImplementation mixedLib wrongOutputRoot goodIface mixedGraph "m" outputs declarations).isNone = true := by decide +kernel

def duplicateOutputGraph : Elem := .mk "nodegraph" [("name", "NG_m"), ("nodedef", "ND_multiply_float")] [bodyElem, outElem, outElem]
def duplicateOutputRoot : Elem := .mk "materialx" [] [duplicateOutputGraph]

theorem rejectsDuplicateOutput :
    (tryFlattenDirectImplementation mixedLib duplicateOutputRoot goodIface mixedGraph "m" outputs declarations).isNone = true := by decide +kernel

/-- Explicit nodedef selection retains the model's reference-style dispatch. -/
theorem explicitNodedefCategoryUnchanged :
    directNodeSupported mixedLib root graph wrongCategoryNode = true := by decide +kernel

end GraphImplementationTest
