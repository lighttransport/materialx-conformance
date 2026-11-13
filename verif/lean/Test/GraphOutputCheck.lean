import MtlxSpec.GraphOutputCheck
import Test.GraphRankCheck
open MtlxSpec
open GraphFloatBinaryTest
open GraphTypeCheckTest
open GraphRankCheckTest

namespace GraphOutputCheckTest

def nodeOut : GOutput Val := ⟨"result", .node "m" "out"⟩
def literalOut : GOutput Val := ⟨"constant", .val (.num 7)⟩
def interfaceOut : GOutput Val := ⟨"interface", .iface "i"⟩
def outputs : List (GOutput Val) := [nodeOut, literalOut, interfaceOut]
def declarations : List (Str × Ty) := [("result", .float), ("constant", .float), ("interface", .float)]

theorem outputsAccepted :
    checkGraphOutputTypes (resolvedGraphSignatures mixedLib) mixedGraph goodIface declarations outputs = true := by decide +kernel

def resolvedOutput : GOutput Val := ⟨"out", .node "m" "out"⟩

theorem inheritedOutputDeclaration :
    (nodeDefOutputDeclarations GraphResolvedTypingTest.inheritedLib GraphResolvedTypingTest.derived).lookup ("out" : Str) = some .float := by
  decide +kernel

theorem resolvedOutputAccepted :
    checkGraphOutputTypes (resolvedGraphSignatures mixedLib) mixedGraph goodIface
      (nodeDefOutputDeclarations mixedLib multiplyFloat) [resolvedOutput] = true := by
  decide +kernel

theorem outputsCovered : checkGraphOutputCoverage declarations outputs = true := by decide +kernel

theorem coverageRejectsMissing :
    checkGraphOutputCoverage declarations [] = false ∧
    checkGraphOutputCoverage declarations [nodeOut, literalOut] = false := by decide +kernel

theorem resolvedCoverage :
    checkGraphOutputCoverage (nodeDefOutputDeclarations mixedLib multiplyFloat) [resolvedOutput] = true := by
  decide +kernel

theorem inputsAccepted :
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) mixedGraph goodIface = true := by decide +kernel

theorem rankDiscovered : (discoverGraphRanking mixedGraph goodIface).isSome = true := by decide +kernel

theorem nodeOutputTotal : ∃ value, DenotesGraphOutput (stdSem mixedLib) mixedGraph goodIface outputs "result" value ∧
    value.hasType .float = true := by
  apply floatBinaryGraph_output_total_of_checks mixedLib mixedGraph goodIface declarations outputs
    "result" nodeOut .float inputsAccepted outputsAccepted rankDiscovered mixedLibrary mixedGraphInputs
  · simp [findGraphOutput, outputs, nodeOut]
  · rfl

theorem resolvedOutputUnique : ∃! value,
    DenotesGraphOutput (stdSem mixedLib) mixedGraph goodIface [resolvedOutput] "out" value ∧
      value.hasType .float = true := by
  apply floatBinaryGraph_output_existsUnique_of_checks mixedLib mixedGraph goodIface
    (nodeDefOutputDeclarations mixedLib multiplyFloat) [resolvedOutput] "out" resolvedOutput .float
    inputsAccepted resolvedOutputAccepted rankDiscovered mixedLibrary mixedGraphInputs
  · simp [findGraphOutput, resolvedOutput]
  · decide +kernel

/-- Any looked-up declaration has a unique typed value without supplying a
separate graph-output lookup proof. -/
theorem everyDeclaredOutputUnique (name : Str) (ty : Ty)
    (hdecl : declarations.lookup name = some ty) :
    ∃! value, DenotesGraphOutput (stdSem mixedLib) mixedGraph goodIface outputs name value ∧
      value.hasType ty = true := by
  exact floatBinaryGraph_declared_output_existsUnique_of_checks mixedLib mixedGraph goodIface
    declarations outputs inputsAccepted outputsAccepted outputsCovered rankDiscovered
    mixedLibrary mixedGraphInputs name ty hdecl

theorem resolvedDeclarationUnique (name : Str) (ty : Ty)
    (hdecl : (nodeDefOutputDeclarations mixedLib multiplyFloat).lookup name = some ty) :
    ∃! value, DenotesGraphOutput (stdSem mixedLib) mixedGraph goodIface [resolvedOutput] name value ∧
      value.hasType ty = true := by
  exact floatBinaryGraph_declared_output_existsUnique_of_checks mixedLib mixedGraph goodIface
    (nodeDefOutputDeclarations mixedLib multiplyFloat) [resolvedOutput] inputsAccepted
    resolvedOutputAccepted resolvedCoverage rankDiscovered mixedLibrary mixedGraphInputs name ty hdecl

def reverseMixedGraph : List (GNode Val) := [multiplyBuilt, GraphResolvedTypingTest.built]

theorem mixedGraphPermuted : mixedGraph.Perm reverseMixedGraph := by
  rw [mixedGraphShape]
  exact List.Perm.swap _ _ []

theorem mixedGraphUnique : UniqueNodeDefinitions mixedGraph := by
  apply uniqueNodeDefinitions_of_nodup_names
  rw [mixedGraphShape]
  decide +kernel

theorem allDeclaredOutputsOrderIndependent (name : Str) (ty : Ty)
    (hdecl : declarations.lookup name = some ty) :
    ∃! value, DenotesGraphOutput (stdSem mixedLib) mixedGraph goodIface outputs name value ∧
      DenotesGraphOutput (stdSem mixedLib) reverseMixedGraph goodIface outputs name value ∧
      value.hasType ty = true := by
  exact floatBinaryGraph_declared_output_perm_existsUnique mixedLib mixedGraph reverseMixedGraph
    goodIface declarations outputs mixedGraphPermuted mixedGraphUnique inputsAccepted outputsAccepted
    outputsCovered rankDiscovered mixedLibrary mixedGraphInputs name ty hdecl

theorem reversedOutputSix :
    DenotesGraphOutput (stdSem mixedLib) reverseMixedGraph goodIface outputs "result" (.num 6) := by
  exact (DenotesGraphOutput_perm_of_unique (stdSem mixedLib) mixedGraph reverseMixedGraph
    goodIface outputs mixedGraphPermuted mixedGraphUnique "result" (.num 6)).mp ⟨2, by decide +kernel⟩

theorem literalOutputTotal : ∃ value, DenotesGraphOutput (stdSem mixedLib) mixedGraph goodIface outputs "constant" value ∧
    value.hasType .float = true := by
  apply floatBinaryGraph_output_total_of_checks mixedLib mixedGraph goodIface declarations outputs
    "constant" literalOut .float inputsAccepted outputsAccepted rankDiscovered mixedLibrary mixedGraphInputs
  · simp [findGraphOutput, outputs, nodeOut, literalOut]
  · rfl

theorem interfaceOutputTotal : ∃ value, DenotesGraphOutput (stdSem mixedLib) mixedGraph goodIface outputs "interface" value ∧
    value.hasType .float = true := by
  apply floatBinaryGraph_output_total_of_checks mixedLib mixedGraph goodIface declarations outputs
    "interface" interfaceOut .float inputsAccepted outputsAccepted rankDiscovered mixedLibrary mixedGraphInputs
  · simp [findGraphOutput, outputs, nodeOut, literalOut, interfaceOut]
  · rfl

theorem nodeOutputUnique : ∃! value,
    DenotesGraphOutput (stdSem mixedLib) mixedGraph goodIface outputs "result" value ∧
      value.hasType .float = true := by
  apply floatBinaryGraph_output_existsUnique_of_checks mixedLib mixedGraph goodIface declarations outputs
    "result" nodeOut .float inputsAccepted outputsAccepted rankDiscovered mixedLibrary mixedGraphInputs
  · simp [findGraphOutput, outputs, nodeOut]
  · rfl

theorem checkedNodeOutputDeclared : ∃ nd, findNode mixedGraph "m" = some nd := by
  apply checkGraphOutputTypes_node_declared (resolvedGraphSignatures mixedLib) mixedGraph goodIface
    declarations outputs outputsAccepted "result" nodeOut
  · simp [findGraphOutput, outputs, nodeOut]
  · rfl

/-- The concrete result remains the one expected from the mixed graph. -/
theorem nodeOutputSix : DenotesGraphOutput (stdSem mixedLib) mixedGraph goodIface outputs "result" (.num 6) := by
  exact ⟨2, by decide +kernel⟩

def badLiteral : GOutput Val := ⟨"result", .val (.bool true)⟩
def badNode : GOutput Val := ⟨"result", .node "missing" "out"⟩
def badPort : GOutput Val := ⟨"result", .node "m" "missing"⟩
def badIface : GOutput Val := ⟨"result", .iface "missing"⟩
def missingDecl : GOutput Val := ⟨"missing", .val (.num 0)⟩

theorem checkerRejectsInvalidOutputs :
    checkGraphOutputTypes (resolvedGraphSignatures mixedLib) mixedGraph goodIface declarations [badLiteral] = false ∧
    checkGraphOutputTypes (resolvedGraphSignatures mixedLib) mixedGraph goodIface declarations [badNode] = false ∧
    checkGraphOutputTypes (resolvedGraphSignatures mixedLib) mixedGraph goodIface declarations [badPort] = false ∧
    checkGraphOutputTypes (resolvedGraphSignatures mixedLib) mixedGraph goodIface declarations [badIface] = false ∧
    checkGraphOutputTypes (resolvedGraphSignatures mixedLib) mixedGraph goodIface declarations [missingDecl] = false := by
  decide +kernel

/-- The all-stored-outputs checker rejects an invalid shadowed duplicate. -/
theorem shadowedDuplicateRejected :
    checkGraphOutputTypes (resolvedGraphSignatures mixedLib) mixedGraph goodIface declarations [nodeOut, badLiteral] = false := by
  decide +kernel

end GraphOutputCheckTest
