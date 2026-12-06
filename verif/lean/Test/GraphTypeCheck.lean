import MtlxSpec.GraphTypeCheck
import Test.GraphFloatBinary
open MtlxSpec
open GraphFloatBinaryTest

namespace GraphTypeCheckTest

def noIface : Str → Option Val := fun _ => none

theorem mixedGraphAccepted :
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) mixedGraph noIface = true := by decide +kernel

theorem mixedGraphTyped : GraphInputsTyped (resolvedGraphSignatures mixedLib) mixedGraph noIface :=
  checkGraphInputTypes_sound (resolvedGraphSignatures mixedLib) mixedGraph noIface mixedGraphAccepted

/-- For the real constructed mixed graph, type checking and typing agree. -/
theorem mixedCheckerComplete :
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) mixedGraph noIface = true ↔
      GraphInputsTyped (resolvedGraphSignatures mixedLib) mixedGraph noIface := by
  apply checkGraphInputTypes_iff_typed
  · apply uniqueNodeDefinitions_of_nodup_names
    rw [mixedGraphShape]
    decide +kernel
  · intro nd hnd
    rw [mixedGraphShape] at hnd
    simp at hnd
    rcases hnd with rfl | rfl <;> decide +kernel

/-- Input success follows from the executable checker, operation contracts,
and ranking, without separately postulating demanded output declarations. -/
theorem mixedInputsSucceedFromChecker : ∃ args, ∃ fuel,
    evalGraphInputs (stdSem mixedLib) mixedGraph noIface fuel multiplyBuilt.ins = some args := by
  exact floatBinaryGraph_inputs_total_of_checked mixedLib mixedGraph noIface multiplyBuilt mixedRank
    mixedGraphAccepted mixedLibrary mixedGraphInputs mixedRootFound mixedRanked

/-- The checker and proven subset contracts also imply a typed root result. -/
theorem mixedOutputTotal : ∃ value, ∃ fuel,
    evalNode (stdSem mixedLib) mixedGraph noIface fuel multiplyBuilt.name "out" = some value ∧
      value.hasType .float = true := by
  apply floatBinaryGraph_node_total_of_checked mixedLib mixedGraph noIface multiplyBuilt mixedRank "out" .float
    mixedGraphAccepted mixedLibrary mixedGraphInputs mixedRootFound mixedRanked
  decide +kernel

def badLiteral : GNode Val := ⟨"bad", "ND_add_float", [("in1", .val (.bool true))]⟩
def dangling : GNode Val := ⟨"bad", "ND_add_float", [("in1", .node "missing" "out")]⟩
def badPort : GNode Val := ⟨"bad", "ND_multiply_float", [("in1", .node "n" "missing")]⟩
def unknownInput : GNode Val := ⟨"bad", "ND_add_float", [("unknown", .val (.num 0))]⟩
def interfaceNode : GNode Val := ⟨"bad", "ND_add_float", [("in1", .iface "i")]⟩
def goodIface : Str → Option Val := fun key => if key == "i".toList then some (.num 4) else none
def wrongIface : Str → Option Val := fun key => if key == "i".toList then some (.bool true) else none

theorem checkerRejectsBadSources :
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) [badLiteral] noIface = false ∧
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) [dangling] noIface = false ∧
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) [GraphResolvedTypingTest.built, badPort] noIface = false ∧
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) [unknownInput] noIface = false ∧
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) [interfaceNode] noIface = false ∧
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) [interfaceNode] wrongIface = false ∧
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) [interfaceNode] goodIface = true := by
  decide +kernel

/-- A shadowed duplicate binding is checked even though evaluator lookup would
use the earlier binding. -/
def duplicateBinding : GNode Val := ⟨"dup", "ND_add_float",
  [("in1", .val (.num 1)), ("in1", .val (.bool true))]⟩
theorem shadowedDuplicateRejected :
    checkGraphInputTypes (resolvedGraphSignatures mixedLib) [duplicateBinding] noIface = false := by decide +kernel

/-- The evaluator-facing first-match predicate ignores that shadowed second
binding; the stronger checker intentionally rejects it. -/
theorem shadowedDuplicateFirstMatchTyped :
    GraphInputsTyped (resolvedGraphSignatures mixedLib) [duplicateBinding] noIface := by
  intro name nd hf key src hlookup
  have hm := (findNode_some hf).1
  simp at hm
  subst nd
  simp only [duplicateBinding, List.lookup] at hlookup
  split at hlookup
  · rename_i heq
    cases hlookup
    have hk : key = "in1".toList := by simpa using heq
    subst key
    exact ⟨.float, by decide +kernel, rfl⟩
  · rename_i hne
    split at hlookup
    · rename_i heq
      have h1 : key ≠ "in1".toList := by simpa using hne
      have h2 : key = "in1".toList := by simpa using heq
      exact False.elim (h1 h2)
    · simp at hlookup

end GraphTypeCheckTest
