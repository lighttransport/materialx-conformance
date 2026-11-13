import MtlxSpec.GraphFresh
import Test.GraphAcyclic
open MtlxSpec GraphFloatBinaryTest GraphTypeCheckTest GraphRankCheckTest GraphRankCompleteTest GraphAcyclicTest
namespace GraphFreshTest

/-- The constructed prefix is longer than even the caller's longest name. -/
theorem callerNamesStayDistinct : flattenFreshName reverseChain "ca" ≠ "ca" := by decide +kernel

theorem copiedNameCannotBeSentinel : flattenFreshName reverseChain "" ≠ flattenMissingName reverseChain :=
  flattenFreshName_ne_missing reverseChain ""

/-- A concrete acyclic graph gets a verified call step without supplied rank,
renaming injectivity, namespace freshness, or sentinel freshness premises. -/
theorem chainFlattenStep (sem : Sem Val)
    (hsem : ∀ n out, GraphDemand reverseChain chainD.name n out → ∀ nd,
      findNode reverseChain n = some nd → ∀ fuel args,
      evalGraphInputs (graphCallSemWithInputs sem chainD.op [] noIface [] [])
        reverseChain noIface fuel nd.ins = some args → ∃ v,
        (graphCallSemWithInputs sem chainD.op [] noIface [] []) nd.op args out = some v) :
    VerifiedPortFlattenStep noIface
      ⟨graphCallSemWithInputs sem chainD.op [] noIface [] [], reverseChain, []⟩
      ⟨graphCallSemWithInputs sem chainD.op [] noIface [] [],
        flattenCallPorts chainD.name (flattenFreshName reverseChain) [] chainD.ins []
          (flattenMissingName reverseChain) reverseChain [], []⟩ := by
  apply VerifiedPortFlattenStep.retainSameOp_acyclic_fresh noIface sem chainD.op
    reverseChain chainD [] [] [] [] (by decide +kernel) rfl
  · intro n nd hf
    simp [findNode] at hf
  · exact chainUnambiguous
  · exact chainBoundAndAcyclic.1
  · exact chainBoundAndAcyclic.2
  · exact hsem
  · intro outputName output hf
    simp [findGraphOutput] at hf

end GraphFreshTest
