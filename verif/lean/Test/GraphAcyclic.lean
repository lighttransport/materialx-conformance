import MtlxSpec.GraphAcyclic
import Test.GraphRankComplete

open MtlxSpec GraphFloatBinaryTest GraphTypeCheckTest GraphRankCheckTest GraphRankCompleteTest

namespace GraphAcyclicTest

/-- The check supplies independent evidence of bound sources and no cycle. -/
theorem chainBoundAndAcyclic :
    GraphSourcesBound reverseChain noIface ∧ ∀ name, ¬ GraphUpstream reverseChain name name :=
  (discoverGraphRanking_iff_acyclic reverseChain noIface chainUnambiguous).mp
    discoveryAcceptsReverseChain

/-- The constructed rank validates the graph, and the order can be found. -/
theorem chainConstructedRank : WellRanked reverseChain noIface (upstreamRank reverseChain) :=
  upstreamRank_wellRanked reverseChain noIface chainUnambiguous
    chainBoundAndAcyclic.1 chainBoundAndAcyclic.2

theorem chainOrderExists : (discoverGraphOrder reverseChain noIface).isSome = true :=
  discoverGraphOrder_complete_acyclic reverseChain noIface chainUnambiguous
    chainBoundAndAcyclic.1 chainBoundAndAcyclic.2

theorem cycleUnambiguous : UniqueNodeDefinitions cycle := by
  apply uniqueNodeDefinitions_of_nodup_names
  decide +kernel

theorem cycleCannotBeBothBoundAndAcyclic :
    ¬ (GraphSourcesBound cycle noIface ∧ ∀ name, ¬ GraphUpstream cycle name name) := by
  intro h
  have hs := (discoverGraphRanking_iff_acyclic cycle noIface cycleUnambiguous).mpr h
  have hn := discoveryRejectsCycle
  cases hd : discoverGraphRanking cycle noIface <;> simp_all

end GraphAcyclicTest
