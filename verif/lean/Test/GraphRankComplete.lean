import MtlxSpec.GraphRankComplete
import Test.GraphRankCheck

open MtlxSpec GraphFloatBinaryTest GraphTypeCheckTest GraphRankCheckTest

namespace GraphRankCompleteTest

/-- Sparse labels exceed the number of declarations and still establish discovery. -/
def sparseRank (name : Str) : Nat :=
  if name = "cd" then 4000 else if name = "cc" then 3000
  else if name = "cb" then 2000 else 1000

theorem sparseRankValid : WellRanked reverseChain noIface sparseRank := by
  apply (checkGraphRanking_iff reverseChain noIface sparseRank).mp
  decide +kernel

theorem chainUnambiguous : UniqueNodeDefinitions reverseChain := by
  apply uniqueNodeDefinitions_of_nodup_names
  decide +kernel

theorem sparseRankDiscovers : (discoverGraphRanking reverseChain noIface).isSome = true :=
  discoverGraphRanking_complete_unique reverseChain noIface sparseRank sparseRankValid chainUnambiguous

/-- A shadowed declaration can have an edge that the relaxation never sees. -/
def firstA : GNode Val := ⟨"a", "id", []⟩
def shadowA : GNode Val := ⟨"a", "id", [("in", .node "b" "out")]⟩
def nodeB : GNode Val := ⟨"b", "id", []⟩
def shadowed : List (GNode Val) := [firstA, shadowA, nodeB]
def shadowRank (name : Str) : Nat := if name = "a" then 1 else 0

theorem shadowRankValid : WellRanked shadowed noIface shadowRank := by
  apply (checkGraphRanking_iff shadowed noIface shadowRank).mp
  decide +kernel

theorem shadowDiscoveryFails : (discoverGraphRanking shadowed noIface).isNone = true := by
  decide +kernel

end GraphRankCompleteTest
