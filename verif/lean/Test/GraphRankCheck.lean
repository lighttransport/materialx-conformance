import MtlxSpec.GraphRankCheck
import Test.GraphTypeCheck
open MtlxSpec
open GraphFloatBinaryTest
open GraphTypeCheckTest

namespace GraphRankCheckTest

theorem mixedGivenRankAccepted : checkGraphRanking mixedGraph noIface mixedRank = true := by decide +kernel

theorem mixedRankingSound : WellRanked mixedGraph noIface mixedRank :=
  (checkGraphRanking_iff mixedGraph noIface mixedRank).mp mixedGivenRankAccepted

def mixedCandidate (name : Str) : Nat :=
  ((graphRankPasses mixedGraph (mixedGraph.length + 1)).lookup name).getD 0

theorem mixedCandidateAccepted : checkGraphRanking mixedGraph noIface mixedCandidate = true := by decide +kernel

theorem mixedDiscovered : discoverGraphRanking mixedGraph noIface = some mixedCandidate := by
  unfold discoverGraphRanking
  change (if checkGraphRanking mixedGraph noIface mixedCandidate then some mixedCandidate else none) = some mixedCandidate
  rw [mixedCandidateAccepted]
  rfl

theorem mixedDiscoveredSound : WellRanked mixedGraph noIface mixedCandidate :=
  discoverGraphRanking_sound mixedGraph noIface mixedCandidate mixedDiscovered

theorem mixedRootTotalWithDiscoveredRank : ∃ value, ∃ fuel,
    evalNode (stdSem mixedLib) mixedGraph noIface fuel multiplyBuilt.name "out" = some value ∧
      value.hasType .float = true := by
  apply floatBinaryGraph_node_total_of_discovered_rank mixedLib mixedGraph noIface multiplyBuilt mixedCandidate
    "out" .float mixedGraphAccepted mixedDiscovered mixedLibrary mixedGraphInputs mixedRootFound
  decide +kernel

/-- No rank witness is required when the executable discovery reports success. -/
theorem mixedRootTotalFromDiscovery : ∃ value, ∃ fuel,
    evalNode (stdSem mixedLib) mixedGraph noIface fuel multiplyBuilt.name "out" = some value ∧
      value.hasType .float = true := by
  exact floatBinaryGraph_node_total_of_discovery_success mixedLib mixedGraph noIface multiplyBuilt
    "out" .float mixedGraphAccepted (by rw [mixedDiscovered]; rfl)
    mixedLibrary mixedGraphInputs mixedRootFound (by decide +kernel)

def flatRank : Str → Nat := fun _ => 0
def cyclicA : GNode Val := ⟨"a", "ND_add_float", [("in1", .node "b" "out")]⟩
def cyclicB : GNode Val := ⟨"b", "ND_add_float", [("in1", .node "a" "out")]⟩
def cycle : List (GNode Val) := [cyclicA, cyclicB]

theorem invalidRankRejected : checkGraphRanking mixedGraph noIface flatRank = false := by decide +kernel

theorem cyclicRankRejected : checkGraphRanking cycle noIface flatRank = false := by decide +kernel

theorem discoveryRejectsCycle : (discoverGraphRanking cycle noIface).isNone = true := by decide +kernel

theorem discoveryRejectsMissingNode : (discoverGraphRanking [dangling] noIface).isNone = true := by decide +kernel

theorem discoveryRejectsUnboundInterface : (discoverGraphRanking [interfaceNode] noIface).isNone = true := by decide +kernel

theorem discoveryAcceptsBoundInterface : (discoverGraphRanking [interfaceNode] goodIface).isSome = true := by decide +kernel

/-- Multiple passes discover ranks for a dependency chain even when node
declarations are stored in reverse dependency order. -/
def chainA : GNode Val := ⟨"ca", "ND_add_float", [("in1", .val (.num 1))]⟩
def chainB : GNode Val := ⟨"cb", "ND_add_float", [("in1", .node "ca" "out")]⟩
def chainC : GNode Val := ⟨"cc", "ND_add_float", [("in1", .node "cb" "out")]⟩
def chainD : GNode Val := ⟨"cd", "ND_add_float", [("in1", .node "cc" "out")]⟩
def reverseChain : List (GNode Val) := [chainD, chainC, chainB, chainA]
theorem discoveryAcceptsReverseChain : (discoverGraphRanking reverseChain noIface).isSome = true := by decide +kernel

/-- The discovered list is actually reordered into dependency-first order. -/
theorem discoveredChainOrder :
    discoverGraphOrder reverseChain noIface = some [chainA, chainB, chainC, chainD] := by
  have ranks : graphRankPasses reverseChain (reverseChain.length + 1) =
      ([("cd", 3), ("cc", 2), ("cb", 1), ("ca", 0)] : List (Str × Nat)) := by decide +kernel
  have accepted : checkGraphRanking reverseChain noIface
      (fun name => ([("cd", 3), ("cc", 2), ("cb", 1), ("ca", 0)] : List (Str × Nat)).lookup name |>.getD 0) = true := by
    decide +kernel
  unfold discoverGraphOrder discoverGraphRanking
  rw [ranks]
  dsimp only
  rw [accepted]
  simp [orderGraphByRank, reverseChain, chainA, chainB, chainC, chainD, List.mergeSort, List.lookup]

theorem chainOrderSound :
    [chainA, chainB, chainC, chainD].Perm reverseChain ∧
      [chainA, chainB, chainC, chainD].Pairwise
        (fun a b => ¬ GraphUpstream reverseChain a.name b.name) :=
  discoverGraphOrder_sound reverseChain noIface _ discoveredChainOrder

theorem chainStoredEdgesOrdered :
    [chainA, chainB, chainC, chainD].Pairwise
      (fun a b => ∀ p ∈ a.ins, ∀ port, p.2 ≠ .node b.name port) :=
  discoverGraphOrder_stored_edges reverseChain noIface _ discoveredChainOrder

theorem cyclicOrderRejected : (discoverGraphOrder cycle noIface).isNone = true := by decide +kernel

theorem missingOrderRejected : (discoverGraphOrder [dangling] noIface).isNone = true := by decide +kernel

def selfCycle : GNode Val := ⟨"self", "ND_add_float", [("in1", .node "self" "out")]⟩
theorem discoveryRejectsSelfCycle : (discoverGraphRanking [selfCycle] noIface).isNone = true := by decide +kernel

/-- An accepted rank rules out all dependency paths returning to the same node. -/
theorem mixedNoCycles (name : Str) : ¬ GraphUpstream mixedGraph name name :=
  discoverGraphRanking_no_cycle mixedGraph noIface mixedCandidate mixedDiscovered name

end GraphRankCheckTest
