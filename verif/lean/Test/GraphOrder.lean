import MtlxSpec.GraphOrder
open MtlxSpec

namespace GraphOrderTest

def leaf : GNode Nat := ⟨"leaf".toList, "sum".toList, [("x".toList, .val 1)]⟩
def sink : GNode Nat := ⟨"sink".toList, "sum".toList,
  [("a".toList, .node leaf.name "out".toList), ("b".toList, .val 2)]⟩
def graph : List (GNode Nat) := [leaf, sink]
def reversed : List (GNode Nat) := [sink, leaf]
def iface : Str → Option Nat := fun _ => none
def sem : Sem Nat := fun _ args _ => some ((args.map (·.2)).foldl (· + ·) 0)
def rank (n : Str) := if n == sink.name then 1 else 0
def outputs : List (GOutput Nat) := [⟨"result".toList, .node sink.name "out".toList⟩]

theorem permuted : graph.Perm reversed := by
  exact List.Perm.swap sink leaf []

theorem unique : UniqueNodeDefinitions graph := by
  apply uniqueNodeDefinitions_of_nodup_names
  decide

theorem ranked : WellRanked graph iface rank := by
  intro nd hnd p hp
  simp [graph] at hnd
  rcases hnd with rfl | rfl <;> simp [leaf,sink] at hp
  all_goals
    rcases hp with rfl | rfl <;> simp [findNode, graph, leaf, sink, rank]

theorem rankedReversed : WellRanked reversed iface rank :=
  WellRanked.perm_of_unique graph reversed iface rank permuted unique ranked

theorem sourceValue : evalNode sem graph iface 2 sink.name "out".toList = some 3 := by decide

theorem reverseValue : evalNode sem reversed iface 2 sink.name "out".toList = some 3 := by
  rw [← evalNode_perm_of_unique sem graph reversed iface permuted unique 2 sink.name "out".toList]
  exact sourceValue

theorem bothTotal : ∃ value,
    evalNode sem graph iface (rank sink.name + 1) sink.name "out".toList = some value ∧
    evalNode sem reversed iface (rank sink.name + 1) sink.name "out".toList = some value := by
  exact evalNode_perm_total sem graph reversed iface rank permuted unique ranked
    (by intro op args out; exact ⟨_, rfl⟩) sink.name "out".toList sink
    (by simp [findNode, graph, leaf, sink])

theorem outputPreserved (value : Nat) :
    DenotesGraphOutput sem graph iface outputs "result".toList value ↔
      DenotesGraphOutput sem reversed iface outputs "result".toList value :=
  DenotesGraphOutput_perm_of_unique sem graph reversed iface outputs permuted unique "result".toList value

/-- Name shadowing makes a permutation observably change first-match lookup. -/
def duplicate : GNode Nat := ⟨"leaf".toList, "sum".toList, [("x".toList, .val 9)]⟩
theorem duplicateNamesCanChangeValue :
    evalNode sem [leaf, duplicate] iface 1 leaf.name "out".toList = some 1 ∧
    evalNode sem [duplicate, leaf] iface 1 leaf.name "out".toList = some 9 := by decide

end GraphOrderTest
