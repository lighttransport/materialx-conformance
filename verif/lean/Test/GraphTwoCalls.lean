import MtlxSpec.GraphSequence
open MtlxSpec
namespace TwoCalls

def a : GNode Nat := ⟨"a".toList, "call_a".toList, []⟩
def b : GNode Nat := ⟨"b".toList, "call_b".toList,
  [("in".toList, .node a.name "out".toList)]⟩
def bA : GNode Nat := ⟨"b".toList, "call_b".toList, [("in".toList, .val 3)]⟩
def sink : GNode Nat := ⟨"sink".toList, "sum".toList,
  [("x".toList, .node a.name "out".toList), ("y".toList, .node b.name "out".toList)]⟩
def graph : List (GNode Nat) := [a,b,sink]
def iface : Str → Option Nat := fun _ => none
def sem : Sem Nat := fun op args _ =>
  if op == "sum".toList then some ((args.map (·.2)).foldl (·+·) 0) else none
def outA : List (GOutput Nat) := [⟨"out".toList, .val 3⟩]
def outB : List (GOutput Nat) := [⟨"out".toList, .iface "body_in".toList⟩]
def mapB : List (Str × Str) := [("body_in".toList, "in".toList)]
def graphOut : List (GOutput Nat) := [⟨"result".toList, .node sink.name "out".toList⟩]
def nsA (n : Str) := "namespace_a_".toList ++ n
def nsB (n : Str) := "namespace_b_".toList ++ n
def absent : Str := "missing".toList
noncomputable def semB : Sem Nat := graphCallSemWithInputs sem b.op [] iface mapB outB
noncomputable def semAB : Sem Nat := graphCallSemWithInputs semB a.op [] iface [] outA
def graphA := flattenCallPorts a.name nsA [] a.ins outA absent graph []
def routeA := graphCallOutputRoute outA nsA (graphCallSourceMap [] a.ins) absent
def outputsA := rewriteCallPortOutputs a.name routeA graphOut
def graphAB := flattenCallPorts bA.name nsB mapB bA.ins outB absent graphA []
def routeB := graphCallOutputRoute outB nsB (graphCallSourceMap mapB bA.ins) absent
def outputsAB := rewriteCallPortOutputs b.name routeB outputsA

def sinkA : GNode Nat := ⟨"sink".toList, "sum".toList,
  [("x".toList, .val 3), ("y".toList, .node b.name "out".toList)]⟩
def sinkAB : GNode Nat := ⟨"sink".toList, "sum".toList,
  [("x".toList, .val 3), ("y".toList, .val 3)]⟩

theorem graphA_shape : graphA = [bA,sinkA] := by rfl
theorem graphAB_shape : graphAB = [sinkAB] := by rfl
theorem outputsA_shape : outputsA = graphOut := by rfl
theorem outputsAB_shape : outputsAB = graphOut := by rfl

def rank (n : Str) := if n == "sink".toList then 2 else if n == "b".toList then 1 else 0

theorem graphRanked : WellRanked graph iface rank := by
  intro nd hnd p hp
  simp [graph] at hnd
  rcases hnd with rfl | rfl | rfl <;> simp [a,b,sink] at hp
  all_goals
    rcases hp with rfl | rfl <;> simp [findNode, graph, a, b, sink, rank]

theorem graphARanked : WellRanked graphA iface rank := by
  rw [graphA_shape]
  intro nd hnd p hp
  simp at hnd
  rcases hnd with rfl | rfl
  · simp [bA] at hp
    subst p
    trivial
  · simp [sinkA] at hp
    rcases hp with rfl | rfl <;> simp [findNode, bA, b, sinkA, rank]


theorem findA : findNode graph a.name = some a := by simp [findNode, graph, a, b, sink]
theorem findB : findNode graphA bA.name = some bA := by
  rw [graphA_shape]
  simp [findNode, bA]

theorem aNoDemand (n out : Str) : ¬ GraphDemand graph a.name n out := by
  intro h
  induction h with
  | direct hf hp _ =>
    rw [findA] at hf
    cases hf
    simp [a] at hp
  | step _ _ _ _ ih => exact ih

theorem bNoDemand (n out : Str) : ¬ GraphDemand graphA bA.name n out := by
  intro h
  induction h with
  | direct hf hp hsrc =>
    rw [findB] at hf
    cases hf
    simp [bA] at hp
    subst_vars
    cases hsrc
  | step _ _ _ _ ih => exact ih

theorem aNoncall : ∀ n nd, n ≠ a.name → findNode graph n = some nd → nd.op ≠ a.op := by
  intro n nd hn hf
  have hm := (findNode_some hf).1
  have name := (findNode_some hf).2
  simp [graph] at hm
  rcases hm with rfl | rfl | rfl
  · exact (hn name.symm).elim
  · simp [a,b]
  · simp [a,sink]

theorem bNoncall : ∀ n nd, n ≠ bA.name → findNode graphA n = some nd → nd.op ≠ bA.op := by
  intro n nd hn hf
  have hm := (findNode_some hf).1
  have name := (findNode_some hf).2
  rw [graphA_shape] at hm
  simp at hm
  rcases hm with rfl | rfl
  · exact (hn name.symm).elim
  · simp [bA,sinkA]

theorem validStep1 : VerifiedPortFlattenStep iface ⟨semAB, graph, graphOut⟩ ⟨semB, graphA, outputsA⟩ := by
  apply VerifiedPortFlattenStep.step semB a.op graph a [] [] outA nsA absent rank graphOut findA rfl
  · intro x y h; exact List.append_cancel_left h
  · intro nd hnd hne n
    simp [graph] at hnd
    rcases hnd with rfl | rfl | rfl
    · exact (hne rfl).elim
    · simp [b, nsA]
    · simp [sink, nsA]
  · intro nd hnd hne
    simp [graph] at hnd
    rcases hnd with rfl | rfl | rfl <;> simp [a,b,sink,absent] at *
  · intro nd hnd; simp at hnd
  · exact graphRanked
  · intro n out hd; exact (aNoDemand n out hd).elim
  · exact aNoncall
  · intro name output hout n port hsrc hne
    have hm : output ∈ graphOut := List.mem_of_find?_eq_some hout
    simp [graphOut] at hm
    subst output
    simp only [Src.node.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    exact ⟨sink, by simp [findNode, graph, a, b, sink]⟩

theorem validStep2 : VerifiedPortFlattenStep iface ⟨semB, graphA, outputsA⟩ ⟨sem, graphAB, outputsAB⟩ := by
  apply VerifiedPortFlattenStep.step sem bA.op graphA bA [] mapB outB nsB absent rank outputsA findB rfl
  · intro x y h; exact List.append_cancel_left h
  · intro nd hnd hne n
    rw [graphA_shape] at hnd
    simp at hnd
    rcases hnd with rfl | rfl
    · exact (hne rfl).elim
    · simp [sinkA, nsB]
  · intro nd hnd hne
    rw [graphA_shape] at hnd
    simp at hnd
    rcases hnd with rfl | rfl <;> simp [bA,sinkA,absent] at *
  · intro nd hnd; simp at hnd
  · exact graphARanked
  · intro n out hd; exact (bNoDemand n out hd).elim
  · exact bNoncall
  · intro name output hout n port hsrc hne
    rw [outputsA_shape] at hout
    have hm : output ∈ graphOut := List.mem_of_find?_eq_some hout
    simp [graphOut] at hm
    subst output
    simp only [Src.node.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    exact ⟨sinkA, by rw [graphA_shape]; simp [findNode, bA, sinkA, sink]⟩

theorem dependentTwoStepSequence : VerifiedPortFlattenSequence iface
    ⟨semAB, graph, graphOut⟩ ⟨sem, graphAB, outputsAB⟩ :=
  .step validStep1 (.step validStep2 (.refl _))

theorem everyOutputPreserved (name : Str) (value : Nat) :
    DenotesGraphOutput semAB graph iface graphOut name value ↔
    DenotesGraphOutput sem graphAB iface outputsAB name value :=
  dependentTwoStepSequence.preserves iface _ _ name value

theorem twoCallsPreserved (value : Nat) :
    DenotesGraphOutput semAB graph iface graphOut "result".toList value ↔
    DenotesGraphOutput sem graphAB iface outputsAB "result".toList value :=
  everyOutputPreserved "result".toList value

theorem originalTwoCallsYieldSix : DenotesGraphOutput semAB graph iface graphOut "result".toList 6 := by
  apply (twoCallsPreserved 6).mpr
  exact ⟨1, by decide⟩

end TwoCalls
