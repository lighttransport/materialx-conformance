import MtlxSpec.GraphSequence
open MtlxSpec
namespace SameCalls

def a : GNode Nat := ⟨"a".toList, "call".toList, [("in".toList, .val 3)]⟩
def b : GNode Nat := ⟨"b".toList, "call".toList,
  [("in".toList, .node a.name "out".toList)]⟩
def bA : GNode Nat := ⟨"b".toList, "call".toList, [("in".toList, .val 3)]⟩
def sink : GNode Nat := ⟨"sink".toList, "sum".toList,
  [("x".toList, .node a.name "out".toList), ("y".toList, .node b.name "out".toList)]⟩
def graph : List (GNode Nat) := [a,b,sink]
def iface : Str → Option Nat := fun _ => none
def sem : Sem Nat := fun op args _ =>
  if op == "sum".toList then some ((args.map (·.2)).foldl (·+·) 0) else none
def bodyOut : List (GOutput Nat) := [⟨"out".toList, .iface "body_in".toList⟩]
def mapping : List (Str × Str) := [("body_in".toList, "in".toList)]
def graphOut : List (GOutput Nat) := [⟨"result".toList, .node sink.name "out".toList⟩]
def nsA (n : Str) := "namespace_a_".toList ++ n
def nsB (n : Str) := "namespace_b_".toList ++ n
def absent : Str := "missing".toList
noncomputable def callSem : Sem Nat := graphCallSemWithInputs sem a.op [] iface mapping bodyOut
def graphA := flattenCallPorts a.name nsA mapping a.ins bodyOut absent graph []
def routeA := graphCallOutputRoute bodyOut nsA (graphCallSourceMap mapping a.ins) absent
def outputsA := rewriteCallPortOutputs a.name routeA graphOut
def graphAB := flattenCallPorts bA.name nsB mapping bA.ins bodyOut absent graphA []
def routeB := graphCallOutputRoute bodyOut nsB (graphCallSourceMap mapping bA.ins) absent
def outputsAB := rewriteCallPortOutputs bA.name routeB outputsA

def sinkA : GNode Nat := ⟨"sink".toList, "sum".toList,
  [("x".toList, .val 3), ("y".toList, .node b.name "out".toList)]⟩
def sinkAB : GNode Nat := ⟨"sink".toList, "sum".toList,
  [("x".toList, .val 3), ("y".toList, .val 3)]⟩

theorem graphA_shape : graphA = [bA,sinkA] := by rfl
theorem graphAB_shape : graphAB = [sinkAB] := by rfl
theorem outputsA_shape : outputsA = graphOut := by rfl
theorem outputsAB_shape : outputsAB = graphOut := by rfl

theorem findA : findNode graph a.name = some a := by simp [findNode, graph, a, b, sink]
theorem findB : findNode graphA bA.name = some bA := by
  rw [graphA_shape]
  simp [findNode, bA]

theorem graphClosed : ∀ nd ∈ graph, ∀ p ∈ nd.ins,
    match p.2 with | .node m _ => m = a.name ∨ ∃ md, findNode graph m = some md | _ => True := by
  intro nd hnd p hp
  simp [graph] at hnd
  rcases hnd with rfl | rfl | rfl <;> simp [a,b,sink] at hp
  all_goals
    rcases hp with rfl | rfl <;> simp [findNode, graph, a, b, sink]

theorem graphAClosed : ∀ nd ∈ graphA, ∀ p ∈ nd.ins,
    match p.2 with | .node m _ => m = bA.name ∨ ∃ md, findNode graphA m = some md | _ => True := by
  rw [graphA_shape]
  intro nd hnd p hp
  simp at hnd
  rcases hnd with rfl | rfl
  · simp [bA] at hp; subst p; trivial
  · simp [sinkA] at hp
    rcases hp with rfl | rfl <;> simp [bA,b,sinkA]


theorem firstStep (value : Nat) :
    DenotesGraphOutput callSem graph iface graphOut "result".toList value ↔
    DenotesGraphOutput callSem graphA iface outputsA "result".toList value := by
  apply DenotesGraphOutput_flattenCallPorts_same_op (V := Nat) sem a.op graph iface a findA rfl
    [] mapping bodyOut ?_ nsA ?_ ?_ absent ?_ ?_ (fun _ => False) ?_ ?_ ?_ ?_ ?_
    ?_ graphOut "result".toList ?_ value
  · intro n nd h; simp [findNode] at h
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
  · intro input node port hlookup
    simp [a, List.lookup] at hlookup
    split at hlookup <;> simp_all
  · intros n h; exact h.elim
  · intros n h; exact h.elim
  · intros n h; exact h.elim
  · exact ⟨[("in".toList, 3)], 0, by rfl⟩
  · intro nd hnd p hp
    cases hs : p.2 <;> simpa [hs] using graphClosed nd hnd p hp
  · intro output hout n port hsrc hne
    have hm : output ∈ graphOut := List.mem_of_find?_eq_some hout
    simp [graphOut] at hm
    subst output
    simp only [Src.node.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    exact ⟨sink, by simp [findNode, graph, a, b, sink]⟩

theorem secondStep (value : Nat) :
    DenotesGraphOutput callSem graphA iface outputsA "result".toList value ↔
    DenotesGraphOutput callSem graphAB iface outputsAB "result".toList value := by
  apply DenotesGraphOutput_flattenCallPorts_same_op (V := Nat) sem bA.op graphA iface bA findB rfl
    [] mapping bodyOut ?_ nsB ?_ ?_ absent ?_ ?_ (fun _ => False) ?_ ?_ ?_ ?_ ?_
    ?_ outputsA "result".toList ?_ value
  · intro n nd h; simp [findNode] at h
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
  · intro input node port hlookup
    simp [bA, List.lookup] at hlookup
    split at hlookup <;> simp_all
  · intros n h; exact h.elim
  · intros n h; exact h.elim
  · intros n h; exact h.elim
  · exact ⟨[("in".toList, 3)], 0, by rfl⟩
  · intro nd hnd p hp
    cases hs : p.2 <;> simpa [hs] using graphAClosed nd hnd p hp
  · intro output hout n port hsrc hne
    rw [outputsA_shape] at hout
    have hm : output ∈ graphOut := List.mem_of_find?_eq_some hout
    simp [graphOut] at hm
    subst output
    simp only [Src.node.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    exact ⟨sinkA, by rw [graphA_shape]; simp [findNode, bA, sinkA, sink]⟩


theorem validSameStep1 : VerifiedPortFlattenStep iface ⟨callSem, graph, graphOut⟩ ⟨callSem, graphA, outputsA⟩ := by
  apply VerifiedPortFlattenStep.retainSameOp sem a.op graph a [] mapping bodyOut nsA absent
    (fun _ => False) graphOut findA rfl
  · intro n nd h; simp [findNode] at h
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
  · intro input node port hlookup
    simp [a, List.lookup] at hlookup
    split at hlookup <;> simp_all
  · intros n h; exact h.elim
  · intros n h; exact h.elim
  · intros n h; exact h.elim
  · exact ⟨[("in".toList, 3)], 0, by rfl⟩
  · intro nd hnd p hp
    cases hs : p.2 <;> simpa [hs] using graphClosed nd hnd p hp
  · intro name output hout n port hsrc hne
    have hm : output ∈ graphOut := List.mem_of_find?_eq_some hout
    simp [graphOut] at hm
    subst output
    simp only [Src.node.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    exact ⟨sink, by simp [findNode, graph, a, b, sink]⟩

theorem validSameStep2 : VerifiedPortFlattenStep iface ⟨callSem, graphA, outputsA⟩ ⟨callSem, graphAB, outputsAB⟩ := by
  apply VerifiedPortFlattenStep.retainSameOp sem bA.op graphA bA [] mapping bodyOut nsB absent
    (fun _ => False) outputsA findB rfl
  · intro n nd h; simp [findNode] at h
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
  · intro input node port hlookup
    simp [bA, List.lookup] at hlookup
    split at hlookup <;> simp_all
  · intros n h; exact h.elim
  · intros n h; exact h.elim
  · intros n h; exact h.elim
  · exact ⟨[("in".toList, 3)], 0, by rfl⟩
  · intro nd hnd p hp
    cases hs : p.2 <;> simpa [hs] using graphAClosed nd hnd p hp
  · intro name output hout n port hsrc hne
    rw [outputsA_shape] at hout
    have hm : output ∈ graphOut := List.mem_of_find?_eq_some hout
    simp [graphOut] at hm
    subst output
    simp only [Src.node.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    exact ⟨sinkA, by rw [graphA_shape]; simp [findNode, bA, sinkA, sink]⟩

theorem sameOpSequence : VerifiedPortFlattenSequence iface
    ⟨callSem, graph, graphOut⟩ ⟨callSem, graphAB, outputsAB⟩ :=
  .step validSameStep1 (.step validSameStep2 (.refl _))

theorem bothCallsPreserved (value : Nat) :
    DenotesGraphOutput callSem graph iface graphOut "result".toList value ↔
    DenotesGraphOutput callSem graphAB iface outputsAB "result".toList value :=
  sameOpSequence.preserves iface _ _ "result".toList value


theorem graphABNoCalls : ∀ n nd, findNode graphAB n = some nd → nd.op ≠ a.op := by
  intro n nd hf
  have hm := (findNode_some hf).1
  rw [graphAB_shape] at hm
  simp at hm
  subst nd
  simp [sinkAB, a]

theorem bothCallsToBase (value : Nat) :
    DenotesGraphOutput callSem graph iface graphOut "result".toList value ↔
    DenotesGraphOutput sem graphAB iface outputsAB "result".toList value := by
  exact (bothCallsPreserved value).trans
    (DenotesGraphOutput_drop_unused_call_semantics sem a.op [] iface mapping bodyOut
      graphAB outputsAB graphABNoCalls "result".toList value)

theorem bothCallsYieldSix : DenotesGraphOutput callSem graph iface graphOut "result".toList 6 := by
  apply (bothCallsToBase 6).mpr
  exact ⟨1, by decide⟩

/-- Flatten the downstream call first, while its input depends on another
instance of the same operation. -/
def rank (n : Str) := if n == "sink".toList then 2 else if n == "b".toList then 1 else 0

theorem graphRanked : WellRanked graph iface rank := by
  intro nd hnd p hp
  simp [graph] at hnd
  rcases hnd with rfl | rfl | rfl <;> simp [a,b,sink] at hp
  all_goals
    rcases hp with rfl | rfl <;> simp [findNode, graph, a, b, sink, rank]

theorem findOriginalB : findNode graph b.name = some b := by simp [findNode, graph, a, b]

theorem demandedOnlyA (n out : Str) (h : GraphDemand graph b.name n out) :
    n = a.name ∧ out = "out".toList := by
  induction h with
  | direct hfind hp hsrc =>
    have hb : _ = b := Option.some.inj (hfind.symm.trans findOriginalB)
    subst_vars
    simp [b] at hp
    subst_vars
    simp [a] at hsrc ⊢
    exact ⟨hsrc.1.symm, hsrc.2.symm⟩
  | step hn hfind hp hsrc ih =>
    obtain ⟨hname, _⟩ := ih
    subst_vars
    rw [findA] at hfind
    cases hfind
    simp [a] at hp
    subst_vars
    cases hsrc

theorem demandedWrappedSem : ∀ n out, GraphDemand graph b.name n out → ∀ nd,
    findNode graph n = some nd → ∀ fuel args,
    evalGraphInputs callSem graph iface fuel nd.ins = some args →
      ∃ v, callSem nd.op args out = some v := by
  intro n out hd nd hf fuel args ha
  obtain ⟨hn, ho⟩ := demandedOnlyA n out hd
  subst n
  subst out
  rw [findA] at hf
  cases hf
  have hargs : args = [("in".toList, 3)] := by simpa [evalGraphInputs, a, allSome] using ha.symm
  subst args
  refine ⟨3, ?_⟩
  change graphOutputValue sem [] (graphCallIface iface mapping [("in".toList, 3)]) bodyOut "out".toList = some 3
  apply (graphOutputValue_spec _ _ _ _ _ _).mpr
  exact ⟨0, by decide⟩

def graphB := flattenCallPorts b.name nsB mapping b.ins bodyOut absent graph []
def outputsB := rewriteCallPortOutputs b.name
  (graphCallOutputRoute bodyOut nsB (graphCallSourceMap mapping b.ins) absent) graphOut

theorem rankedDownstreamFirst : VerifiedPortFlattenStep iface
    ⟨callSem, graph, graphOut⟩ ⟨callSem, graphB, outputsB⟩ := by
  apply VerifiedPortFlattenStep.retainSameOp_ranked iface sem b.op graph b [] mapping bodyOut
    nsB absent rank graphOut findOriginalB rfl
  · intro n nd h; simp [findNode] at h
  · intro x y h; exact List.append_cancel_left h
  · intro nd hnd hne n
    simp [graph] at hnd
    rcases hnd with rfl | rfl | rfl
    · simp [a, nsB]
    · exact (hne rfl).elim
    · simp [sink, nsB]
  · intro nd hnd hne
    simp [graph] at hnd
    rcases hnd with rfl | rfl | rfl <;> simp [a,b,sink,absent] at *
  · intro nd hnd; simp at hnd
  · exact graphRanked
  · exact demandedWrappedSem
  · intro name output hout n port hsrc hne
    have hm : output ∈ graphOut := List.mem_of_find?_eq_some hout
    simp [graphOut] at hm
    subst output
    simp only [Src.node.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    exact ⟨sink, by simp [findNode, graph, a, b, sink]⟩

theorem downstreamFirstPreserves (value : Nat) :
    DenotesGraphOutput callSem graph iface graphOut "result".toList value ↔
    DenotesGraphOutput callSem graphB iface outputsB "result".toList value :=
  rankedDownstreamFirst.preserves iface _ _ "result".toList value

/-- The upstream operation is genuinely provided by the graph wrapper, not
by the base semantics; the rewritten graph still denotes the same result. -/
theorem baseCannotEvaluateCall : sem a.op [("in".toList, 3)] "out".toList = none := by decide

theorem downstreamFirstYieldsSix :
    DenotesGraphOutput callSem graphB iface outputsB "result".toList 6 :=
  (downstreamFirstPreserves 6).mp bothCallsYieldSix

/-- Continue the reverse order: the downstream rewrite leaves both sink
inputs pointing to the retained upstream call. -/
def sinkB : GNode Nat := ⟨"sink".toList, "sum".toList,
  [("x".toList, .node a.name "out".toList), ("y".toList, .node a.name "out".toList)]⟩
def graphBA := flattenCallPorts a.name nsA mapping a.ins bodyOut absent graphB []
def outputsBA := rewriteCallPortOutputs a.name
  (graphCallOutputRoute bodyOut nsA (graphCallSourceMap mapping a.ins) absent) outputsB

theorem graphB_shape : graphB = [a,sinkB] := by rfl
theorem graphBA_shape : graphBA = [sinkAB] := by rfl
theorem outputsB_shape : outputsB = graphOut := by rfl
theorem outputsBA_shape : outputsBA = graphOut := by rfl

theorem findAB : findNode graphB a.name = some a := by
  rw [graphB_shape]
  simp [findNode, a]

theorem graphBRanked : WellRanked graphB iface rank := by
  rw [graphB_shape]
  intro nd hnd p hp
  simp at hnd
  rcases hnd with rfl | rfl <;> simp [a,sinkB] at hp
  all_goals
    rcases hp with rfl | rfl <;> simp [findNode, a, sinkB, rank]

theorem upstreamCallHasNoDemand (n out : Str) : ¬ GraphDemand graphB a.name n out := by
  intro h
  induction h with
  | direct hfind hp hsrc =>
    rw [findAB] at hfind
    cases hfind
    simp [a] at hp
    subst_vars
    cases hsrc
  | step _ _ _ _ ih => exact ih

theorem reverseSecondStep : VerifiedPortFlattenStep iface
    ⟨callSem, graphB, outputsB⟩ ⟨callSem, graphBA, outputsBA⟩ := by
  apply VerifiedPortFlattenStep.retainSameOp_ranked iface sem a.op graphB a [] mapping bodyOut
    nsA absent rank outputsB findAB rfl
  · intro n nd h; simp [findNode] at h
  · intro x y h; exact List.append_cancel_left h
  · intro nd hnd hne n
    rw [graphB_shape] at hnd
    simp at hnd
    rcases hnd with rfl | rfl
    · exact (hne rfl).elim
    · simp [sinkB, nsA]
  · intro nd hnd hne
    rw [graphB_shape] at hnd
    simp at hnd
    rcases hnd with rfl | rfl <;> simp [a,sinkB,absent] at *
  · intro nd hnd; simp at hnd
  · exact graphBRanked
  · intro n out hd; exact (upstreamCallHasNoDemand n out hd).elim
  · intro name output hout n port hsrc hne
    rw [outputsB_shape] at hout
    have hm : output ∈ graphOut := List.mem_of_find?_eq_some hout
    simp [graphOut] at hm
    subst output
    simp only [Src.node.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    exact ⟨sinkB, by rw [graphB_shape]; simp [findNode, a, sinkB, sink]⟩

theorem reverseSequence : VerifiedPortFlattenSequence iface
    ⟨callSem, graph, graphOut⟩ ⟨callSem, graphBA, outputsBA⟩ :=
  .step rankedDownstreamFirst (.step reverseSecondStep (.refl _))

theorem graphBANoCalls : ∀ n nd, findNode graphBA n = some nd → nd.op ≠ a.op := by
  intro n nd hf
  have hm := (findNode_some hf).1
  rw [graphBA_shape] at hm
  simp at hm
  subst nd
  simp [sinkAB, a]

theorem reverseSequenceToBase (value : Nat) :
    DenotesGraphOutput callSem graph iface graphOut "result".toList value ↔
    DenotesGraphOutput sem graphBA iface outputsBA "result".toList value :=
  reverseSequence.preserves_drop_unused iface _ sem a.op [] mapping bodyOut graphBA outputsBA
    graphBANoCalls "result".toList value

theorem reverseSequenceYieldsSix :
    DenotesGraphOutput sem graphBA iface outputsBA "result".toList 6 := by
  exact (reverseSequenceToBase 6).mp bothCallsYieldSix

/-- For this dependency, either valid flattening order reaches the same
node list and rewritten graph outputs, not merely equivalent values. -/
theorem reverseAndForwardOutputsAgree (name : Str) (value : Nat) :
    DenotesGraphOutput callSem graphAB iface outputsAB name value ↔
      DenotesGraphOutput callSem graphBA iface outputsBA name value :=
  VerifiedPortFlattenSequence.outputs_agree iface _ _ _ sameOpSequence reverseSequence name value

theorem reverseAndForwardSameGraph : graphBA = graphAB := by
  rw [graphBA_shape, graphAB_shape]

theorem reverseAndForwardSameOutputs : outputsBA = outputsAB := by
  rw [outputsBA_shape, outputsAB_shape]

end SameCalls
