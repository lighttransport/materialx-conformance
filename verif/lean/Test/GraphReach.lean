import MtlxSpec.Graph
open MtlxSpec
namespace ReachTest

def leaf : GNode Nat := ⟨"leaf".toList, "good".toList, []⟩
def stray : GNode Nat := ⟨"stray".toList, "bad".toList, []⟩
def call : GNode Nat := ⟨"call".toList, "graph".toList,
  [("in".toList, .node "leaf".toList "out".toList)]⟩
def graph : List (GNode Nat) := [leaf, stray, call]
def iface : Str → Option Nat := fun _ => none
def rank (n : Str) : Nat := if n == "call".toList then 1 else 0

def sem : Sem Nat := fun op _ _ => if op == "good".toList then some 7 else none

theorem graphWellRanked : WellRanked graph iface rank := by
  intro nd hnd p hp
  simp [graph] at hnd
  rcases hnd with rfl | rfl | rfl <;> simp [leaf, stray, call] at hp
  subst p
  simp [findNode, graph, leaf, stray, call, rank]

theorem callFound : findNode graph call.name = some call := by
  simp [findNode, graph, call, leaf, stray]

theorem upstreamOnlyLeaf (n : Str) (h : GraphUpstream graph call.name n) :
    n = leaf.name := by
  induction h with
  | direct hfind hp hsrc =>
    have hcall : _ = call := Option.some.inj (hfind.symm.trans callFound)
    subst_vars
    simp [call] at hp
    subst_vars
    simp [leaf] at hsrc ⊢; exact hsrc.1.symm
  | step hn hfind hp hsrc ih =>
    have hn : _ = leaf.name := ih
    subst_vars
    have hf : findNode graph leaf.name = some leaf := by
      simp [findNode, graph, leaf]
    rw [hf] at hfind
    cases hfind
    simp [leaf] at hp


theorem strayIsPartial : sem stray.op [] "out".toList = none := by decide
theorem strayIsLowerRank : rank stray.name < rank call.name := by decide
theorem strayNotUpstream : ¬ GraphUpstream graph call.name stray.name := by
  intro h
  have := upstreamOnlyLeaf _ h
  simp [leaf, stray] at this

theorem reachableTotal : ∀ n, GraphUpstream graph call.name n → ∀ nd,
    findNode graph n = some nd → ∀ args out, ∃ v, sem nd.op args out = some v := by
  intro n hn nd hf args out
  have hleaf := upstreamOnlyLeaf n hn
  subst n
  have found : findNode graph leaf.name = some leaf := by simp [findNode, graph, leaf]
  rw [found] at hf
  cases hf
  exact ⟨7, by simp [sem, leaf]⟩

theorem noncall : ∀ n nd, n ≠ call.name → findNode graph n = some nd → nd.op ≠ "graph".toList := by
  intro n nd hne hf
  have hm := (findNode_some hf).1
  have hn := (findNode_some hf).2
  simp [graph] at hm
  rcases hm with rfl | rfl | rfl
  · simp [leaf]
  · simp [stray]
  · exact (hne hn.symm).elim

theorem callInputsExist : ∃ args, ∃ fuel, evalGraphInputs
    (graphCallSemWithInputs sem "graph".toList [] iface [] []) graph iface fuel call.ins = some args := by
  exact graphCall_inputs_total_of_reachable_sem sem "graph".toList graph iface call callFound
    [] [] [] rank graphWellRanked reachableTotal noncall

def namespaceName (n : Str) := "inline_".toList ++ n
def bodyOut : List (GOutput Nat) := [⟨"out".toList, .iface "x".toList⟩]
def interfaceMap : List (Str × Str) := [("x".toList, "in".toList)]
def graphOut : List (GOutput Nat) := [⟨"result".toList, .node call.name "out".toList⟩]
def missing : Str := "missing".toList

theorem flattenOutputs (value : Nat) :
    DenotesGraphOutput (graphCallSemWithInputs sem "graph".toList [] iface interfaceMap bodyOut)
      graph iface graphOut "result".toList value ↔
    DenotesGraphOutput sem (flattenCallPorts call.name namespaceName interfaceMap call.ins bodyOut missing graph [])
      iface (rewriteCallPortOutputs call.name
        (graphCallOutputRoute bodyOut namespaceName (graphCallSourceMap interfaceMap call.ins) missing) graphOut)
      "result".toList value := by
  apply DenotesGraphOutput_flattenCallPorts_equiv_of_reachable_sem sem "graph".toList graph iface call
    callFound rfl [] interfaceMap bodyOut namespaceName ?_ ?_ missing ?_ ?_ rank graphWellRanked
    reachableTotal noncall graphOut "result".toList ?_ value
  · intro a b h; exact List.append_cancel_left h
  · intro nd hnd hne n
    simp [graph] at hnd
    rcases hnd with rfl | rfl | rfl
    · simp [leaf, namespaceName]
    · simp [stray, namespaceName]
    · exact (hne rfl).elim
  · intro nd hnd hne
    simp [graph] at hnd
    rcases hnd with rfl | rfl | rfl <;> simp [leaf, stray, call, missing] at *
  · intro nd hnd
    simp at hnd
  · intro output hout n port hsrc hne
    have hm : output ∈ graphOut := List.mem_of_find?_eq_some hout
    simp [graphOut] at hm
    subst output
    simp only [Src.node.injEq] at hsrc
    exact (hne hsrc.1.symm).elim

theorem originalOutput7 : DenotesGraphOutput
    (graphCallSemWithInputs sem "graph".toList [] iface interfaceMap bodyOut)
    graph iface graphOut "result".toList 7 := by
  apply (flattenOutputs 7).mpr
  exact ⟨1, by decide⟩


-- The reachable leaf is defined only for the demanded port and actual input list.
def demandSem : Sem Nat := fun op args out =>
  if op == "good".toList && args.isEmpty && out == "out".toList then some 7 else none

theorem demandSemOtherPortUndefined : demandSem leaf.op [] "missing".toList = none := by decide
theorem demandSemOtherArgsUndefined : demandSem leaf.op [("unused".toList, 3)] "out".toList = none := by decide

theorem demandOnlyLeafOut (n out : Str) (h : GraphDemand graph call.name n out) :
    n = leaf.name ∧ out = "out".toList := by
  induction h with
  | direct hfind hp hsrc =>
    have hc : _ = call := Option.some.inj (hfind.symm.trans callFound)
    subst_vars
    simp [call] at hp
    subst_vars
    simp [leaf] at hsrc ⊢
    exact ⟨hsrc.1.symm, hsrc.2.symm⟩
  | step hn hfind hp hsrc ih =>
    obtain ⟨hname, _⟩ := ih
    subst_vars
    have hf : findNode graph leaf.name = some leaf := by simp [findNode, graph, leaf]
    rw [hf] at hfind
    cases hfind
    simp [leaf] at hp

theorem demandedSemDefined : ∀ n out, GraphDemand graph call.name n out → ∀ nd,
    findNode graph n = some nd → ∀ fuel args,
    evalGraphInputs (graphCallSemWithInputs demandSem "graph".toList [] iface interfaceMap bodyOut)
      graph iface fuel nd.ins = some args → ∃ v, demandSem nd.op args out = some v := by
  intro n out hd nd hf fuel args ha
  obtain ⟨hn, ho⟩ := demandOnlyLeafOut n out hd
  subst n
  subst out
  have found : findNode graph leaf.name = some leaf := by simp [findNode, graph, leaf]
  rw [found] at hf
  cases hf
  have hargs : args = [] := by simpa [evalGraphInputs, leaf, allSome] using ha.symm
  subst args
  exact ⟨7, by decide⟩

theorem demandFlattenOutputs (value : Nat) :
    DenotesGraphOutput (graphCallSemWithInputs demandSem "graph".toList [] iface interfaceMap bodyOut)
      graph iface graphOut "result".toList value ↔
    DenotesGraphOutput demandSem (flattenCallPorts call.name namespaceName interfaceMap call.ins bodyOut missing graph [])
      iface (rewriteCallPortOutputs call.name
        (graphCallOutputRoute bodyOut namespaceName (graphCallSourceMap interfaceMap call.ins) missing) graphOut)
      "result".toList value := by
  apply DenotesGraphOutput_flattenCallPorts_equiv_of_demanded_sem demandSem "graph".toList graph iface call
    callFound rfl [] interfaceMap bodyOut namespaceName ?_ ?_ missing ?_ ?_ rank graphWellRanked
    demandedSemDefined noncall graphOut "result".toList ?_ value
  · intro a b h; exact List.append_cancel_left h
  · intro nd hnd hne n
    simp [graph] at hnd
    rcases hnd with rfl | rfl | rfl
    · simp [leaf, namespaceName]
    · simp [stray, namespaceName]
    · exact (hne rfl).elim
  · intro nd hnd hne
    simp [graph] at hnd
    rcases hnd with rfl | rfl | rfl <;> simp [leaf, stray, call, missing] at *
  · intro nd hnd
    simp at hnd
  · intro output hout n port hsrc hne
    have hm : output ∈ graphOut := List.mem_of_find?_eq_some hout
    simp [graphOut] at hm
    subst output
    simp only [Src.node.injEq] at hsrc
    exact (hne hsrc.1.symm).elim

theorem demandOutput7 : DenotesGraphOutput
    (graphCallSemWithInputs demandSem "graph".toList [] iface interfaceMap bodyOut)
    graph iface graphOut "result".toList 7 := by
  apply (demandFlattenOutputs 7).mpr
  exact ⟨1, by decide⟩

end ReachTest
