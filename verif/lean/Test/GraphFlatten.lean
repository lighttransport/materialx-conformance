import MtlxSpec

open MtlxSpec

namespace GraphFlattenRegression

def testSem : Sem Nat := fun op args _ =>
  if op == "six".toList then some 6
  else if op == "three".toList then some 3
  else if op == "identity".toList then args.lookup "in".toList
  else if op == "add".toList then some ((args.map (·.2)).foldl (· + ·) 0)
  else none

def callName : Str := "call".toList
def replacementName : Str := "inline_impl".toList
def sinkName : Str := "sink".toList
def outName : Str := "out".toList
def namespaceName (n : Str) : Str := "inline_".toList ++ n
def iface : Str → Option Nat := fun _ => none

def callNode : GNode Nat := ⟨callName, "six".toList, []⟩
def sinkNode : GNode Nat :=
  ⟨sinkName, "add".toList,
    [("in1".toList, .node callName outName), ("in2".toList, .val 1)]⟩
def caller : List (GNode Nat) := [callNode, sinkNode]

def leafNode : GNode Nat := ⟨"leaf".toList, "three".toList, []⟩
def implNode : GNode Nat :=
  ⟨"impl".toList, "add".toList,
    [("in1".toList, .node "leaf".toList outName),
     ("in2".toList, .node "leaf".toList outName)]⟩
def body : List (GNode Nat) := [leafNode, implNode]

def implOutput : GOutput Nat := ⟨outName, .node "impl".toList outName⟩
def implOutputs : List (GOutput Nat) := [implOutput]

theorem implOutputConnectsToImplNode :
    DenotesGraphOutput testSem body iface implOutputs outName 6 := by
  have hfind : findGraphOutput implOutputs outName = some implOutput := by
    simp [findGraphOutput, implOutputs, implOutput, outName]
  have hnode : Denotes testSem body iface "impl".toList outName 6 := by
    exact ⟨2, by decide⟩
  exact (DenotesGraphOutput_node_iff testSem body iface implOutputs outName implOutput hfind
    "impl".toList outName rfl 6).2 hnode

def outputBackedCallOp : Str := "graph_call".toList
def outputBackedCallName : Str := "graph_call_node".toList
def outputBackedCallNode : GNode Nat :=
  ⟨outputBackedCallName, outputBackedCallOp, []⟩
noncomputable def outputBackedSem : Sem Nat :=
  graphCallSem testSem outputBackedCallOp body iface implOutputs

theorem outputBackedCallContract :
    Denotes outputBackedSem [outputBackedCallNode] iface outputBackedCallName outName 6 ↔
      DenotesGraphOutput testSem body iface implOutputs outName 6 := by
  simpa [outputBackedSem, outputBackedCallNode, outputBackedCallName, outputBackedCallOp] using
    (Denotes_graphCallSem_call_iff testSem outputBackedCallOp outputBackedCallName
      body iface implOutputs outName 6)

theorem outputBackedCallDenotes :
    Denotes outputBackedSem [outputBackedCallNode] iface outputBackedCallName outName 6 :=
  outputBackedCallContract.mpr implOutputConnectsToImplNode

def connectedCallOp : Str := "graph_call_with_inputs".toList
def connectedCallName : Str := "connected_call".toList
def connectedInputName : Str := "input".toList
def bodyInterfaceName : Str := "x".toList
def seedName : Str := "seed".toList
def passName : Str := "pass".toList
def connectedCallerIface : Str → Option Nat := fun _ => none
def seedNode : GNode Nat := ⟨seedName, "six".toList, []⟩
def connectedCallNode : GNode Nat :=
  ⟨connectedCallName, connectedCallOp, [(connectedInputName, .node seedName outName)]⟩
def connectedCaller : List (GNode Nat) := [seedNode, connectedCallNode]
def connectedBodyNode : GNode Nat :=
  ⟨passName, "identity".toList, [("in".toList, .iface bodyInterfaceName)]⟩
def connectedBody : List (GNode Nat) := [connectedBodyNode]
def connectedOutput : GOutput Nat := ⟨outName, .node passName outName⟩
def connectedOutputs : List (GOutput Nat) := [connectedOutput]
def connectedInterfaceMap : List (Str × Str) := [(bodyInterfaceName, connectedInputName)]
def connectedReplacementName : Str := "inline_connected".toList
def connectedNamespace (n : Str) : Str := "inline_".toList ++ n
def connectedBound (name : Str) : Option Nat :=
  if name == bodyInterfaceName then some 6 else none
def connectedFlat : List (GNode Nat) :=
  flattenCall connectedCallName connectedReplacementName connectedNamespace connectedBound
    connectedCaller connectedBody

def connectedSourcesFlat : List (GNode Nat) :=
  flattenCallSources connectedCallName connectedReplacementName connectedNamespace
    connectedInterfaceMap connectedCallNode.ins connectedCaller connectedBody

def connectedSourceInputIsNodeConnection : Bool :=
  match findNode connectedSourcesFlat (connectedNamespace passName) with
  | none => false
  | some nd =>
    match nd.ins with
    | [(_, .node name output)] => name == seedName && output == outName
    | _ => false

theorem connectedSourceSubstitutionKeepsNodeReference :
    connectedSourceInputIsNodeConnection = true := by
  decide

theorem connectedSourceFlattenedOutput :
    evalNode testSem connectedSourcesFlat connectedCallerIface 2
      (connectedNamespace passName) outName = some 6 := by
  decide

noncomputable def connectedCallSem : Sem Nat :=
  graphCallSemWithInputs testSem connectedCallOp connectedBody connectedCallerIface
    connectedInterfaceMap connectedOutputs

theorem connectedCallLookup :
    findNode connectedCaller connectedCallName = some connectedCallNode := by
  simp [findNode, connectedCaller, seedNode, connectedCallNode, connectedCallName, seedName,
    connectedCallOp, connectedInputName, outName]

theorem connectedInputsEvaluable : ∃ args, ∃ fuel,
    evalGraphInputs connectedCallSem connectedCaller connectedCallerIface fuel
      connectedCallNode.ins = some args := by
  exact ⟨[(connectedInputName, 6)], 1, by decide⟩

theorem connectedInterfaceMatches : ∀ args,
    (∃ fuel, evalGraphInputs connectedCallSem connectedCaller connectedCallerIface fuel
      connectedCallNode.ins = some args) →
    ∀ name, graphCallIface connectedCallerIface connectedInterfaceMap args name =
      mergeIface connectedBound connectedCallerIface name := by
  intro args hargs name
  have hargsValue : args = [(connectedInputName, 6)] := by
    rcases hargs with ⟨fuel, hfuel⟩
    cases fuel with
    | zero => simp [evalGraphInputs, evalNode, findNode, allSome,
        connectedCallNode, connectedInputName, seedName, outName] at hfuel
    | succ fuel =>
      cases fuel with
      | zero =>
        simp [evalGraphInputs, evalNode, findNode, allSome,
          connectedCallNode, connectedCaller, connectedCallSem, connectedCallOp,
          graphCallSemWithInputs, graphOutputValue, connectedCallName, connectedInputName,
          connectedCallerIface, seedNode, seedName, outName, testSem, beq_iff_eq] at hfuel
        simpa [connectedInputName] using hfuel.symm
      | succ fuel =>
        simp [evalGraphInputs, evalNode, findNode, allSome, connectedCallNode,
          connectedCaller, connectedCallSem, graphCallSemWithInputs, graphOutputValue,
          connectedCallOp, connectedCallName, connectedInputName, connectedCallerIface,
          seedNode, seedName, outName, testSem, beq_iff_eq] at hfuel
        simpa [connectedInputName] using hfuel.symm
  subst args
  cases hname : name == bodyInterfaceName with
  | false =>
    by_cases heq : name = bodyInterfaceName
    · subst name
      simp [bodyInterfaceName] at hname
    · simp [graphCallIface, connectedInterfaceMap, connectedInputName, connectedBound,
        bodyInterfaceName, connectedCallerIface, mergeIface, heq, beq_iff_eq] <;>
        split_ifs <;> simp_all
  | true =>
    have hnameEq : name = bodyInterfaceName := by
      simpa only [beq_iff_eq] using hname
    subst name
    simp [graphCallIface, connectedInterfaceMap, connectedInputName, connectedBound,
      bodyInterfaceName, connectedCallerIface, mergeIface]

theorem connectedFlattenLookup : ∀ n,
    findNode connectedFlat (connectedNamespace n) =
      (findNode (bindIfaceGraph connectedBound connectedBody) n).map
        (renameGNode connectedNamespace) := by
  intro n
  simp [findNode, connectedFlat, flattenCall, connectedReplacementName,
    connectedNamespace, connectedBound, connectedCaller, connectedCallNode,
    connectedCallName, connectedCallOp, connectedInputName, seedNode, seedName,
    connectedBody, connectedBodyNode, connectedCallSem, bodyInterfaceName,
    connectedCallerIface, rewriteCallSiteGraph, removeCallNode, rewriteCallGNode,
    rewriteCallBinding, rewriteCallSrc, renameGraph, renameGNode, renameBinding,
    renameSrc, bindIfaceGraph, bindIfaceGNode, bindIfaceBinding, bindIfaceSrc,
    findGraphOutput, connectedOutputs, connectedOutput, passName, outName]

theorem connectedInputCallDenotes :
    Denotes connectedCallSem connectedCaller connectedCallerIface connectedCallName outName 6 := by
  apply (Denotes_graphCallSemWithInputs_call_iff testSem connectedCallOp connectedCaller
    connectedCallerIface connectedCallNode connectedCallLookup rfl connectedBody connectedInterfaceMap
    connectedOutputs outName 6).mpr
  refine ⟨[(connectedInputName, 6)], ?_, ?_⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩

theorem connectedCallFlatteningEquivalent :
    Denotes connectedCallSem connectedCaller connectedCallerIface connectedCallName outName 6 ↔
      Denotes testSem connectedFlat connectedCallerIface (connectedNamespace passName) outName 6 := by
  have houtput : findGraphOutput connectedOutputs outName = some connectedOutput := by
    simp [findGraphOutput, connectedOutputs, connectedOutput, outName]
  exact Denotes_graphCall_flattenCall_output_iff testSem connectedCallOp connectedCaller
    connectedCallerIface connectedCallNode connectedCallLookup rfl connectedBody
    connectedInterfaceMap connectedOutputs outName connectedOutput houtput passName outName rfl
    connectedReplacementName connectedNamespace connectedBound connectedCallerIface
    connectedFlattenLookup connectedInterfaceMatches connectedInputsEvaluable 6

theorem connectedCallMatchesFlattenedBody :
    Denotes testSem connectedFlat connectedCallerIface (connectedNamespace passName) outName 6 :=
  connectedCallFlatteningEquivalent.mp connectedInputCallDenotes

def flat : List (GNode Nat) :=
  flattenCall callName replacementName namespaceName (fun _ => none) caller body

theorem lookupPreserved : ∀ n nd, n ≠ callName → findNode caller n = some nd →
    findNode flat n = some (rewriteCallGNode callName replacementName nd) := by
  intro n nd hnc hnode
  by_cases hsink : n = sinkName
  · subst n
    have hnd : sinkNode = nd := by
      simpa [caller, callNode, sinkNode, findNode, callName, sinkName, outName] using hnode
    subst nd
    simp [findNode, flat, flattenCall, rewriteCallSiteGraph, removeCallNode,
      rewriteCallGNode, rewriteCallBinding, rewriteCallSrc, caller, callNode, sinkNode,
      body, leafNode, implNode, namespaceName, callName, replacementName, sinkName,
      outName, renameGraph, renameGNode, bindIfaceGraph, bindIfaceGNode]
  · have hfalse : False := by
      simp [caller, callNode, sinkNode, findNode, callName, sinkName, outName] at hnode
      rcases hnode with ⟨hcall, _⟩ | ⟨_, ⟨hsink', _⟩⟩
      · exact hnc hcall.symm
      · exact hsink hsink'.symm
    exact False.elim hfalse

theorem callOutputPreserved : ∀ out v,
    Denotes testSem caller iface callName out v → Denotes testSem flat iface replacementName out v := by
  intro out v h
  obtain ⟨fuel, h⟩ := h
  cases fuel with
  | zero => simp [evalNode] at h
  | succ fuel =>
    have hv : v = 6 := by
      simp [evalNode, caller, callNode, findNode, allSome, callName, sinkName, outName,
        testSem] at h
      exact h.symm
    subst v
    refine ⟨2, ?_⟩
    simp [evalNode, flat, flattenCall, rewriteCallSiteGraph, removeCallNode,
      rewriteCallGNode, rewriteCallBinding, rewriteCallSrc, caller, callNode, sinkNode,
      body, leafNode, implNode, namespaceName, callName, replacementName, sinkName,
      outName, findNode, allSome, renameGraph, renameGNode, bindIfaceGraph,
      bindIfaceGNode, renameBinding, renameSrc, bindIfaceBinding, bindIfaceSrc,
      List.find?, testSem]

theorem callerClosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
    match p.2 with
    | .node m _ => m = callName ∨ ∃ md, findNode caller m = some md
    | _ => True := by
  intro nd hmem p hp
  simp [caller, callNode, sinkNode] at hmem
  rcases hmem with hcall | hsink
  · subst nd
    simp [callNode] at hp
  · subst nd
    simp [sinkNode] at hp
    rcases hp with hp | hp
    · subst p
      simp [callName]
    · subst p
      trivial

theorem callOutputEquivalent : ∀ out v,
    Denotes testSem caller iface callName out v ↔
      Denotes testSem flat iface replacementName out v := by
  intro out v
  constructor
  · exact callOutputPreserved out v
  · intro htarget
    have sourceSix : Denotes testSem caller iface callName out 6 := by
      exact ⟨1, by simp [evalNode, caller, callNode, findNode, allSome, testSem, callName]⟩
    have targetSix := callOutputPreserved out 6 sourceSix
    have hv := Denotes.unique testSem flat iface replacementName out v 6 htarget targetSix
    subst v
    exact sourceSix

theorem sinkPreserved :
    Denotes testSem caller iface sinkName outName 7 → Denotes testSem flat iface sinkName outName 7 :=
  Denotes_flattenCall_caller_forward testSem caller body iface callName replacementName
    namespaceName (fun _ => none) lookupPreserved callOutputPreserved sinkName outName 7
      (by decide)

theorem sinkFlatteningEquivalent :
    Denotes testSem caller iface sinkName outName 7 ↔
      Denotes testSem flat iface sinkName outName 7 :=
  Denotes_flattenCall_caller_equiv testSem caller body iface callName replacementName
    namespaceName (fun _ => none) lookupPreserved
    (by
      intro nd hmem p hp
      simp [caller, callNode, sinkNode] at hmem
      rcases hmem with hcall | hsink
      · subst nd
        simp [callNode] at hp
      · subst nd
        simp [sinkNode] at hp
        rcases hp with hp | hp
        · subst p
          simp [callName]
        · subst p
          trivial)
    callOutputEquivalent
    sinkName outName 7 (by decide) sinkNode
    (by simp [findNode, caller, callNode, sinkNode, callName, sinkName])

theorem sinkDenotes : Denotes testSem flat iface sinkName outName 7 := by
  exact sinkFlatteningEquivalent.mp ⟨2, by decide⟩

theorem sinkDenotesReturnsToCaller :
    Denotes testSem flat iface sinkName outName 7 →
      Denotes testSem caller iface sinkName outName 7 :=
  sinkFlatteningEquivalent.mpr

theorem flattenDepthShift :
    evalNode testSem caller iface 2 sinkName outName = some 7 ∧
    evalNode testSem flat iface 2 sinkName outName = none ∧
    evalNode testSem flat iface 3 sinkName outName = some 7 := by
  decide

end GraphFlattenRegression
