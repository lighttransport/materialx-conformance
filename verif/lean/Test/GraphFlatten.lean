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


def connectedSourceBound : Str → Option (Src Nat) :=
  graphCallSourceMap connectedInterfaceMap connectedCallNode.ins

def connectedSourceBodyNode : GNode Nat :=
  { connectedBodyNode with
    name := connectedNamespace passName,
    ins := [("in".toList, .node seedName outName)] }

theorem connectedSourceDenotationMatches : ∀ name value,
    DenotesSource testSem connectedSourcesFlat connectedCallerIface
      (bindIfaceSourceSrc connectedSourceBound (.iface name)) value ↔
    mergeIface connectedBound connectedCallerIface name = some value := by
  intro name value
  by_cases hname : name = bodyInterfaceName
  · subst name
    have hsource : bindIfaceSourceSrc connectedSourceBound
        (.iface bodyInterfaceName) = .node seedName outName := by
      simp [connectedSourceBound, graphCallSourceMap, bindIfaceSourceSrc,
        connectedInterfaceMap, connectedCallNode, connectedInputName,
        bodyInterfaceName, seedName, outName]
    constructor
    · rintro ⟨fuel, h⟩
      have hnode : evalNode testSem connectedSourcesFlat connectedCallerIface
          fuel seedName outName = some value := by
        simpa [evalSource, hsource] using h
      have hseed : Denotes testSem connectedSourcesFlat connectedCallerIface
          seedName outName 6 := ⟨1, by decide⟩
      have hvalue := Denotes.unique testSem connectedSourcesFlat connectedCallerIface
        seedName outName value 6 ⟨fuel, hnode⟩ hseed
      subst value
      simp [mergeIface, connectedBound, bodyInterfaceName]
    · intro h
      have hvalue : value = 6 := by
        exact (Option.some.inj (by
          simpa [mergeIface, connectedBound, bodyInterfaceName] using h)).symm
      subst value
      exact ⟨1, by simp [evalSource, hsource]; decide⟩
  · have hbound : connectedSourceBound name = none := by
      have hx : name ≠ "x".toList := by
        simpa [bodyInterfaceName] using hname
      simp only [connectedSourceBound, graphCallSourceMap, connectedInterfaceMap,
        connectedCallNode, connectedInputName, bodyInterfaceName, List.lookup]
      cases hbeq : name == "x".toList with
      | false => simp
      | true =>
        have heq : name = "x".toList := by
          simpa only [beq_iff_eq] using hbeq
        exact (hx heq).elim
    have hsource : bindIfaceSourceSrc connectedSourceBound (.iface name) = .iface name := by
      simp [hbound, bindIfaceSourceSrc]
    have hx : name ≠ "x".toList := by
      simpa [bodyInterfaceName] using hname
    have hcbound : connectedBound name = none := by
      simpa [connectedBound, bodyInterfaceName, beq_iff_eq] using hx
    simp [DenotesSource, evalSource, hsource, connectedCallerIface, mergeIface,
      hcbound]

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


theorem connectedSourceFlattenLookup : ∀ n,
    findNode connectedSourcesFlat (connectedNamespace n) =
      (findNode connectedBody n).map
        (renameBindIfaceSourceGNode connectedNamespace connectedSourceBound) := by
  intro n
  have hmap : graphCallSourceMap connectedInterfaceMap connectedCallNode.ins
      bodyInterfaceName = some (.node seedName outName) := by
    simp [graphCallSourceMap, connectedInterfaceMap,
      connectedCallNode, connectedInputName, bodyInterfaceName]
  have hbound : connectedSourceBound bodyInterfaceName = some (.node seedName outName) := by
    simpa [connectedSourceBound] using hmap
  have hsourceNode : bindIfaceSourceGNode connectedSourceBound
      (renameGNode connectedNamespace connectedBodyNode) = connectedSourceBodyNode := by
    simp only [bindIfaceSourceGNode, renameGNode, connectedBodyNode,
      bindIfaceSourceBinding, renameBinding, renameSrc, bindIfaceSourceSrc,
      List.map_cons, List.map_nil]
    change GNode.mk (connectedNamespace passName) "identity".toList
        [("in".toList, (connectedSourceBound bodyInterfaceName).getD (.iface bodyInterfaceName))] =
      GNode.mk (connectedNamespace passName) "identity".toList
        [("in".toList, .node seedName outName)]
    simp [hbound]
  have hflat : connectedSourcesFlat = [seedNode, connectedSourceBodyNode] := by
    change rewriteCallSiteGraph connectedCallName connectedReplacementName connectedCaller ++
      bindIfaceSourceGraph (graphCallSourceMap connectedInterfaceMap connectedCallNode.ins)
        (renameGraph connectedNamespace connectedBody) = [seedNode, connectedSourceBodyNode]
    rw [show graphCallSourceMap connectedInterfaceMap connectedCallNode.ins =
      connectedSourceBound by rfl]
    simp [rewriteCallSiteGraph, removeCallNode, rewriteCallGNode,
      connectedCaller, connectedCallNode, connectedCallName, connectedReplacementName,
      connectedCallOp, seedNode, seedName, bindIfaceSourceGraph, renameGraph,
      connectedBody, hsourceNode]
  have hrename : renameBindIfaceSourceGNode connectedNamespace connectedSourceBound
      connectedBodyNode = connectedSourceBodyNode := by
    rw [← hsourceNode]
    rfl
  have hseedPass : seedNode.name ≠ connectedNamespace passName := by
    simp [seedNode, connectedNamespace, seedName, passName]
  by_cases hpass : n = passName
  · subst n
    have hbody : findNode connectedBody passName = some connectedBodyNode := by
      simp [findNode, connectedBody, connectedBodyNode]
    rw [hflat, hbody]
    simp only [Option.map_some]
    rw [hrename]
    change [seedNode, connectedSourceBodyNode].find?
      (fun nd => nd.name == connectedNamespace passName) = some connectedSourceBodyNode
    have hseedFalse : (seedNode.name == connectedNamespace passName) = false := by
      cases hb : seedNode.name == connectedNamespace passName with
      | false => rfl
      | true =>
        have heq : seedNode.name = connectedNamespace passName := by
          simpa only [beq_iff_eq] using hb
        exact (hseedPass heq).elim
    have hcopyTrue : (connectedSourceBodyNode.name == connectedNamespace passName) = true := by
      change connectedNamespace passName == connectedNamespace passName
      simp
    simp [hseedFalse, hcopyTrue]
  · have hns : connectedNamespace n ≠ connectedNamespace passName := by
      intro h
      apply hpass
      simpa [connectedNamespace] using h
    have hns' : connectedNamespace passName ≠ connectedNamespace n := Ne.symm hns
    have hseed : connectedNamespace n ≠ seedName := by
      simp [connectedNamespace, seedName]
    have hseed' : seedName ≠ connectedNamespace n := Ne.symm hseed
    have hpass' : passName ≠ n := Ne.symm hpass
    have hbody : findNode connectedBody n = none := by
      simp [findNode, connectedBody, connectedBodyNode, hpass', beq_iff_eq]
    rw [hflat]
    have hcopy : connectedSourceBodyNode.name ≠ connectedNamespace n := by
      change connectedNamespace passName ≠ connectedNamespace n
      exact hns'
    have hseedNode : seedNode.name ≠ connectedNamespace n := by
      change seedName ≠ connectedNamespace n
      exact hseed'
    have hseedFalse : (seedNode.name == connectedNamespace n) = false := by
      cases hb : seedNode.name == connectedNamespace n with
      | false => rfl
      | true =>
        have heq : seedNode.name = connectedNamespace n := by
          simpa only [beq_iff_eq] using hb
        exact (hseedNode heq).elim
    have hcopyFalse : (connectedSourceBodyNode.name == connectedNamespace n) = false := by
      cases hb : connectedSourceBodyNode.name == connectedNamespace n with
      | false => rfl
      | true =>
        have heq : connectedSourceBodyNode.name = connectedNamespace n := by
          simpa only [beq_iff_eq] using hb
        exact (hcopy heq).elim
    have hleft : findNode [seedNode, connectedSourceBodyNode] (connectedNamespace n) = none := by
      change [seedNode, connectedSourceBodyNode].find?
        (fun nd => nd.name == connectedNamespace n) = none
      simp [hseedFalse, hcopyFalse]
    rw [hleft, hbody]
    simp

theorem connectedSourceInterfaceMatches : ∀ args,
    (∃ fuel, evalGraphInputs connectedCallSem connectedCaller connectedCallerIface fuel
      connectedCallNode.ins = some args) →
    ∀ name value,
      DenotesSource testSem connectedSourcesFlat connectedCallerIface
        (bindIfaceSourceSrc connectedSourceBound (.iface name)) value ↔
      mergeIface (graphCallIface connectedCallerIface connectedInterfaceMap args)
        connectedCallerIface name = some value := by
  intro args hargs name value
  rw [← graphCallIface_mergeIface connectedCallerIface connectedInterfaceMap args]
  rw [connectedInterfaceMatches args hargs]
  exact connectedSourceDenotationMatches name value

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


theorem connectedSourceCallFlatteningEquivalent :
    Denotes connectedCallSem connectedCaller connectedCallerIface connectedCallName outName 6 ↔
      Denotes testSem connectedSourcesFlat connectedCallerIface
        (connectedNamespace passName) outName 6 := by
  have houtput : findGraphOutput connectedOutputs outName = some connectedOutput := by
    simp [findGraphOutput, connectedOutputs, connectedOutput, outName]
  exact Denotes_graphCall_flattenCallSources_output_iff testSem connectedCallOp
    connectedCaller connectedCallerIface connectedCallNode connectedCallLookup rfl
    connectedBody connectedInterfaceMap connectedOutputs outName connectedOutput houtput
    passName outName rfl connectedReplacementName connectedNamespace
    connectedSourceFlattenLookup connectedSourceInterfaceMatches
    connectedInputsEvaluable 6

theorem connectedSourceCallMatchesFlattenedBody :
    Denotes testSem connectedSourcesFlat connectedCallerIface
      (connectedNamespace passName) outName 6 :=
  connectedSourceCallFlatteningEquivalent.mp connectedInputCallDenotes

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


theorem connectedSourceCallLeafProof :
    Denotes connectedCallSem connectedCaller connectedCallerIface connectedCallName outName 6 ↔
      Denotes testSem connectedSourcesFlat connectedCallerIface
        (connectedNamespace passName) outName 6 := by
  have houtput : findGraphOutput connectedOutputs outName = some connectedOutput := by
    simp [findGraphOutput, connectedOutputs, connectedOutput, outName]
  apply Denotes_graphCall_flattenCallSources_output_of_leaf_inputs testSem connectedCallOp
    connectedCaller connectedCallerIface connectedCallNode connectedCallLookup rfl
    connectedBody connectedInterfaceMap connectedOutputs outName connectedOutput houtput
    passName outName rfl connectedReplacementName connectedNamespace
    connectedSourceFlattenLookup ?_ connectedInputsEvaluable 6
  intro input node port hinput
  simp [connectedCallNode, connectedInputName, List.lookup] at hinput
  split at hinput
  next =>
    cases hinput
    refine ⟨seedNode, rfl, ?_, ?_, ?_, ?_⟩
    · simp [findNode, connectedCaller, seedNode, seedName]
    · simp [findNode, flattenCallSources, rewriteCallSiteGraph,
        removeCallNode, rewriteCallGNode, connectedCaller, connectedCallNode,
        connectedCallName, seedNode, seedName]
    · simp [seedNode, connectedCallOp]
    · simp [seedNode]
  next => contradiction


def regionMiddleName : Str := "middle".toList
def regionMiddle : GNode Nat :=
  ⟨regionMiddleName, "identity".toList, [("in".toList, .node seedName outName)]⟩
def regionCall : GNode Nat :=
  ⟨connectedCallName, connectedCallOp, [(connectedInputName, .node regionMiddleName outName)]⟩
def regionCaller : List (GNode Nat) := [seedNode, regionMiddle, regionCall]
def regionFlat : List (GNode Nat) :=
  flattenCallSources connectedCallName connectedReplacementName connectedNamespace
    connectedInterfaceMap regionCall.ins regionCaller connectedBody
def upstreamRegion (n : Str) : Prop := n = seedName ∨ n = regionMiddleName

theorem upstreamRegionLookup : ∀ n, upstreamRegion n →
    findNode regionFlat n = findNode regionCaller n := by
  intro n hn
  rcases hn with rfl | rfl <;>
    simp [findNode, regionFlat, flattenCallSources, rewriteCallSiteGraph,
      removeCallNode, rewriteCallGNode, rewriteCallBinding, rewriteCallSrc,
      regionCaller, regionCall, regionMiddle, regionMiddleName, seedNode, seedName,
      connectedCallName, connectedCallOp, connectedInputName, outName]

theorem upstreamRegionClosed : ∀ n, upstreamRegion n → ∀ nd,
    findNode regionFlat n = some nd →
    ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → upstreamRegion dep := by
  intro n hn nd hf p hp dep out hsrc
  rw [upstreamRegionLookup n hn] at hf
  rcases hn with rfl | rfl
  · simp [findNode, regionCaller, seedNode, seedName] at hf
    subst nd
    simp at hp
  · simp [findNode, regionCaller, seedNode, seedName, regionMiddle, regionMiddleName] at hf
    subst nd
    simp at hp
    subst p
    simp only [Src.node.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    exact Or.inl rfl

theorem upstreamRegionSem : ∀ n, upstreamRegion n → ∀ nd,
    findNode regionFlat n = some nd → ∀ args out,
    testSem nd.op args out =
      graphCallSemWithInputs testSem connectedCallOp connectedBody connectedCallerIface
        connectedInterfaceMap connectedOutputs nd.op args out := by
  intro n hn nd hf args out
  rw [upstreamRegionLookup n hn] at hf
  rcases hn with rfl | rfl
  · simp [findNode, regionCaller, seedNode, seedName] at hf
    subst nd
    simp [graphCallSemWithInputs, connectedCallOp]
  · simp [findNode, regionCaller, seedNode, seedName, regionMiddle, regionMiddleName] at hf
    subst nd
    simp [graphCallSemWithInputs, connectedCallOp]

theorem regionBodyLookup : ∀ n,
    findNode regionFlat (connectedNamespace n) =
      (findNode connectedBody n).map
        (renameBindIfaceSourceGNode connectedNamespace
          (graphCallSourceMap connectedInterfaceMap regionCall.ins)) := by
  intro n
  simp [findNode, regionFlat, flattenCallSources, rewriteCallSiteGraph, removeCallNode,
    rewriteCallGNode, rewriteCallBinding, rewriteCallSrc, regionCaller, regionCall,
    regionMiddle, regionMiddleName, seedNode, seedName, connectedCallName,
    connectedReplacementName, connectedCallOp, connectedInputName, connectedBody,
    connectedBodyNode, connectedNamespace, graphCallSourceMap, connectedInterfaceMap,
    bodyInterfaceName, bindIfaceSourceGraph, bindIfaceSourceGNode, bindIfaceSourceBinding,
    bindIfaceSourceSrc, renameGraph, renameGNode, renameBinding, renameSrc,
    renameBindIfaceSourceGNode, renameBindIfaceSourceBinding, renameBindIfaceSourceSrc,
    passName, outName]

theorem upstreamRegionNonCall : ∀ n, upstreamRegion n → ∀ nd,
    findNode regionFlat n = some nd → nd.op ≠ connectedCallOp := by
  intro n hn nd hf
  rw [upstreamRegionLookup n hn] at hf
  rcases hn with rfl | rfl
  · simp [findNode, regionCaller, seedNode, seedName] at hf
    subst nd
    simp [connectedCallOp]
  · simp [findNode, regionCaller, seedNode, seedName, regionMiddle, regionMiddleName] at hf
    subst nd
    simp [connectedCallOp]

theorem upstreamCallInputs : ∃ args, ∃ fuel,
    evalGraphInputs
      (graphCallSemWithInputs testSem connectedCallOp connectedBody connectedCallerIface
        connectedInterfaceMap connectedOutputs)
      regionCaller connectedCallerIface fuel regionCall.ins = some args := by
  exact ⟨[(connectedInputName, 6)], 2, by decide⟩

theorem regionCallFlatteningEquivalent :
    Denotes (graphCallSemWithInputs testSem connectedCallOp connectedBody connectedCallerIface
      connectedInterfaceMap connectedOutputs)
      regionCaller connectedCallerIface connectedCallName outName 6 ↔
    Denotes testSem regionFlat connectedCallerIface (connectedNamespace passName) outName 6 := by
  have hcall : findNode regionCaller regionCall.name = some regionCall := by
    simp [findNode, regionCaller, regionCall, regionMiddle, regionMiddleName, seedNode,
      seedName, connectedCallName]
  have houtput : findGraphOutput connectedOutputs outName = some connectedOutput := by
    simp [findGraphOutput, connectedOutputs, connectedOutput, outName]
  apply Denotes_graphCall_flattenCallSources_output_of_caller_region testSem connectedCallOp
    regionCaller connectedCallerIface regionCall hcall rfl connectedBody connectedInterfaceMap
    connectedOutputs outName connectedOutput houtput passName outName rfl
    connectedReplacementName connectedNamespace regionBodyLookup upstreamRegion ?_
    upstreamRegionLookup upstreamRegionClosed upstreamRegionNonCall upstreamCallInputs 6
  intro input node port hinput
  simp [regionCall, connectedInputName, List.lookup] at hinput
  split at hinput
  next =>
    cases hinput
    exact Or.inr rfl
  next => contradiction

theorem regionCallDenotes :
    Denotes (graphCallSemWithInputs testSem connectedCallOp connectedBody connectedCallerIface
      connectedInterfaceMap connectedOutputs)
      regionCaller connectedCallerIface connectedCallName outName 6 := by
  have hcall : findNode regionCaller regionCall.name = some regionCall := by
    simp [findNode, regionCaller, regionCall, regionMiddle, regionMiddleName, seedNode,
      seedName, connectedCallName]
  apply (Denotes_graphCallSemWithInputs_call_iff testSem connectedCallOp regionCaller
    connectedCallerIface regionCall hcall rfl connectedBody connectedInterfaceMap
    connectedOutputs outName 6).mpr
  exact ⟨[(connectedInputName, 6)], ⟨2, by decide⟩, ⟨1, by decide⟩⟩

theorem regionCallFlattenedDenotes :
    Denotes testSem regionFlat connectedCallerIface (connectedNamespace passName) outName 6 :=
  regionCallFlatteningEquivalent.mp regionCallDenotes

theorem upstreamTwoHopPreserved : ∀ fuel,
    evalNode testSem regionFlat connectedCallerIface fuel regionMiddleName outName =
      evalNode (graphCallSemWithInputs testSem connectedCallOp connectedBody connectedCallerIface
        connectedInterfaceMap connectedOutputs) regionCaller connectedCallerIface
        fuel regionMiddleName outName := by
  intro fuel
  exact evalNode_region_congruent testSem
    (graphCallSemWithInputs testSem connectedCallOp connectedBody connectedCallerIface
      connectedInterfaceMap connectedOutputs)
    regionFlat regionCaller connectedCallerIface upstreamRegion upstreamRegionLookup
    upstreamRegionClosed upstreamRegionSem fuel regionMiddleName (Or.inr rfl) outName

theorem upstreamTwoHopValue :
    evalNode testSem regionFlat connectedCallerIface 2 regionMiddleName outName = some 6 := by
  rw [upstreamTwoHopPreserved]
  decide


/-- A copied body that collides with a retained caller name cannot shadow it. -/
theorem callerWinsBodyCollision :
    findNode (flattenCallSources connectedCallName connectedReplacementName
      (fun _ => seedName) connectedInterfaceMap regionCall.ins regionCaller connectedBody)
      seedName = some seedNode := by
  have hfind : findNode regionCaller seedName = some seedNode := by
    simp [findNode, regionCaller, seedNode, seedName]
  have hne : seedName ≠ connectedCallName := by simp [seedName, connectedCallName]
  simpa [rewriteCallGNode, seedNode] using
    findNode_flattenCallSources_rewritten connectedCallName connectedReplacementName
      (fun _ => seedName) connectedInterfaceMap regionCall.ins regionCaller connectedBody
      seedName seedNode hne hfind

theorem regionCallStructuralEquivalent :
    Denotes (graphCallSemWithInputs testSem connectedCallOp connectedBody connectedCallerIface
      connectedInterfaceMap connectedOutputs)
      regionCaller connectedCallerIface connectedCallName outName 6 ↔
    Denotes testSem regionFlat connectedCallerIface (connectedNamespace passName) outName 6 := by
  have hcall : findNode regionCaller regionCall.name = some regionCall := by
    simp [findNode, regionCaller, regionCall, regionMiddle, regionMiddleName, seedNode,
      seedName, connectedCallName]
  have houtput : findGraphOutput connectedOutputs outName = some connectedOutput := by
    simp [findGraphOutput, connectedOutputs, connectedOutput, outName]
  apply Denotes_graphCall_flattenCallSources_output_of_structural_conditions testSem connectedCallOp
    regionCaller connectedCallerIface regionCall hcall rfl connectedBody connectedInterfaceMap
    connectedOutputs outName connectedOutput houtput passName outName rfl
    connectedReplacementName connectedNamespace ?_ ?_ upstreamRegion ?_ ?_ ?_ ?_ ?_
    upstreamCallInputs 6
  · intro a b h
    exact List.append_cancel_left h
  · intro nd hnd hne n
    simp [regionCaller] at hnd
    rcases hnd with rfl | rfl | rfl
    · simp [seedNode, seedName, connectedNamespace]
    · simp [regionMiddle, regionMiddleName, connectedNamespace]
    · exact (hne rfl).elim
  · intro input node port hinput
    simp [regionCall, connectedInputName, List.lookup] at hinput
    split at hinput
    next => cases hinput; exact Or.inr rfl
    next => contradiction
  · intro n hn
    rcases hn with rfl | rfl
    · exact ⟨seedNode, by simp [findNode, regionCaller, seedNode, seedName]⟩
    · exact ⟨regionMiddle, by simp [findNode, regionCaller, seedNode, seedName,
        regionMiddle, regionMiddleName]⟩
  · intro n hn
    rcases hn with rfl | rfl <;>
      simp [seedName, regionMiddleName, regionCall, connectedCallName]
  · intro n hn nd hcaller p hp dep out hsrc
    exact upstreamRegionClosed n hn nd ((upstreamRegionLookup n hn).trans hcaller)
      p hp dep out hsrc
  · intro n hn nd hcaller
    exact upstreamRegionNonCall n hn nd ((upstreamRegionLookup n hn).trans hcaller)



def litOutName : Str := "lit".toList
def boundOutName : Str := "bound".toList
def fallbackOutName : Str := "fallback".toList
def fallbackIfaceName : Str := "external".toList
def mixedIface : Str → Option Nat := fun n => if n == fallbackIfaceName then some 23 else none
def mixedLit : GOutput Nat := ⟨litOutName, .val 17⟩
def mixedBound : GOutput Nat := ⟨boundOutName, .iface bodyInterfaceName⟩
def mixedFallback : GOutput Nat := ⟨fallbackOutName, .iface fallbackIfaceName⟩
def mixedOutputs : List (GOutput Nat) := [connectedOutput, mixedLit, mixedBound, mixedFallback]
noncomputable def mixedCallSem : Sem Nat :=
  graphCallSemWithInputs testSem connectedCallOp connectedBody mixedIface
    connectedInterfaceMap mixedOutputs

theorem mixedOutputStructural (name : Str) (output : GOutput Nat)
    (houtput : findGraphOutput mixedOutputs name = some output) (value : Nat) :
    Denotes mixedCallSem regionCaller mixedIface connectedCallName name value ↔
      DenotesSource testSem regionFlat mixedIface
        (renameBindIfaceSourceSrc connectedNamespace
          (graphCallSourceMap connectedInterfaceMap regionCall.ins) output.src) value := by
  have hcall : findNode regionCaller regionCall.name = some regionCall := by
    simp [findNode, regionCaller, regionCall, regionMiddle, regionMiddleName, seedNode,
      seedName, connectedCallName]
  apply Denotes_graphCall_flattenCallSources_any_output_of_structural_conditions
    testSem connectedCallOp regionCaller mixedIface regionCall hcall rfl connectedBody
    connectedInterfaceMap mixedOutputs name output houtput connectedReplacementName
    connectedNamespace ?_ ?_ upstreamRegion ?_ ?_ ?_ ?_ ?_ ?_ value
  · intro a b h; exact List.append_cancel_left h
  · intro nd hnd hne n
    simp [regionCaller] at hnd
    rcases hnd with rfl | rfl | rfl
    · simp [seedNode, seedName, connectedNamespace]
    · simp [regionMiddle, regionMiddleName, connectedNamespace]
    · exact (hne rfl).elim
  · intro input node port hinput
    simp [regionCall, connectedInputName, List.lookup] at hinput
    split at hinput
    next => cases hinput; exact Or.inr rfl
    next => contradiction
  · intro n hn
    rcases hn with rfl | rfl
    · exact ⟨seedNode, by simp [findNode, regionCaller, seedNode, seedName]⟩
    · exact ⟨regionMiddle, by simp [findNode, regionCaller, seedNode, seedName,
        regionMiddle, regionMiddleName]⟩
  · intro n hn
    rcases hn with rfl | rfl <;>
      simp [seedName, regionMiddleName, regionCall, connectedCallName]
  · intro n hn nd hcaller p hp dep out hsrc
    exact upstreamRegionClosed n hn nd ((upstreamRegionLookup n hn).trans hcaller)
      p hp dep out hsrc
  · intro n hn nd hcaller
    exact upstreamRegionNonCall n hn nd ((upstreamRegionLookup n hn).trans hcaller)
  · exact ⟨[(connectedInputName, 6)], 2, by decide⟩

theorem mixedLiteralOutput : Denotes mixedCallSem regionCaller mixedIface
    connectedCallName litOutName 17 := by
  apply (mixedOutputStructural litOutName mixedLit (by simp [findGraphOutput, mixedOutputs, mixedLit, mixedBound, mixedFallback,
      connectedOutput, litOutName, boundOutName, fallbackOutName, outName]) 17).mpr
  exact ⟨0, by decide⟩

theorem mixedBoundInterfaceOutput : Denotes mixedCallSem regionCaller mixedIface
    connectedCallName boundOutName 6 := by
  apply (mixedOutputStructural boundOutName mixedBound (by simp [findGraphOutput, mixedOutputs, mixedLit, mixedBound, mixedFallback,
      connectedOutput, litOutName, boundOutName, fallbackOutName, outName]) 6).mpr
  exact ⟨2, by decide⟩

theorem mixedFallbackInterfaceOutput : Denotes mixedCallSem regionCaller mixedIface
    connectedCallName fallbackOutName 23 := by
  apply (mixedOutputStructural fallbackOutName mixedFallback (by simp [findGraphOutput, mixedOutputs, mixedLit, mixedBound, mixedFallback,
      connectedOutput, litOutName, boundOutName, fallbackOutName, outName]) 23).mpr
  exact ⟨0, by decide⟩

theorem mixedNodeOutput : Denotes mixedCallSem regionCaller mixedIface
    connectedCallName outName 6 := by
  apply (mixedOutputStructural outName connectedOutput (by simp [findGraphOutput, mixedOutputs, mixedLit, mixedBound, mixedFallback,
      connectedOutput, litOutName, boundOutName, fallbackOutName, outName]) 6).mpr
  exact ⟨3, by decide⟩
theorem mixedMissingOutput (value : Nat) :
    ¬ Denotes mixedCallSem regionCaller mixedIface connectedCallName "missing".toList value := by
  have hcall : findNode regionCaller regionCall.name = some regionCall := by
    simp [findNode, regionCaller, regionCall, regionMiddle, regionMiddleName, seedNode,
      seedName, connectedCallName]
  apply graphCall_missing_output_undefined testSem connectedCallOp regionCaller mixedIface
    regionCall hcall rfl connectedBody connectedInterfaceMap mixedOutputs "missing".toList ?_ value
  simp [findGraphOutput, mixedOutputs, mixedLit, mixedBound, mixedFallback, connectedOutput,
    litOutName, boundOutName, fallbackOutName, outName]



def portSinkName : Str := "port_sink".toList
def missingSinkName : Str := "missing_sink".toList
def absentPortName : Str := "missing".toList
def sentinelName : Str := "__absent__".toList
def portSink : GNode Nat :=
  ⟨portSinkName, "add".toList,
    [("a".toList, .node connectedCallName outName),
     ("b".toList, .node connectedCallName litOutName),
     ("c".toList, .node connectedCallName boundOutName),
     ("d".toList, .node connectedCallName fallbackOutName)]⟩
def missingSink : GNode Nat :=
  ⟨missingSinkName, "identity".toList, [("in".toList, .node connectedCallName absentPortName)]⟩
def portCaller : List (GNode Nat) := [seedNode, regionMiddle, regionCall, portSink, missingSink]
def portsFlat : List (GNode Nat) :=
  flattenCallPorts connectedCallName connectedNamespace connectedInterfaceMap regionCall.ins
    mixedOutputs sentinelName portCaller connectedBody

theorem portCallLookup : findNode portCaller regionCall.name = some regionCall := by
  simp [findNode, portCaller, regionCall, regionMiddle, regionMiddleName, seedNode,
    seedName, connectedCallName]

theorem portNamesFresh : ∀ nd ∈ portCaller, nd.name ≠ regionCall.name → ∀ n,
    nd.name ≠ connectedNamespace n := by
  intro nd hnd hne n
  simp [portCaller] at hnd
  rcases hnd with rfl | rfl | rfl | rfl | rfl
  · simp [seedNode, seedName, connectedNamespace]
  · simp [regionMiddle, regionMiddleName, connectedNamespace]
  · exact (hne rfl).elim
  · simp [portSink, portSinkName, connectedNamespace]
  · simp [missingSink, missingSinkName, connectedNamespace]

theorem portCallerMissing : ∀ nd ∈ portCaller, nd.name ≠ regionCall.name →
    nd.name ≠ sentinelName := by
  intro nd hnd hne
  simp [portCaller] at hnd
  rcases hnd with rfl | rfl | rfl | rfl | rfl <;>
    simp [seedNode, seedName, regionMiddle, regionMiddleName, regionCall,
      connectedCallName, portSink, portSinkName, missingSink, missingSinkName, sentinelName]

theorem portBodyMissing : ∀ nd ∈ connectedBody, connectedNamespace nd.name ≠ sentinelName := by
  intro nd hnd
  simp [connectedBody] at hnd
  subst nd
  simp [connectedBodyNode, connectedNamespace, passName, sentinelName]

theorem portRegionDecl : ∀ n, upstreamRegion n → ∃ nd, findNode portCaller n = some nd := by
  intro n hn
  rcases hn with rfl | rfl
  · exact ⟨seedNode, by simp [findNode, portCaller, seedNode, seedName]⟩
  · exact ⟨regionMiddle, by simp [findNode, portCaller, seedNode, seedName,
      regionMiddle, regionMiddleName]⟩

theorem portRegionClosed : ∀ n, upstreamRegion n → ∀ nd,
    findNode portCaller n = some nd → ∀ p ∈ nd.ins, ∀ dep out,
      p.2 = .node dep out → upstreamRegion dep := by
  intro n hn nd hfind p hp dep out hsrc
  rcases hn with rfl | rfl
  · simp [findNode, portCaller, seedNode, seedName] at hfind
    subst nd
    simp at hp
  · simp [findNode, portCaller, seedNode, seedName, regionMiddle, regionMiddleName] at hfind
    subst nd
    simp at hp
    subst p
    simp only [Src.node.injEq] at hsrc
    rcases hsrc with ⟨rfl, rfl⟩
    exact Or.inl rfl

theorem portRegionNonCall : ∀ n, upstreamRegion n → ∀ nd,
    findNode portCaller n = some nd → nd.op ≠ connectedCallOp := by
  intro n hn nd hfind
  rcases hn with rfl | rfl
  · simp [findNode, portCaller, seedNode, seedName] at hfind
    subst nd
    simp [connectedCallOp]
  · simp [findNode, portCaller, seedNode, seedName, regionMiddle, regionMiddleName] at hfind
    subst nd
    simp [connectedCallOp]

theorem portCallerClosed : ∀ nd ∈ portCaller, ∀ p ∈ nd.ins,
    match p.2 with
    | .node m _ => m = regionCall.name ∨ ∃ md, findNode portCaller m = some md
    | _ => True := by
  intro nd hnd p hp
  simp [portCaller] at hnd
  rcases hnd with rfl | rfl | rfl | rfl | rfl
  · simp [seedNode] at hp
  · simp [regionMiddle] at hp
    subst p
    right
    exact ⟨seedNode, by simp [findNode, portCaller, seedNode, seedName]⟩
  · simp [regionCall] at hp
    subst p
    right
    exact ⟨regionMiddle, by simp [findNode, portCaller, seedNode, seedName,
      regionMiddle, regionMiddleName]⟩
  · simp [portSink] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [regionCall]
  · simp [missingSink] at hp
    subst p
    simp [regionCall]

theorem portCallerNonCall : ∀ n nd, n ≠ regionCall.name →
    findNode portCaller n = some nd → nd.op ≠ connectedCallOp := by
  intro n nd hne hfind
  have hname : nd.name = n := by
    have h := List.find?_some hfind
    exact beq_iff_eq.mp h
  have hmem : nd ∈ portCaller := List.mem_of_find?_eq_some hfind
  simp [portCaller] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · simp [seedNode, connectedCallOp]
  · simp [regionMiddle, connectedCallOp]
  · exact (hne hname.symm).elim
  · simp [portSink, connectedCallOp]
  · simp [missingSink, connectedCallOp]

theorem portInputs : ∃ args, ∃ fuel,
    evalGraphInputs mixedCallSem portCaller mixedIface fuel regionCall.ins = some args := by
  exact ⟨[(connectedInputName, 6)], 2, by decide⟩

theorem portCallerEquiv (node out : Str) (value : Nat) (hne : node ≠ regionCall.name)
    (nd : GNode Nat) (hnode : findNode portCaller node = some nd) :
    Denotes mixedCallSem portCaller mixedIface node out value ↔
      Denotes testSem portsFlat mixedIface node out value := by
  apply Denotes_flattenCallPorts_caller_equiv_of_fresh_names testSem connectedCallOp
    portCaller mixedIface regionCall portCallLookup rfl connectedBody connectedInterfaceMap
    mixedOutputs connectedNamespace ?_ portNamesFresh sentinelName portCallerMissing portBodyMissing
    upstreamRegion ?_ portRegionDecl ?_ portRegionClosed portRegionNonCall portInputs
    ?_ portCallerNonCall node out value hne nd hnode
  · intro a b h; exact List.append_cancel_left h
  · intro input node port hinput
    simp [regionCall, connectedInputName, List.lookup] at hinput
    split at hinput
    next => cases hinput; exact Or.inr rfl
    next => contradiction
  · intro n hn
    rcases hn with rfl | rfl <;>
      simp [seedName, regionMiddleName, regionCall, connectedCallName]
  · intro nd hnd p hp
    cases hs : p.2 <;> simpa [hs] using portCallerClosed nd hnd p hp

theorem portSinkEquiv (value : Nat) :
    Denotes mixedCallSem portCaller mixedIface portSinkName outName value ↔
      Denotes testSem portsFlat mixedIface portSinkName outName value := by
  have hsink : findNode portCaller portSinkName = some portSink := by
    simp [findNode, portCaller, seedNode, seedName, regionMiddle, regionMiddleName,
      regionCall, connectedCallName, portSink, portSinkName]
  have hne : portSinkName ≠ regionCall.name := by simp [portSinkName, regionCall, connectedCallName]
  exact portCallerEquiv portSinkName outName value hne portSink hsink

theorem missingSinkEquiv (value : Nat) :
    Denotes mixedCallSem portCaller mixedIface missingSinkName outName value ↔
      Denotes testSem portsFlat mixedIface missingSinkName outName value := by
  have hsink : findNode portCaller missingSinkName = some missingSink := by
    simp [findNode, portCaller, seedNode, seedName, regionMiddle, regionMiddleName,
      regionCall, connectedCallName, portSink, portSinkName, missingSink, missingSinkName]
  have hne : missingSinkName ≠ regionCall.name := by simp [missingSinkName, regionCall, connectedCallName]
  exact portCallerEquiv missingSinkName outName value hne missingSink hsink

theorem portSentinelAbsent : findNode portsFlat sentinelName = none := by
  exact flattenCallPorts_missing_fresh connectedCallName connectedNamespace connectedInterfaceMap
    regionCall.ins mixedOutputs sentinelName portCaller connectedBody portCallerMissing portBodyMissing

theorem missingSinkFlatUndefined (value : Nat) :
    ¬ Denotes testSem portsFlat mixedIface missingSinkName outName value := by
  have hsink : findNode portCaller missingSinkName = some missingSink := by
    simp [findNode, portCaller, seedNode, seedName, regionMiddle, regionMiddleName,
      regionCall, connectedCallName, portSink, portSinkName, missingSink, missingSinkName]
  have hne : missingSinkName ≠ connectedCallName := by simp [missingSinkName, connectedCallName]
  have htarget := findNode_flattenCallPorts_rewritten connectedCallName connectedNamespace
    connectedInterfaceMap regionCall.ins mixedOutputs sentinelName portCaller connectedBody
    missingSinkName missingSink hne hsink
  change findNode portsFlat missingSinkName = some (rewriteCallPortGNode connectedCallName
    (graphCallOutputRoute mixedOutputs connectedNamespace (graphCallSourceMap connectedInterfaceMap regionCall.ins)
      sentinelName) missingSink) at htarget
  have hsentinel : ∀ fuel, evalNode testSem portsFlat mixedIface fuel sentinelName absentPortName = none := by
    intro fuel
    cases fuel <;> simp [evalNode, portSentinelAbsent]
  simp only [absentPortName] at hsentinel
  rintro ⟨fuel, h⟩
  cases fuel with
  | zero => simp [evalNode] at h
  | succ fuel =>
    simp only [evalNode, htarget] at h
    simp [rewriteCallPortGNode, rewriteCallPortBinding, rewriteCallPortSrc,
      graphCallOutputRoute, findGraphOutput, missingSink, mixedOutputs, connectedOutput,
      mixedLit, mixedBound, mixedFallback, absentPortName, outName, litOutName,
      boundOutName, fallbackOutName, allSome] at h
    have hs := hsentinel fuel
    change evalNode testSem portsFlat mixedIface fuel sentinelName ['m', 'i', 's', 's', 'i', 'n', 'g'] = none at hs
    rw [hs] at h
    simp at h

theorem missingSinkOriginalUndefined (value : Nat) :
    ¬ Denotes mixedCallSem portCaller mixedIface missingSinkName outName value := by
  intro h
  exact missingSinkFlatUndefined value ((missingSinkEquiv value).mp h)

theorem portSinkFlattened52 : Denotes testSem portsFlat mixedIface portSinkName outName 52 := by
  exact ⟨4, by decide⟩

theorem portSinkOriginal52 : Denotes mixedCallSem portCaller mixedIface portSinkName outName 52 :=
  (portSinkEquiv 52).mpr portSinkFlattened52



def directOutputs : List (GOutput Nat) :=
  [⟨"direct".toList, .node connectedCallName litOutName⟩,
   ⟨"missing".toList, .node connectedCallName absentPortName⟩,
   ⟨"downstream".toList, .node portSinkName outName⟩]

def directFlatOutputs : List (GOutput Nat) :=
  rewriteCallPortOutputs connectedCallName
    (graphCallOutputRoute mixedOutputs connectedNamespace
      (graphCallSourceMap connectedInterfaceMap regionCall.ins) sentinelName) directOutputs

theorem directOutputsEquiv (name : Str) (value : Nat) :
    DenotesGraphOutput mixedCallSem portCaller mixedIface directOutputs name value ↔
    DenotesGraphOutput testSem portsFlat mixedIface directFlatOutputs name value := by
  apply DenotesGraphOutput_flattenCallPorts_equiv_of_fresh_names testSem connectedCallOp
    portCaller mixedIface regionCall portCallLookup rfl connectedBody connectedInterfaceMap
    mixedOutputs connectedNamespace ?_ portNamesFresh sentinelName portCallerMissing portBodyMissing
    upstreamRegion ?_ portRegionDecl ?_ portRegionClosed portRegionNonCall portInputs
    ?_ portCallerNonCall directOutputs name ?_ value
  · intro a b h; exact List.append_cancel_left h
  · intro input node port hinput
    simp [regionCall, connectedInputName, List.lookup] at hinput
    split at hinput
    next => cases hinput; exact Or.inr rfl
    next => contradiction
  · intro n hn
    rcases hn with rfl | rfl <;> simp [seedName, regionMiddleName, regionCall, connectedCallName]
  · intro nd hnd p hp
    cases hs : p.2 <;> simpa [hs] using portCallerClosed nd hnd p hp
  · intro output hfind n port hsrc hne
    have hm : output ∈ directOutputs := List.mem_of_find?_eq_some hfind
    simp [directOutputs] at hm
    rcases hm with rfl | rfl | rfl
    · simp only [Src.node.injEq] at hsrc
      rcases hsrc with ⟨rfl, rfl⟩
      exact (hne rfl).elim
    · simp only [Src.node.injEq] at hsrc
      rcases hsrc with ⟨rfl, rfl⟩
      exact (hne rfl).elim
    · simp only [Src.node.injEq] at hsrc
      rcases hsrc with ⟨rfl, rfl⟩
      exact ⟨portSink, by simp [findNode, portCaller, seedNode, seedName, regionMiddle,
        regionMiddleName, regionCall, connectedCallName, portSink, portSinkName]⟩

theorem directOutputFlat17 :
    DenotesGraphOutput testSem portsFlat mixedIface directFlatOutputs "direct".toList 17 := by
  exact ⟨1, by decide⟩

theorem directOutputOriginal17 :
    DenotesGraphOutput mixedCallSem portCaller mixedIface directOutputs "direct".toList 17 :=
  (directOutputsEquiv "direct".toList 17).mpr directOutputFlat17

theorem directMissingFlatUndefined (value : Nat) :
    ¬ DenotesGraphOutput testSem portsFlat mixedIface directFlatOutputs "missing".toList value := by
  intro ⟨fuel, h⟩
  have hs : evalNode testSem portsFlat mixedIface fuel sentinelName absentPortName = none := by
    cases fuel <;> simp [evalNode, portSentinelAbsent]
  simp [evalGraphOutput, findGraphOutput, directFlatOutputs, rewriteCallPortOutputs,
    rewriteCallPortOutput, directOutputs, rewriteCallPortSrc, graphCallOutputRoute, mixedOutputs,
    connectedOutput, mixedLit, mixedBound, mixedFallback, outName, litOutName, boundOutName,
    fallbackOutName, absentPortName] at h
  simp only [evalSource] at h
  change evalNode testSem portsFlat mixedIface fuel sentinelName ['m', 'i', 's', 's', 'i', 'n', 'g'] = none at hs
  rw [hs] at h
  contradiction

theorem directMissingOriginalUndefined (value : Nat) :
    ¬ DenotesGraphOutput mixedCallSem portCaller mixedIface directOutputs "missing".toList value := by
  intro h
  exact directMissingFlatUndefined value ((directOutputsEquiv "missing".toList value).mp h)

def rankedTestSem : Sem Nat := fun op args out => some ((testSem op args out).getD 0)
def portRank (n : Str) : Nat :=
  if n == seedName then 0 else if n == regionMiddleName then 1 else
  if n == connectedCallName then 2 else 3

theorem portCallerWellRanked : WellRanked portCaller mixedIface portRank := by
  intro nd hnd p hp
  simp [portCaller] at hnd
  rcases hnd with rfl | rfl | rfl | rfl | rfl <;>
    simp [seedNode, regionMiddle, regionCall, portSink, missingSink] at hp
  all_goals
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp [findNode, portCaller, seedNode, seedName, regionMiddle, regionMiddleName,
        regionCall, connectedCallName, connectedInputName, portSink, portSinkName,
        missingSink, missingSinkName, outName, litOutName, boundOutName, fallbackOutName,
        absentPortName, portRank]

theorem rankedInputsAutomaticallyExist : ∃ args, ∃ fuel, evalGraphInputs
    (graphCallSemWithInputs rankedTestSem connectedCallOp connectedBody mixedIface
      connectedInterfaceMap mixedOutputs) portCaller mixedIface fuel regionCall.ins = some args := by
  apply graphCall_inputs_total_of_wellRanked rankedTestSem connectedCallOp portCaller mixedIface
    regionCall portCallLookup connectedBody connectedInterfaceMap mixedOutputs
    portRank portCallerWellRanked ?_ portCallerNonCall
  intro op args out
  exact ⟨_, rfl⟩


noncomputable def rankedCallSem : Sem Nat :=
  graphCallSemWithInputs rankedTestSem connectedCallOp connectedBody mixedIface
    connectedInterfaceMap mixedOutputs

theorem rankedDirectOutputsEquiv (name : Str) (value : Nat) :
    DenotesGraphOutput rankedCallSem portCaller mixedIface directOutputs name value ↔
    DenotesGraphOutput rankedTestSem portsFlat mixedIface directFlatOutputs name value := by
  apply DenotesGraphOutput_flattenCallPorts_equiv_of_wellRanked rankedTestSem connectedCallOp
    portCaller mixedIface regionCall portCallLookup rfl connectedBody connectedInterfaceMap
    mixedOutputs connectedNamespace ?_ portNamesFresh sentinelName portCallerMissing portBodyMissing
    portRank portCallerWellRanked ?_ portCallerNonCall directOutputs name ?_ value
  · intro a b h; exact List.append_cancel_left h
  · intro op args out; exact ⟨_, rfl⟩
  · intro output hfind n port hsrc hne
    have hm : output ∈ directOutputs := List.mem_of_find?_eq_some hfind
    simp [directOutputs] at hm
    rcases hm with rfl | rfl | rfl
    · simp only [Src.node.injEq] at hsrc
      rcases hsrc with ⟨rfl, rfl⟩
      exact (hne rfl).elim
    · simp only [Src.node.injEq] at hsrc
      rcases hsrc with ⟨rfl, rfl⟩
      exact (hne rfl).elim
    · simp only [Src.node.injEq] at hsrc
      rcases hsrc with ⟨rfl, rfl⟩
      exact ⟨portSink, by simp [findNode, portCaller, seedNode, seedName, regionMiddle,
        regionMiddleName, regionCall, connectedCallName, portSink, portSinkName]⟩

theorem rankedOutputValue17 :
    DenotesGraphOutput rankedCallSem portCaller mixedIface directOutputs "direct".toList 17 := by
  apply (rankedDirectOutputsEquiv "direct".toList 17).mpr
  exact ⟨1, by decide⟩

theorem rankedDownstreamOutput52 :
    DenotesGraphOutput rankedCallSem portCaller mixedIface directOutputs "downstream".toList 52 := by
  apply (rankedDirectOutputsEquiv "downstream".toList 52).mpr
  exact ⟨4, by decide⟩

-- Partial outside the operations in the call's upstream rank region.
def partialUpstreamSem : Sem Nat := fun op args out =>
  if op == "identity".toList then some ((args.lookup "in".toList).getD 0)
  else if op == "add".toList && args.isEmpty then none
  else testSem op args out

-- Even the downstream sink's operation is partial for some arguments.
theorem partialUpstreamSem_not_total :
    partialUpstreamSem portSink.op [] outName = none := by decide

theorem upstreamOperationsTotal : ∀ nd ∈ portCaller, portRank nd.name < portRank regionCall.name →
    ∀ args out, ∃ v, partialUpstreamSem nd.op args out = some v := by
  intro nd hnd hlt args out
  simp [portCaller] at hnd
  rcases hnd with rfl | rfl | rfl | rfl | rfl
  · exact ⟨6, by simp [partialUpstreamSem, seedNode, testSem]⟩
  · exact ⟨(args.lookup "in".toList).getD 0, by simp [partialUpstreamSem, regionMiddle]⟩
  · simp at hlt
  · simp [portRank, regionCall, connectedCallName, seedName, regionMiddleName,
      portSink, portSinkName] at hlt
  · simp [portRank, regionCall, connectedCallName, seedName, regionMiddleName,
      missingSink, missingSinkName] at hlt

theorem partialRankedInputsExist : ∃ args, ∃ fuel, evalGraphInputs
    (graphCallSemWithInputs partialUpstreamSem connectedCallOp connectedBody mixedIface
      connectedInterfaceMap mixedOutputs) portCaller mixedIface fuel regionCall.ins = some args := by
  exact graphCall_inputs_total_of_local_sem partialUpstreamSem connectedCallOp portCaller mixedIface
    regionCall portCallLookup connectedBody connectedInterfaceMap mixedOutputs
    portRank portCallerWellRanked upstreamOperationsTotal portCallerNonCall

theorem partialDirectOutputsEquiv (name : Str) (value : Nat) :
    DenotesGraphOutput (graphCallSemWithInputs partialUpstreamSem connectedCallOp connectedBody mixedIface connectedInterfaceMap mixedOutputs) portCaller mixedIface directOutputs name value ↔
    DenotesGraphOutput partialUpstreamSem portsFlat mixedIface directFlatOutputs name value := by
  apply DenotesGraphOutput_flattenCallPorts_equiv_of_local_sem partialUpstreamSem connectedCallOp
    portCaller mixedIface regionCall portCallLookup rfl connectedBody connectedInterfaceMap
    mixedOutputs connectedNamespace ?_ portNamesFresh sentinelName portCallerMissing portBodyMissing
    portRank portCallerWellRanked upstreamOperationsTotal portCallerNonCall directOutputs name ?_ value
  · intro a b h; exact List.append_cancel_left h
  · intro output hfind n port hsrc hne
    have hm : output ∈ directOutputs := List.mem_of_find?_eq_some hfind
    simp [directOutputs] at hm
    rcases hm with rfl | rfl | rfl
    · simp only [Src.node.injEq] at hsrc
      rcases hsrc with ⟨rfl, rfl⟩
      exact (hne rfl).elim
    · simp only [Src.node.injEq] at hsrc
      rcases hsrc with ⟨rfl, rfl⟩
      exact (hne rfl).elim
    · simp only [Src.node.injEq] at hsrc
      rcases hsrc with ⟨rfl, rfl⟩
      exact ⟨portSink, by simp [findNode, portCaller, seedNode, seedName, regionMiddle,
        regionMiddleName, regionCall, connectedCallName, portSink, portSinkName]⟩


theorem partialDownstreamOutput52 :
    DenotesGraphOutput (graphCallSemWithInputs partialUpstreamSem connectedCallOp connectedBody mixedIface
      connectedInterfaceMap mixedOutputs) portCaller mixedIface directOutputs "downstream".toList 52 := by
  apply (partialDirectOutputsEquiv "downstream".toList 52).mpr
  exact ⟨4, by decide⟩

end GraphFlattenRegression
