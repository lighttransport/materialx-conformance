import MtlxSpec.Graph

/-!
# Flattening repeated instances of a graph-call operation

SPEC: MaterialX.Specification.md L110, L629-658, L1157-1224
This proof retains the operation semantics for other call sites. Its body
nonrecursion, dependency, namespace and input-success conditions are explicit.
-/
namespace MtlxSpec
variable {V : Type}

theorem graphOutputValue_sem_on_graph (sem₁ sem₂ : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (outputs : List (GOutput V))
    (hsem : ∀ n nd, findNode g n = some nd → ∀ args out, sem₁ nd.op args out = sem₂ nd.op args out)
    (name : Str) : graphOutputValue sem₁ g iface outputs name = graphOutputValue sem₂ g iface outputs name := by
  have hn : ∀ fuel n out, evalNode sem₁ g iface fuel n out = evalNode sem₂ g iface fuel n out := by
    intro fuel n out
    apply evalNode_region_congruent sem₁ sem₂ g g iface (fun _ => True)
      (by intros; rfl) (by intros; trivial) ?_ fuel n trivial out
    intro n _ nd hf args out
    exact hsem n nd hf args out
  have heval : ∀ fuel, evalGraphOutput sem₁ g iface outputs fuel name =
      evalGraphOutput sem₂ g iface outputs fuel name := by
    intro fuel
    unfold evalGraphOutput
    cases findGraphOutput outputs name with
    | none => rfl
    | some output =>
      cases hs : output.src with
      | val v => simp [evalSource, hs]
      | iface i => simp [evalSource, hs]
      | node n out => simpa [evalSource, hs] using hn fuel n out
  have hden : ∀ value, DenotesGraphOutput sem₁ g iface outputs name value ↔
      DenotesGraphOutput sem₂ g iface outputs name value := by
    intro value
    simp only [DenotesGraphOutput]
    constructor <;> rintro ⟨fuel, hv⟩
    · exact ⟨fuel, (heval fuel).symm.trans hv⟩
    · exact ⟨fuel, (heval fuel).trans hv⟩
  cases h₁ : graphOutputValue sem₁ g iface outputs name with
  | none =>
    cases h₂ : graphOutputValue sem₂ g iface outputs name with
    | none => rfl
    | some v =>
      have hv := (graphOutputValue_spec sem₂ g iface outputs name v).mp h₂
      have hv' := (graphOutputValue_spec sem₁ g iface outputs name v).mpr ((hden v).mpr hv)
      rw [h₁] at hv'
      cases hv'
  | some v =>
    have hv := (graphOutputValue_spec sem₁ g iface outputs name v).mp h₁
    have hv' := (graphOutputValue_spec sem₂ g iface outputs name v).mpr ((hden v).mp hv)
    rw [hv']


/-- Wrapping the same call implementation twice does not change semantics if
its body does not itself invoke the same operation. -/
theorem graphCallSemWithInputs_idempotent_on_body (sem : Sem V) (callOp : Str)
    (body : List (GNode V)) (iface : Str → Option V)
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (hbody : ∀ n nd, findNode body n = some nd → nd.op ≠ callOp)
    (op : Str) (args : List (Str × V)) (out : Str) :
    graphCallSemWithInputs (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      callOp body iface interfaceMap outputs op args out =
    graphCallSemWithInputs sem callOp body iface interfaceMap outputs op args out := by
  by_cases h : op = callOp
  · subst op
    simp only [graphCallSemWithInputs, beq_self_eq_true, ↓reduceIte]
    apply graphOutputValue_sem_on_graph
    intro n nd hf vals port
    simp [graphCallSemWithInputs, hbody n nd hf]
  · simp [graphCallSemWithInputs, h]


/-- If an implementation body does not recursively call itself, one call
can be flattened while retaining the same call semantics for other nodes. -/
theorem graphCall_flattenCallPorts_route_contract_same_op
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (hbodyNonCall : ∀ n nd, findNode body n = some nd → nd.op ≠ callOp)
    (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (missing : Str)
    (hmissing : findNode (flattenCallPorts callNode.name f interfaceMap callNode.ins
      outputs missing caller body) missing = none)
    (region : Str → Prop)
    (hroots : ∀ input node port, callNode.ins.lookup input = some (.node node port) → region node)
    (hdecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
    (hexclude : ∀ n, region n → n ≠ callNode.name)
    (hclosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args) :
    ∀ out value,
      Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
          caller callerIface callNode.name out value ↔
      DenotesSource (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body) callerIface
        (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing out) value := by
  let target := flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body
  let cs := graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs
  have hidem : graphCallSemWithInputs cs callOp body callerIface interfaceMap outputs = cs := by
    funext op args out
    exact graphCallSemWithInputs_idempotent_on_body sem callOp body callerIface interfaceMap outputs
      hbodyNonCall op args out
  have hregion : ∀ n, region n → findNode target n = findNode caller n :=
    flattenCallPorts_region_lookup callNode.name f interfaceMap callNode.ins outputs missing
      caller body region hdecl hexclude hclosed
  have hpreserve : ∀ input src, callNode.ins.lookup input = some src → ∀ v,
      DenotesSource cs target callerIface src v ↔ DenotesSource cs caller callerIface src v := by
    intro input src hinput v
    cases src with
    | val x => simp [DenotesSource, evalSource]
    | iface x => simp [DenotesSource, evalSource]
    | node n port =>
      apply DenotesSource_node_region_congruent cs cs target caller callerIface region
        hregion ?_ ?_ n (hroots input n port hinput) port v
      · intro name hn nd hflat p hp dep out hs
        have hc : findNode caller name = some nd := by rw [← hregion name hn]; exact hflat
        exact hclosed name hn nd hc p hp dep out hs
      · intros; rfl
  have hsource : ∀ args,
      (∃ fuel, evalGraphInputs (graphCallSemWithInputs cs callOp body callerIface interfaceMap outputs)
        caller callerIface fuel callNode.ins = some args) →
      ∀ name value,
        DenotesSource cs target callerIface
          (bindIfaceSourceSrc (graphCallSourceMap interfaceMap callNode.ins) (.iface name)) value ↔
        mergeIface (graphCallIface callerIface interfaceMap args) callerIface name = some value := by
    intro args hargs name v
    obtain ⟨fuel, hargs⟩ := hargs
    rw [hidem] at hargs
    exact graphCall_source_correspondence_of_input_preservation cs cs caller target
      callerIface interfaceMap callNode.ins args fuel hargs hpreserve name v
  have hbody := findNode_flattenCallPorts_body_fresh callNode.name f hinj interfaceMap
    callNode.ins outputs missing caller body hfresh
  have hinputs' : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs cs callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args := by
    rw [hidem]
    exact hinputs
  intro out value
  cases hout : findGraphOutput outputs out with
  | none =>
    have hc := graphCall_missing_output_undefined cs callOp caller callerIface callNode hfind hop
      body interfaceMap outputs out hout value
    rw [hidem] at hc
    have ht := DenotesSource_missing_node_false cs target callerIface missing out hmissing value
    simpa [graphCallOutputRoute, hout] using (Iff.intro (fun h => (hc h).elim) (fun h => (ht h).elim))
  | some output =>
    have hc := Denotes_graphCall_output_into_target_iff cs callOp caller callerIface
      callNode hfind hop body interfaceMap outputs out output hout target f hbody hsource hinputs' value
    rw [hidem] at hc
    simpa [graphCallOutputRoute, hout] using hc


/-- Flatten one call while preserving the call semantics needed by any other
nodes with the same operation. -/
theorem DenotesGraphOutput_flattenCallPorts_same_op
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (hbodyNonCall : ∀ n nd, findNode body n = some nd → nd.op ≠ callOp)
    (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (missing : Str)
    (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
    (region : Str → Prop)
    (hroots : ∀ input node port, callNode.ins.lookup input = some (.node node port) → region node)
    (hdecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
    (hexclude : ∀ n, region n → n ≠ callNode.name)
    (hclosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (hcallerClosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = callNode.name ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (callerOutputs : List (GOutput V)) (outputName : Str)
    (houtputDecl : ∀ output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
      output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd)
    (value : V) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface callerOutputs outputName value ↔
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body)
      callerIface (rewriteCallPortOutputs callNode.name
        (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs)
      outputName value := by
  let cs := graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs
  let target := flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body
  let route := graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing
  have hmissing : findNode target missing = none :=
    flattenCallPorts_missing_fresh callNode.name f interfaceMap callNode.ins outputs missing
      caller body hcallerMissing hbodyMissing
  have hcontract : ∀ out v, Denotes cs caller callerIface callNode.name out v ↔
      DenotesSource cs target callerIface (route out) v :=
    graphCall_flattenCallPorts_route_contract_same_op sem callOp caller callerIface callNode
      hfind hop body interfaceMap outputs hbodyNonCall f hinj hfresh missing hmissing region hroots
      hdecl hexclude hclosed hinputs
  apply DenotesGraphOutput_callPort_rewrite_equiv cs cs caller target callerIface callNode.name route
    ?_ hcontract callerOutputs outputName houtputDecl value
  intro n out v hne ⟨nd, hnd⟩
  apply Denotes_callPort_rewrite_equiv cs cs caller target callerIface callNode.name route
    ?_ ?_ hcallerClosed hcontract n out v hne nd hnd
  · intro name decl hnot hf
    exact findNode_flattenCallPorts_rewritten callNode.name f interfaceMap callNode.ins
      outputs missing caller body name decl hnot hf
  · intros; rfl


/-- Once no node uses a call operation, its semantic wrapper can be removed. -/
theorem DenotesGraphOutput_drop_unused_call_semantics
    (sem : Sem V) (callOp : Str) (body : List (GNode V)) (iface : Str → Option V)
    (interfaceMap : List (Str × Str)) (bodyOutputs : List (GOutput V))
    (g : List (GNode V)) (outputs : List (GOutput V))
    (hnocall : ∀ n nd, findNode g n = some nd → nd.op ≠ callOp)
    (name : Str) (value : V) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs)
      g iface outputs name value ↔ DenotesGraphOutput sem g iface outputs name value := by
  have hval := graphOutputValue_sem_on_graph
    (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs) sem g iface outputs
    (by
      intro n nd hf args out
      simp [graphCallSemWithInputs, hnocall n nd hf]) name
  rw [← graphOutputValue_spec, ← graphOutputValue_spec, hval]


end MtlxSpec
