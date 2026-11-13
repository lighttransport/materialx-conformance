import MtlxSpec.GraphSequence

/-!
# Typed node-graph inputs

SPEC: MaterialX.Specification.md L134-235, L611-658, L1157-1224
This model connects node-port signatures to the existing graph evaluator. It
uses the actual first-match input and node lookups. Operation signatures and
semantic soundness are explicit inputs; this file does not claim that every
MaterialX library operation has already been shown sound or total.
-/
namespace MtlxSpec

/-- Input and output types for a resolved operation signature. -/
structure GraphSignatures where
  inputType : Str → Str → Option Ty
  outputType : Str → Str → Option Ty

/-- A successful operation result has the declared output type. -/
def GraphSemOutputSound (sig : GraphSignatures) (sem : Sem Val) : Prop :=
  ∀ op args out ty value, sig.outputType op out = some ty →
    sem op args out = some value → value.hasType ty = true

/-- The source of one input agrees with the expected port type. -/
def GraphSourceTyped (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) (src : Src Val) (ty : Ty) : Prop :=
  match src with
  | .val v => v.hasType ty = true
  | .iface name => ∃ v, iface name = some v ∧ v.hasType ty = true
  | .node name port => ∃ nd, findNode g name = some nd ∧ sig.outputType nd.op port = some ty

/-- Every first-match input binding of each resolved node is declared and
connected to a value, interface, or node output of the expected type. -/
def GraphInputsTyped (sig : GraphSignatures) (g : List (GNode Val))
    (iface : Str → Option Val) : Prop :=
  ∀ name nd, findNode g name = some nd → ∀ key src, nd.ins.lookup key = some src →
    ∃ ty, sig.inputType nd.op key = some ty ∧ GraphSourceTyped sig g iface src ty

/-- Every evaluated first-match argument has the operation's declared type. -/
def GraphArgsTyped (sig : GraphSignatures) (op : Str) (args : List (Str × Val)) : Prop :=
  ∀ key value, args.lookup key = some value → ∃ ty,
    sig.inputType op key = some ty ∧ value.hasType ty = true

/-- A successfully evaluated node result has its declared output type, even
when upstream nodes or operations are partial. -/
theorem evalNode_output_typed (sig : GraphSignatures) (sem : Sem Val)
    (g : List (GNode Val)) (iface : Str → Option Val) (hsound : GraphSemOutputSound sig sem)
    (fuel : Nat) (name out : Str) (nd : GNode Val) (ty : Ty) (value : Val)
    (hfind : findNode g name = some nd) (htype : sig.outputType nd.op out = some ty)
    (heval : evalNode sem g iface fuel name out = some value) : value.hasType ty = true := by
  cases fuel with
  | zero => simp [evalNode] at heval
  | succ fuel =>
    rw [evalNode, hfind] at heval
    simp only at heval
    split at heval
    · contradiction
    · exact hsound nd.op _ out ty value htype heval

/-- Evaluation of a well-typed source, when successful, preserves its type. -/
theorem evalSource_typed (sig : GraphSignatures) (sem : Sem Val)
    (g : List (GNode Val)) (iface : Str → Option Val) (hsound : GraphSemOutputSound sig sem)
    (fuel : Nat) (src : Src Val) (ty : Ty) (value : Val)
    (htyped : GraphSourceTyped sig g iface src ty)
    (heval : evalSource sem g iface fuel src = some value) : value.hasType ty = true := by
  cases src with
  | val v =>
    simp only [evalSource, Option.some.injEq] at heval
    subst value
    exact htyped
  | iface name =>
    obtain ⟨v, hv, ht⟩ := htyped
    simp only [evalSource] at heval
    rw [hv] at heval
    cases heval
    exact ht
  | node name port =>
    obtain ⟨nd, hfind, ht⟩ := htyped
    exact evalNode_output_typed sig sem g iface hsound fuel name port nd ty value hfind ht heval

/-- Successful input evaluation preserves the declared types of all looked-up
arguments, including connected upstream node ports. -/
theorem evalGraphInputs_args_typed (sig : GraphSignatures) (sem : Sem Val)
    (g : List (GNode Val)) (iface : Str → Option Val) (hsound : GraphSemOutputSound sig sem)
    (htyped : GraphInputsTyped sig g iface) (name : Str) (nd : GNode Val)
    (hfind : findNode g name = some nd) (fuel : Nat) (args : List (Str × Val))
    (heval : evalGraphInputs sem g iface fuel nd.ins = some args) : GraphArgsTyped sig nd.op args := by
  intro key value hvalue
  have hlookup := evalGraphInputs_lookup_source sem g iface fuel nd.ins args key heval
  cases hs : nd.ins.lookup key with
  | none => simp [hs, hvalue] at hlookup
  | some src =>
    obtain ⟨ty, hin, hsrc⟩ := htyped name nd hfind key src hs
    have he : evalSource sem g iface fuel src = some value := by
      simpa [hs, hvalue] using hlookup.symm
    exact ⟨ty, hin, evalSource_typed sig sem g iface hsound fuel src ty value hsrc he⟩

/-- Successful input evaluation keeps every authored input name, including
duplicates and ordering, so signature arity and names can be checked separately. -/
theorem evalGraphInputs_preserves_names (sem : Sem Val) (g : List (GNode Val))
    (iface : Str → Option Val) (fuel : Nat) (inputs : List (Str × Src Val))
    (args : List (Str × Val))
    (heval : evalGraphInputs sem g iface fuel inputs = some args) :
    args.map Prod.fst = inputs.map Prod.fst := by
  have hbindings (xs : List (Str × Src Val)) :
      evalGraphInputs sem g iface fuel xs = evalSourceBindings sem g iface fuel xs := by
    unfold evalGraphInputs evalSourceBindings
    apply allSome_congruent
    intro p
    exact (evalSourceBinding_raw sem g iface fuel p).symm
  rw [hbindings] at heval
  unfold evalSourceBindings at heval
  induction inputs generalizing args with
  | nil => simp [allSome] at heval; subst args; rfl
  | cons p ps ih =>
    cases p with
    | mk key src =>
      simp only [allSome, evalSourceBinding] at heval
      cases hs : evalSource sem g iface fuel src with
      | none => simp [hs] at heval
      | some value =>
        cases ht : allSome (fun (p : Str × Src Val) =>
            (evalSource sem g iface fuel p.2).map fun value => (p.1, value)) ps with
        | none => simp [hs, ht] at heval
        | some rest =>
          simp only [hs, Option.map_some, ht, Option.some.injEq] at heval
          subst args
          simp only [List.map_cons]
          exact congrArg (List.cons key) (ih rest (by simpa [evalSourceBinding] using ht))

/-- Progress for a declared node and one declared output, restricted to
well-typed arguments whose names and order match the authored input bindings. -/
def GraphNodeTypedProgress (sig : GraphSignatures) (sem : Sem Val)
    (g : List (GNode Val)) : Prop :=
  ∀ name nd, findNode g name = some nd → ∀ args out ty,
    args.map Prod.fst = nd.ins.map Prod.fst → GraphArgsTyped sig nd.op args →
    sig.outputType nd.op out = some ty → ∃ value, sem nd.op args out = some value

/-- Progress restricted to ports actually demanded by the selected root. -/
def GraphDemandTypedProgress (sig : GraphSignatures) (sem : Sem Val)
    (g : List (GNode Val)) (root : Str) : Prop :=
  ∀ name out, GraphDemand g root name out → ∀ nd, findNode g name = some nd → ∀ args ty,
    args.map Prod.fst = nd.ins.map Prod.fst → GraphArgsTyped sig nd.op args →
    sig.outputType nd.op out = some ty → ∃ value, sem nd.op args out = some value

/-- Full node progress implies progress for each demanded port. -/
theorem GraphNodeTypedProgress.demand (sig : GraphSignatures) (sem : Sem Val)
    (g : List (GNode Val)) (root : Str) (h : GraphNodeTypedProgress sig sem g) :
    GraphDemandTypedProgress sig sem g root := by
  intro name out _ nd hfind args ty hshape hargs hty
  exact h name nd hfind args out ty hshape hargs hty

/-- The demanded-semantic-success premise follows from typed connections,
operation output soundness, shape-aware typed progress, and declarations for
the demanded output ports. -/
theorem graphDemand_sem_success_of_typed (sig : GraphSignatures) (sem : Sem Val)
    (g : List (GNode Val)) (iface : Str → Option Val) (root : Str)
    (hsound : GraphSemOutputSound sig sem) (htyped : GraphInputsTyped sig g iface)
    (hprogress : GraphDemandTypedProgress sig sem g root)
    (houtputs : ∀ name out, GraphDemand g root name out → ∀ nd,
      findNode g name = some nd → ∃ ty, sig.outputType nd.op out = some ty) :
    ∀ name out, GraphDemand g root name out → ∀ nd,
      findNode g name = some nd → ∀ fuel args,
      evalGraphInputs sem g iface fuel nd.ins = some args → ∃ value, sem nd.op args out = some value := by
  intro name out hd nd hfind fuel args heval
  obtain ⟨ty, hty⟩ := houtputs name out hd nd hfind
  apply hprogress name out hd nd hfind args ty
  · exact evalGraphInputs_preserves_names sem g iface fuel nd.ins args heval
  · exact evalGraphInputs_args_typed sig sem g iface hsound htyped name nd hfind fuel args heval
  · exact hty

/-- A ranked node's inputs evaluate when its demanded upstream ports satisfy
the typed operation contracts. This does not require other ports or malformed
argument lists to have semantics. -/
theorem graphInputs_total_of_typed
    (sig : GraphSignatures) (sem : Sem Val) (g : List (GNode Val))
    (iface : Str → Option Val) (root : GNode Val)
    (hfind : findNode g root.name = some root) (rank : Str → Nat)
    (hwf : WellRanked g iface rank) (hsound : GraphSemOutputSound sig sem)
    (htyped : GraphInputsTyped sig g iface) (hprogress : GraphDemandTypedProgress sig sem g root.name)
    (houtputs : ∀ name out, GraphDemand g root.name name out → ∀ nd,
      findNode g name = some nd → ∃ ty, sig.outputType nd.op out = some ty) :
    ∃ args, ∃ fuel, evalGraphInputs sem g iface fuel root.ins = some args := by
  have hsem := graphDemand_sem_success_of_typed sig sem g iface root.name hsound htyped hprogress houtputs
  have closed : ∀ n out, GraphDemand g root.name n out → ∀ nd,
      findNode g n = some nd → ∀ p ∈ nd.ins, ∀ dep depOut,
      p.2 = .node dep depOut → GraphDemand g root.name dep depOut := by
    intro n out hn nd hnd p hp dep depOut hsrc
    exact GraphDemand.step hn hnd hp hsrc
  have hmem := (findNode_some hfind).1
  have hinputs : ∀ p ∈ root.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode sem g iface (rank root.name + 1) m o).map fun v => (p.1, v)) = some b := by
    intro p hp
    have hi := hwf root hmem p hp
    cases hs : p.2 with
    | val v => exact ⟨(p.1, v), by simp⟩
    | iface i =>
      simp only [hs] at hi
      obtain ⟨v, hv⟩ := hi
      exact ⟨(p.1, v), by simp [hv]⟩
    | node dep out =>
      simp only [hs] at hi
      obtain ⟨⟨nd, hnd⟩, hlt⟩ := hi
      have hr : GraphDemand g root.name dep out := GraphDemand.direct hfind hp hs
      obtain ⟨v, hv⟩ := evalNode_total_demand sem g iface rank hwf
        (GraphDemand g root.name) closed hsem (rank dep) dep nd (le_refl _) hnd out hr
      have hlift := evalNode_le sem g iface (show rank dep + 1 ≤ rank root.name + 1 by omega)
        dep out v hv
      exact ⟨(p.1, v), by simp [hlift]⟩
  obtain ⟨args, ha⟩ := allSome_exists _ root.ins hinputs
  refine ⟨args, rank root.name + 1, ?_⟩
  unfold evalGraphInputs
  convert ha using 1
  apply allSome_congruent
  intro p
  cases p with
  | mk key src => cases src <;> rfl

/-- For a ranked caller, its graph-call inputs succeed if the actually
demanded wrapped operations have declared output types, sound results, and
shape-aware progress on well-typed arguments. Other operations may be partial. -/
theorem graphCall_inputs_total_of_typed
    (sig : GraphSignatures) (sem : Sem Val) (callOp : Str)
    (caller : List (GNode Val)) (iface : Str → Option Val)
    (callNode : GNode Val) (hfind : findNode caller callNode.name = some callNode)
    (body : List (GNode Val)) (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val))
    (rank : Str → Nat) (hwf : WellRanked caller iface rank)
    (hsound : GraphSemOutputSound sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs))
    (htyped : GraphInputsTyped sig caller iface)
    (hprogress : GraphDemandTypedProgress sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs) caller callNode.name)
    (houtputs : ∀ name out, GraphDemand caller callNode.name name out → ∀ nd,
      findNode caller name = some nd → ∃ ty, sig.outputType nd.op out = some ty) :
    ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller iface fuel callNode.ins = some args := by
  apply graphCall_inputs_total_of_demanded_wrapped_sem sem callOp caller iface callNode hfind
    body interfaceMap outputs rank hwf
  exact graphDemand_sem_success_of_typed sig _ caller iface callNode.name hsound htyped hprogress houtputs

/-- A repeated-call flattening step is justified by typed connections and
shape-aware progress of demanded wrapped operations, rather than a separate
per-evaluated-argument semantic-success premise. -/
theorem VerifiedPortFlattenStep.retainSameOp_typed
    (sig : GraphSignatures) (iface : Str → Option Val) (sem : Sem Val) (callOp : Str)
    (caller : List (GNode Val)) (callNode : GNode Val) (body : List (GNode Val))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput Val))
    (f : Str → Str) (missing : Str) (rank : Str → Nat) (callerOutputs : List (GOutput Val))
    (hfind : findNode caller callNode.name = some callNode) (hop : callNode.op = callOp)
    (hbodyNonCall : ∀ n nd, findNode body n = some nd → nd.op ≠ callOp)
    (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
    (hwf : WellRanked caller iface rank)
    (hsound : GraphSemOutputSound sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs))
    (htyped : GraphInputsTyped sig caller iface)
    (hprogress : GraphDemandTypedProgress sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs) caller callNode.name)
    (hdemandOutputs : ∀ name out, GraphDemand caller callNode.name name out → ∀ nd,
      findNode caller name = some nd → ∃ ty, sig.outputType nd.op out = some ty)
    (houtputs : ∀ outputName output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
      output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd) :
    VerifiedPortFlattenStep iface
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs, caller, callerOutputs⟩
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs,
        flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body,
        rewriteCallPortOutputs callNode.name
          (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs⟩ := by
  apply VerifiedPortFlattenStep.retainSameOp_ranked iface sem callOp caller callNode body interfaceMap
    outputs f missing rank callerOutputs hfind hop hbodyNonCall hinj hfresh hcallerMissing hbodyMissing hwf
  · exact graphDemand_sem_success_of_typed sig _ caller iface callNode.name hsound htyped hprogress hdemandOutputs
  · exact houtputs

end MtlxSpec
