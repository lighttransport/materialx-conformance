import MtlxSpec.GraphTypeCheck

/-!
# Checkable graph rankings

SPEC: MaterialX.Specification.md L110, L611-658
The checker validates a supplied natural-number rank for every stored input
edge and verifies that node and interface sources exist. It does not discover
a ranking, check value or port types, or validate graph outputs.
-/
namespace MtlxSpec
variable {V : Type}

/-- Check a stored source against a proposed dependency rank. -/
def checkRankSource (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (owner : Str) (src : Src V) : Bool :=
  match src with
  | .val _ => true
  | .iface i => (iface i).isSome
  | .node n _ => (findNode g n).isSome && decide (rank n < rank owner)

/-- Check every stored node input; duplicate and shadowed declarations are
checked just as they are by `WellRanked`. -/
def checkGraphRanking (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) : Bool :=
  g.all fun nd => nd.ins.all fun p => checkRankSource g iface rank nd.name p.2

/-- Source-level Boolean reflection for the `WellRanked` condition. -/
theorem checkRankSource_iff (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (owner : Str) (src : Src V) :
    checkRankSource g iface rank owner src = true ↔
      match src with
      | .val _ => True
      | .iface i => ∃ v, iface i = some v
      | .node n _ => (∃ nd, findNode g n = some nd) ∧ rank n < rank owner := by
  cases src with
  | val v => simp [checkRankSource]
  | iface i => cases h : iface i <;> simp [checkRankSource, h]
  | node n port => cases h : findNode g n <;> simp [checkRankSource, h]

/-- The Boolean rank checker exactly decides the model's ranked
well-formedness predicate for a supplied rank. -/
theorem checkGraphRanking_iff (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) : checkGraphRanking g iface rank = true ↔ WellRanked g iface rank := by
  simp only [checkGraphRanking, List.all_eq_true]
  constructor
  · intro h nd hnd p hp
    exact (checkRankSource_iff g iface rank nd.name p.2).mp (h nd hnd p hp)
  · intro h nd hnd p hp
    exact (checkRankSource_iff g iface rank nd.name p.2).mpr (h nd hnd p hp)

/-- An accepted ranking excludes any path from a node back to itself. -/
theorem checkGraphRanking_no_cycle (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (h : checkGraphRanking g iface rank = true) (name : Str) :
    ¬ GraphUpstream g name name := by
  intro hcycle
  have hlt := hcycle.rank_lt g iface rank ((checkGraphRanking_iff g iface rank).mp h) name name
  exact (Nat.lt_irrefl _) hlt

/-- Relax all stored node ranks once using the previous pass. Missing names
start at zero and are independently rejected by the rank checker. -/
def graphRankPass (g : List (GNode V)) (previous : List (Str × Nat)) : List (Str × Nat) :=
  g.map fun nd => (nd.name, nd.ins.foldl (fun rank p =>
    match p.2 with
    | .node dep _ => max rank ((previous.lookup dep).getD 0 + 1)
    | _ => rank) 0)

/-- A finite number of simultaneous rank-relaxation passes. Unlike recursive
dependency expansion, each pass traverses stored bindings once. -/
def graphRankPasses (g : List (GNode V)) : Nat → List (Str × Nat)
  | 0 => []
  | fuel + 1 => graphRankPass g (graphRankPasses g fuel)

/-- Compute a bounded candidate and return it only when the independent rank
checker accepts it. Failure means no accepted candidate was found by this
procedure; completeness for all acyclic inputs is not assumed. -/
def discoverGraphRanking (g : List (GNode V)) (iface : Str → Option V) : Option (Str → Nat) :=
  let ranks := graphRankPasses g (g.length + 1)
  let candidate := fun name => (ranks.lookup name).getD 0
  if checkGraphRanking g iface candidate then some candidate else none

/-- Every returned candidate satisfies the ranked graph condition. -/
theorem discoverGraphRanking_sound (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (h : discoverGraphRanking g iface = some rank) : WellRanked g iface rank := by
  unfold discoverGraphRanking at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    exact (checkGraphRanking_iff g iface _).mp hc
  · contradiction

/-- A graph for which the procedure returns a rank cannot contain a cycle. -/
theorem discoverGraphRanking_no_cycle (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (h : discoverGraphRanking g iface = some rank) (name : Str) :
    ¬ GraphUpstream g name name := by
  intro hcycle
  have hlt := hcycle.rank_lt g iface rank (discoverGraphRanking_sound g iface rank h) name name
  exact (Nat.lt_irrefl _) hlt

/-- Both executable checks, together with the proven binary-float contracts,
ensure a declared root output evaluates to a value of its declared type. -/
theorem floatBinaryGraph_node_total_of_checks
    (lib : List NodeDef) (g : List (GNode Val)) (iface : Str → Option Val)
    (root : GNode Val) (rank : Str → Nat) (out : Str) (ty : Ty)
    (htypes : checkGraphInputTypes (resolvedGraphSignatures lib) g iface = true)
    (hrank : checkGraphRanking g iface rank = true)
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib g)
    (hfind : findNode g root.name = some root)
    (hout : (resolvedGraphSignatures lib).outputType root.op out = some ty) :
    ∃ value, ∃ fuel, evalNode (stdSem lib) g iface fuel root.name out = some value ∧
      value.hasType ty = true := by
  exact floatBinaryGraph_node_total_of_checked lib g iface root rank out ty htypes hlib hgraph hfind
    ((checkGraphRanking_iff g iface rank).mp hrank) hout

/-- A discovered and validated ranking can be used directly with the input
type checker and the proven float-binary semantic contracts. -/
theorem floatBinaryGraph_node_total_of_discovered_rank
    (lib : List NodeDef) (g : List (GNode Val)) (iface : Str → Option Val)
    (root : GNode Val) (rank : Str → Nat) (out : Str) (ty : Ty)
    (htypes : checkGraphInputTypes (resolvedGraphSignatures lib) g iface = true)
    (hrank : discoverGraphRanking g iface = some rank)
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib g)
    (hfind : findNode g root.name = some root)
    (hout : (resolvedGraphSignatures lib).outputType root.op out = some ty) :
    ∃ value, ∃ fuel, evalNode (stdSem lib) g iface fuel root.name out = some value ∧
      value.hasType ty = true := by
  exact floatBinaryGraph_node_total_of_checked lib g iface root rank out ty htypes hlib hgraph hfind
    (discoverGraphRanking_sound g iface rank hrank) hout

/-- Callers need only observe that discovery succeeded; they need not supply
or construct the returned function as an additional witness. -/
theorem floatBinaryGraph_node_total_of_discovery_success
    (lib : List NodeDef) (g : List (GNode Val)) (iface : Str → Option Val)
    (root : GNode Val) (out : Str) (ty : Ty)
    (htypes : checkGraphInputTypes (resolvedGraphSignatures lib) g iface = true)
    (hrank : (discoverGraphRanking g iface).isSome = true)
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib g)
    (hfind : findNode g root.name = some root)
    (hout : (resolvedGraphSignatures lib).outputType root.op out = some ty) :
    ∃ value, ∃ fuel, evalNode (stdSem lib) g iface fuel root.name out = some value ∧
      value.hasType ty = true := by
  cases h : discoverGraphRanking g iface with
  | none => simp [h] at hrank
  | some rank =>
    exact floatBinaryGraph_node_total_of_discovered_rank lib g iface root rank out ty htypes h
      hlib hgraph hfind hout

/-- A repeated-call flattening step is justified by the executable type
checker and a discovered rank, plus the explicit operation and freshness
contracts. The demanded output declarations follow from type checking. -/
theorem VerifiedPortFlattenStep.retainSameOp_checked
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
    (htypes : checkGraphInputTypes sig caller iface = true)
    (hrank : discoverGraphRanking caller iface = some rank)
    (hsound : GraphSemOutputSound sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs))
    (hprogress : GraphDemandTypedProgress sig (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller callNode.name)
    (houtputs : ∀ outputName output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
      output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd) :
    VerifiedPortFlattenStep iface
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs, caller, callerOutputs⟩
      ⟨graphCallSemWithInputs sem callOp body iface interfaceMap outputs,
        flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body,
        rewriteCallPortOutputs callNode.name
          (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs⟩ := by
  apply VerifiedPortFlattenStep.retainSameOp_typed sig iface sem callOp caller callNode body interfaceMap
    outputs f missing rank callerOutputs hfind hop hbodyNonCall hinj hfresh hcallerMissing hbodyMissing
    (discoverGraphRanking_sound caller iface rank hrank) hsound
    (checkGraphInputTypes_sound sig caller iface htypes) hprogress
  · intro name out hd nd hnd
    exact checkGraphInputTypes_demand_declared sig caller iface htypes callNode.name name out hd nd hnd
  · exact houtputs

end MtlxSpec
