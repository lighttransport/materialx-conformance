import MtlxSpec.GraphResolvedTyping

/-!
# Typed scalar binary standard-node contracts

SPEC: MaterialX.StandardNodes.md L868-1030 (Arithmetic Nodes)
The results concern the exact-rational operations implemented by `stdNode`;
they do not establish floating-point or zero-divisor parity with renderers.
-/
namespace MtlxSpec

/-- Scalar standard nodes sharing the in1/in2 signature and broadcast path. -/
inductive FloatBinaryOp
  | add | subtract | multiply | divide | modulo | min | max
  deriving DecidableEq, Repr

def FloatBinaryOp.category : FloatBinaryOp → Str
  | .add => "add" | .subtract => "subtract" | .multiply => "multiply"
  | .divide => "divide" | .modulo => "modulo" | .min => "min" | .max => "max"

def FloatBinaryOp.apply : FloatBinaryOp → ℚ → ℚ → ℚ
  | .add => (· + ·) | .subtract => (· - ·) | .multiply => (· * ·)
  | .divide => (· / ·) | .modulo => moduloQ | .min => Min.min | .max => Max.max

/-- Shared binary dispatch, prior to selecting an operation category. -/
def floatBinaryDispatch (f : ℚ → ℚ → ℚ) (args : List (Str × Val)) : Option Val := do
  let x ← (args.lookup "in1".toList).bind Val.chans
  let y ← (args.lookup "in2".toList).bind Val.chans
  let result ← bzip f x y
  mkVal "float" result

/-- All seven selected standard-node categories use the shared float path. -/
theorem stdNode_float_binary_dispatch (op : FloatBinaryOp) (args : List (Str × Val)) (out : Str) :
    stdNode op.category "float" args out = floatBinaryDispatch op.apply args := by
  cases op <;> simp [FloatBinaryOp.category, FloatBinaryOp.apply, stdNode,
    floatBinaryDispatch, isMatrixTy]

/-- Correctly shaped scalar arguments evaluate to the exact modeled result. -/
theorem stdNode_float_binary_typed (op : FloatBinaryOp) (x y : ℚ) (out : Str) :
    stdNode op.category "float" [("in1", .num x), ("in2", .num y)] out =
      some (.num (op.apply x y)) := by
  rw [stdNode_float_binary_dispatch]
  simp [floatBinaryDispatch, Val.chans, bzip, mkVal, List.lookup]

/-- A successful float binary result is a float even on malformed input. -/
theorem stdNode_float_binary_output_sound (op : FloatBinaryOp) (args : List (Str × Val))
    (out : Str) (value : Val) (h : stdNode op.category "float" args out = some value) :
    value.hasType .float = true := by
  rw [stdNode_float_binary_dispatch] at h
  unfold floatBinaryDispatch at h
  obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases r with
  | nil => simp [mkVal] at h
  | cons head tail =>
    cases tail with
    | nil => simp [mkVal] at h; subst value; rfl
    | cons other rest => simp [mkVal] at h

/-- A typed, correctly shaped scalar-binary argument list contains two
rational float values. -/
theorem graphArgs_two_floats (sig : GraphSignatures) (op : Str)
    (args : List (Str × Val))
    (hin1 : sig.inputType op "in1" = some .float)
    (hin2 : sig.inputType op "in2" = some .float)
    (hnames : args.map Prod.fst = ["in1", "in2"])
    (htyped : GraphArgsTyped sig op args) :
    ∃ x y : ℚ, args = [("in1".toList, Val.num x), ("in2".toList, Val.num y)] := by
  cases args with
  | nil => simp at hnames
  | cons a rest =>
    cases rest with
    | nil => simp at hnames
    | cons b rest =>
      cases rest with
      | cons c tail => simp at hnames
      | nil =>
        rcases a with ⟨k1, v1⟩
        rcases b with ⟨k2, v2⟩
        simp only [List.map_cons, List.map_nil] at hnames
        obtain ⟨hk1, hk2, _⟩ := hnames
        obtain ⟨t1, hi1, hv1⟩ := htyped "in1" v1 (by simp [List.lookup])
        obtain ⟨t2, hi2, hv2⟩ := htyped "in2" v2 (by simp [List.lookup])
        rw [hin1] at hi1
        rw [hin2] at hi2
        have ht1 : t1 = .float := (Option.some.inj hi1).symm
        have ht2 : t2 = .float := (Option.some.inj hi2).symm
        subst t1
        subst t2
        cases v1 <;> simp [Val.hasType, Ty.arity, Ty.arrayStride] at hv1
        case num x =>
          cases v2 <;> simp [Val.hasType, Ty.arity, Ty.arrayStride] at hv2
          case num y => exact ⟨x, y, rfl⟩


/-- The selected binary node has a result for every well-typed, shaped input. -/
theorem stdNode_float_binary_typed_progress (kind : FloatBinaryOp)
    (sig : GraphSignatures) (op : Str) (args : List (Str × Val))
    (hin1 : sig.inputType op "in1" = some .float)
    (hin2 : sig.inputType op "in2" = some .float)
    (hnames : args.map Prod.fst = ["in1", "in2"]) (htyped : GraphArgsTyped sig op args)
    (out : Str) : ∃ value, stdNode kind.category "float" args out = some value := by
  obtain ⟨x, y, hargs⟩ := graphArgs_two_floats sig op args hin1 hin2 hnames htyped
  subst args
  exact ⟨.num (kind.apply x y), stdNode_float_binary_typed kind x y out⟩

/-- Noise dispatch does not claim any of these arithmetic categories. -/
theorem noiseNode_float_binary_none (kind : FloatBinaryOp) (args : List (Str × Val)) :
    noiseNode kind.category "float" args = none := by
  cases kind <;> simp [FloatBinaryOp.category, noiseNode]

/-- Typed scalar binary progress through the resolved nodedef evaluator. -/
theorem stdSem_float_binary_typed_progress (kind : FloatBinaryOp)
    (lib : List NodeDef) (op : Str) (nd : NodeDef) (args : List (Str × Val))
    (sig : GraphSignatures) (out : Str)
    (hfind : lib.find? (·.name == op) = some nd)
    (hcat : nd.node = kind.category) (hty : nd.outType lib = "float")
    (hin1 : sig.inputType op "in1" = some .float)
    (hin2 : sig.inputType op "in2" = some .float)
    (hnames : args.map Prod.fst = ["in1", "in2"]) (htyped : GraphArgsTyped sig op args)
    (hd : ∀ ty, stdOutputType lib op out = some ty → ∃ d, ty.defaultVal = some d) :
    ∃ value, stdSem lib op args out = some value := by
  obtain ⟨value, hv⟩ := stdNode_float_binary_typed_progress kind sig op args hin1 hin2 hnames htyped out
  have hpart : stdSemPartial lib op args out = some value := by
    unfold stdSemPartial
    rw [hfind]
    simp only
    rw [hcat, hty, hv]
    rfl
  exact stdSem_defined lib op args out hd (Or.inl (by rw [hpart]; simp))

/-- A successful resolved scalar binary operation cannot return a non-float. -/
theorem stdSem_float_binary_output_sound (kind : FloatBinaryOp)
    (lib : List NodeDef) (op : Str) (nd : NodeDef) (args : List (Str × Val))
    (out : Str) (value : Val) (hfind : lib.find? (·.name == op) = some nd)
    (hcat : nd.node = kind.category) (hty : nd.outType lib = "float")
    (h : stdSemPartial lib op args out = some value) : value.hasType .float = true := by
  unfold stdSemPartial at h
  rw [hfind] at h
  simp only at h
  rw [hcat, hty] at h
  cases hs : stdNode kind.category "float" args out with
  | none =>
    rw [hs, noiseNode_float_binary_none kind args] at h
    cases h
  | some v =>
    rw [hs] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst value
    exact stdNode_float_binary_output_sound kind args out v hs

/-- A library whose resolved definitions use the proven float binary subset. -/
def FloatBinaryLibrary (lib : List NodeDef) : Prop :=
  ∀ op nd, lib.find? (·.name == op) = some nd →
    (∃ kind : FloatBinaryOp, nd.node = kind.category) ∧ nd.outType lib = "float" ∧
    (∀ out ty, (resolvedGraphSignatures lib).outputType op out = some ty → ty = .float)

/-- The resolved output type comes from an actual active output port. -/
theorem resolvedGraphSignatures_output_member (lib : List NodeDef) (op out : Str) (ty : Ty)
    (nd : NodeDef) (hnd : lib.find? (·.name == op) = some nd)
    (htype : (resolvedGraphSignatures lib).outputType op out = some ty) :
    ∃ port ∈ activeOutputs lib lib.length nd,
      Ty.ofString (String.ofList port.ty) = ty := by
  unfold resolvedGraphSignatures at htype
  simp only at htype
  rw [hnd] at htype
  change (lookupPort (activeOutputs lib lib.length nd) out).bind
    (fun port => some (Ty.ofString (String.ofList port.ty))) = some ty at htype
  cases hp : lookupPort (activeOutputs lib lib.length nd) out with
  | none => simp [hp] at htype
  | some port =>
    rw [hp] at htype
    simp only [Option.bind_some, Option.some.injEq] at htype
    refine ⟨port, ?_, htype⟩
    exact List.mem_of_find?_eq_some hp

/-- The library-level contract follows from checking each nodedef and all of
its active output ports; no property of malformed arguments is assumed. -/
theorem FloatBinaryLibrary.of_members (lib : List NodeDef)
    (h : ∀ nd ∈ lib, (∃ kind : FloatBinaryOp, nd.node = kind.category) ∧
      nd.outType lib = "float" ∧ ∀ port ∈ activeOutputs lib lib.length nd,
        Ty.ofString (String.ofList port.ty) = .float) : FloatBinaryLibrary lib := by
  intro op nd hf
  obtain ⟨hcat, hout, hports⟩ := h nd (List.mem_of_find?_eq_some hf)
  refine ⟨hcat, hout, ?_⟩
  intro out ty hty
  obtain ⟨port, hp, ht⟩ := resolvedGraphSignatures_output_member lib op out ty nd hf hty
  exact ht.symm.trans (hports port hp)

/-- Type soundness for the selected float binary library. -/
theorem floatBinaryLibrary_output_sound (lib : List NodeDef) (hlib : FloatBinaryLibrary lib) :
    GraphSemOutputSound (resolvedGraphSignatures lib) (stdSem lib) := by
  intro op args out ty value hty heval
  cases hf : lib.find? (·.name == op) with
  | none => simp [resolvedGraphSignatures, hf] at hty
  | some nd =>
    obtain ⟨⟨kind, hcat⟩, hout, htype⟩ := hlib op nd hf
    have ht : ty = .float := htype out ty hty
    subst ty
    exact stdSem_sound_of lib op args out value .float
      (by simpa [stdOutputType, resolvedGraphSignatures] using hty) heval

/-- The selected binary operations use the same two float inputs as add. -/
def GraphFloatBinaryInputs (lib : List NodeDef) (g : List (GNode Val)) : Prop :=
  GraphFloatAddInputs lib g

/-- Graphs whose nodes use this subset satisfy typed progress for all declared
outputs, while malformed arguments may still be undefined. -/
theorem floatBinaryGraph_typed_progress (lib : List NodeDef) (g : List (GNode Val))
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib g) :
    GraphNodeTypedProgress (resolvedGraphSignatures lib) (stdSem lib) g := by
  intro name nd hfind args out ty hnames htyped hout
  obtain ⟨⟨defn, hdef⟩, hshape, hin1, hin2⟩ := hgraph name nd hfind
  obtain ⟨⟨kind, hcat⟩, hty, _⟩ := hlib nd.op defn hdef
  obtain ⟨_, _, hall⟩ := hlib nd.op defn hdef
  refine stdSem_float_binary_typed_progress kind lib nd.op defn args (resolvedGraphSignatures lib) out
    hdef hcat hty hin1 hin2 (hnames.trans hshape) htyped ?_
  intro ty' hty'
  have : ty' = .float := hall out ty' hty'
  subst this
  exact ⟨.num 0, rfl⟩

/-- A constructed, ranked binary-float graph with compatible connections
has successful inputs for its declared root. -/
theorem buildGraph_connected_floatBinary_inputs_total
    (lib : List NodeDef) (elems outer : List Elem) (iface : Str → Option Val)
    (root : GNode Val) (rank : Str → Nat) (hu : UniqueNodeDefinitionsByName lib)
    (hconnections : GraphConnectionsCompatible (resolvedGraphSignatures lib)
      (buildGraph lib elems outer) iface)
    (hlib : FloatBinaryLibrary lib) (hgraph : GraphFloatBinaryInputs lib (buildGraph lib elems outer))
    (hfind : findNode (buildGraph lib elems outer) root.name = some root)
    (hwf : WellRanked (buildGraph lib elems outer) iface rank)
    (houtputs : ∀ name out, GraphDemand (buildGraph lib elems outer) root.name name out → ∀ nd,
      findNode (buildGraph lib elems outer) name = some nd →
        ∃ ty, (resolvedGraphSignatures lib).outputType nd.op out = some ty) :
    ∃ args, ∃ fuel, evalGraphInputs (stdSem lib) (buildGraph lib elems outer) iface fuel root.ins = some args := by
  apply graphInputs_total_of_typed (resolvedGraphSignatures lib) (stdSem lib)
    (buildGraph lib elems outer) iface root hfind rank hwf
    (floatBinaryLibrary_output_sound lib hlib)
    (buildGraph_inputs_typed_of_compatible_connections lib elems outer iface hu hconnections)
    ((floatBinaryGraph_typed_progress lib (buildGraph lib elems outer) hlib hgraph).demand
      (resolvedGraphSignatures lib) (stdSem lib) (buildGraph lib elems outer) root.name)
    houtputs

end MtlxSpec
