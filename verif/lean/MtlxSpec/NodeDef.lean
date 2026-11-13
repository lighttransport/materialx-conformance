import MtlxSpec.Doc

/-!
# Node definitions and signature resolution

SPEC: MaterialX.Specification.md L589-625 (Nodes, Inputs), L950-972 (NodeDef elements),
L987-1020 (NodeDef inputs)
-/
namespace MtlxSpec

structure Port where
  name : Str
  ty : Str
  value : Option Str
  defaultGeomProp : Option Str
  deriving DecidableEq, Repr

structure NodeDef where
  name : Str
  node : Str
  /-- `node` qualified by the namespace the definition is declared in (L462). -/
  key : Str
  version : Option Str
  isDefault : Bool
  target : Str
  inherit : Option Str
  inputs : List Port
  outputs : List Port
  deriving DecidableEq, Repr

def Port.ofElem (e : Elem) : Port := ⟨e.name, e.attrD "type", e.attr? "value", e.attr? "defaultgeomprop"⟩

/-- SPEC: MaterialX.Specification.md L424 — qualify a name with a namespace unless it already is. -/
def qualifyWith (ns : Option Str) (n : Str) : Str :=
  match ns with
  | none => n
  | some p => if p.isEmpty || (p ++ [':']).isPrefixOf n then n else p ++ ':' :: n

/-- `outer` is the enclosing scope of the definition (innermost first).
SPEC: MaterialX.Specification.md L462
CLAIM: "the `name` and `node` of a <nodedef>, or just the `name` of a <nodegraph> will be assigned to the specified `namespace`" (L462) -/
def NodeDef.ofElem (e : Elem) (outer : List Elem := []) : NodeDef :=
  { name := e.name, node := e.attrD "node",
    key := qualifyWith (scopedAttr "namespace" (e :: outer)) (e.attrD "node"),
    version := e.attr? "version",
    isDefault := e.attrD "isdefaultversion" == "true", target := e.attrD "target",
    inherit := e.attr? "inherit",
    inputs := (e.childrenOf "input").map Port.ofElem,
    outputs := (e.childrenOf "output").map Port.ofElem }

/-- The type a node instance declares for a definition with these outputs: the single
output's type, or `multioutput`. A definition without outputs is invalid; the reference reports
its type as `color3`.
SPEC: MaterialX.Specification.md L970
CLAIM: "NodeDefs must define one or more child <output> elements" (L970)
SPEC-ISSUE: LEAN-104 — a nodedef with no <output> is accepted by the reference and typed color3. -/
def outTypeOf (outputs : List Port) : Str :=
  match outputs with
  | [] => "color3"
  | [o] => o.ty
  | _ => "multioutput"

/-- Ports of `own` layered over `base`: an own port replaces a base port of the same name.
SPEC: MaterialX.Specification.md L958
CLAIM: "the input/output definitions of this nodedef will be applied on top of those in the inherited-from one" (L958) -/
def overlay (own base : List Port) : List Port :=
  own ++ base.filter fun b => !own.any (·.name == b.name)

/-- Inputs including inherited ones. Fuel bounds the inheritance chain; a cyclic `inherit`
simply stops contributing. -/
def activeInputs (lib : List NodeDef) : Nat → NodeDef → List Port
  | 0, nd => nd.inputs
  | fuel + 1, nd =>
    match nd.inherit with
    | none => nd.inputs
    | some p =>
      match lib.find? (·.name == p) with
      | none => nd.inputs
      | some base => overlay nd.inputs (activeInputs lib fuel base)

/-- Outputs including inherited ones.
SPEC: MaterialX.Specification.md L968
CLAIM: "NodeDefs which inherit from another nodedef may not re-declare <output>s from the parent nodedef, only add additional new <output>s" (L968) -/
def activeOutputs (lib : List NodeDef) : Nat → NodeDef → List Port
  | 0, nd => nd.outputs
  | fuel + 1, nd =>
    match nd.inherit with
    | none => nd.outputs
    | some p =>
      match lib.find? (·.name == p) with
      | none => nd.outputs
      | some base => overlay nd.outputs (activeOutputs lib fuel base)

/-- The output type of a definition within a library (an inherited output counts). -/
def NodeDef.outType (lib : List NodeDef) (nd : NodeDef) : Str :=
  outTypeOf (activeOutputs lib lib.length nd)

def lookupPort (ps : List Port) (n : Str) : Option Port := ps.find? (·.name == n)

/-- An own declaration always wins over an inherited one. -/
theorem overlay_own (own base : List Port) (n : Str) (p : Port) (h : lookupPort own n = some p) :
    lookupPort (overlay own base) n = some p := by
  unfold lookupPort at h ⊢
  rw [overlay, List.find?_append, h]
  rfl

/-- A port absent from the derived definition is taken from the base. -/
theorem overlay_base (own base : List Port) (n : Str) (h : lookupPort own n = none) :
    lookupPort (overlay own base) n = lookupPort base n := by
  unfold lookupPort at h ⊢
  have hn : ∀ p ∈ own, (p.name == n) = false := by
    intro p hp
    have := List.find?_eq_none.mp h p hp
    simpa using this
  have hfilter : (base.filter fun b => !own.any (·.name == b.name)).find? (·.name == n)
      = base.find? (·.name == n) := by
    induction base with
    | nil => rfl
    | cons b bs ih =>
      rw [List.filter_cons]
      by_cases hb : (b.name == n) = true
      · have hbn : b.name = n := by simpa using hb
        have hkeep : (!own.any (·.name == b.name)) = true := by
          simp only [Bool.not_eq_true', List.any_eq_false]
          intro p hp; rw [hbn]; simpa using hn p hp
        simp only [hkeep, ↓reduceIte]
        rw [List.find?_cons, List.find?_cons]
        simp only [hb]
      · have hb' : (b.name == n) = false := by simpa using hb
        split
        · rw [List.find?_cons, List.find?_cons]
          simp only [hb']
          exact ih
        · rw [List.find?_cons]
          simp only [hb']
          exact ih
  rw [overlay, List.find?_append, h]
  exact hfilter

/-- A node instance as far as signature resolution is concerned. -/
structure NodeInst where
  category : Str
  /-- Namespace in scope at the instance. -/
  ns : Option Str
  ty : Str
  nodedef : Option Str
  version : Option Str
  inputs : List (Str × Str)
  deriving DecidableEq, Repr

def NodeInst.ofElem (e : Elem) (outer : List Elem := []) : NodeInst :=
  { category := e.tag, ns := scopedAttr "namespace" (e :: outer), ty := e.attrD "type", nodedef := e.attr? "nodedef",
    version := e.attr? "version",
    inputs := (e.childrenOf "input").map fun i => (i.name, i.attrD "type") }

/-- SPEC: MaterialX.Specification.md L960
CLAIM: "the minor version is assumed to be \"0\" if not provided" (L960) -/
def parseNodeVersion (s : Str) : Option (Nat × Nat) :=
  match splitOn '.' s with
  | [a] => (parseNat a).map (·, 0)
  | [a, b] => do
    let x ← parseNat a
    let y ← parseNat b
    pure (x, y)
  | _ => none

/-- A definition is usable by an instance when the instance requests its version, or requests
none and the definition is unversioned or the default version.
SPEC: MaterialX.Specification.md L605, L960-961 -/
def versionCompatible (nd : NodeDef) (req : Option Str) : Bool :=
  match req, nd.version with
  | none, none => true
  | none, some _ => nd.isDefault
  | some _, none => false
  | some r, some v =>
    match parseNodeVersion r, parseNodeVersion v with
    | some a, some b => a == b
    | _, _ => r == v

/-- The reference compares version strings byte for byte.
SPEC-ISSUE: LEAN-103 — "2" and "2.0" name the same version in the specification but not in the
reference implementation. -/
def refVersionCompatible (nd : NodeDef) (req : Option Str) : Bool :=
  (nd.version.getD [] == req.getD []) || (nd.isDefault && req.getD [] == [])

theorem version_minor_default_differs :
    let nd : NodeDef := ⟨"ND_x", "x", "x", some "2.0", false, [], none, [], []⟩
    versionCompatible nd (some "2") = true ∧ refVersionCompatible nd (some "2") = false := by
  constructor <;> decide +kernel

/-- Every input the instance supplies is declared with the same type. -/
def exactInputMatch (decl : List Port) (ins : List (Str × Str)) : Bool :=
  ins.all fun i => decl.any fun p => p.name == i.1 && p.ty == i.2

/-- Category keys an instance is looked up under: qualified by its namespace, then as written. -/
def lookupKeys (inst : NodeInst) : List Str :=
  let q := qualifyWith inst.ns inst.category
  if q == inst.category then [q] else [q, inst.category]

def candidates (lib : List NodeDef) (inst : NodeInst) : List NodeDef :=
  ((lookupKeys inst).map fun k => lib.filter fun nd =>
    nd.key == k && versionCompatible nd inst.version && nd.outType lib == inst.ty).flatten

def exactCandidates (lib : List NodeDef) (inst : NodeInst) : List NodeDef :=
  (candidates lib inst).filter fun nd => exactInputMatch (activeInputs lib lib.length nd) inst.inputs

/-- A definition named by a `nodedef` attribute: qualified by the instance namespace first. -/
def findNamed (lib : List NodeDef) (inst : NodeInst) (n : Str) : Option NodeDef :=
  (lib.find? (·.name == qualifyWith inst.ns n)).or (lib.find? (·.name == n))

/-- Strict resolution: an explicit `nodedef` attribute, else the unique definition whose
signature agrees with the instance.
SPEC: MaterialX.Specification.md L605
CLAIM: "the types of a node's inputs and outputs are sufficient to disambiguate which signature of the applicable version of a node is intended" (L605)
SPEC-ISSUE: LEAN-101 — an instance that omits inputs can agree with several signatures; the
specification gives no rule and the reference takes the first definition in document order. -/
def resolveStrict (lib : List NodeDef) (inst : NodeInst) : Option NodeDef :=
  match inst.nodedef with
  | some n => findNamed lib inst n
  | none =>
    match exactCandidates lib inst with
    | [nd] => some nd
    | _ => none

/-- Reference resolution (`Node::getNodeDef` with default arguments): the first definition in
document order whose signature agrees with the instance. -/
def resolveRef (lib : List NodeDef) (inst : NodeInst) : Option NodeDef :=
  match inst.nodedef with
  | some n => findNamed lib inst n
  | none => (exactCandidates lib inst).head?

/-- Reference resolution with `allowRoughMatch`: when no signature agrees, the first definition
of the right category, version and output type. -/
def resolveRough (lib : List NodeDef) (inst : NodeInst) : Option NodeDef :=
  (resolveRef lib inst).or (if inst.nodedef.isSome then none else (candidates lib inst).head?)

/-- Whenever the specification determines a definition, the reference picks the same one. -/
theorem resolveRef_of_strict (lib : List NodeDef) (inst : NodeInst) (nd : NodeDef)
    (h : resolveStrict lib inst = some nd) : resolveRef lib inst = some nd := by
  unfold resolveStrict at h
  unfold resolveRef
  cases hn : inst.nodedef with
  | some n => simpa [hn] using h
  | none =>
    simp only [hn] at h ⊢
    split at h
    · rename_i heq; rw [heq]; exact h
    · cases h

/-- LEAN-101 witness: `<multiply type="color3"/>` with no inputs agrees with both the
color3×color3 and the color3×float signature. -/
theorem ambiguous_signature :
    let lib : List NodeDef :=
      [⟨"ND_multiply_color3", "multiply", "multiply", none, false, [], none,
         [⟨"in1", "color3", none, none⟩, ⟨"in2", "color3", none, none⟩], [⟨"out", "color3", none, none⟩]⟩,
       ⟨"ND_multiply_color3FA", "multiply", "multiply", none, false, [], none,
         [⟨"in1", "color3", none, none⟩, ⟨"in2", "float", none, none⟩], [⟨"out", "color3", none, none⟩]⟩]
    let inst : NodeInst := ⟨"multiply", none, "color3", none, none, []⟩
    resolveStrict lib inst = none ∧
    (resolveRef lib inst).map (·.name) = some ("ND_multiply_color3" : Str) := by
  constructor <;> decide +kernel

/-- The value an input takes when the instance neither sets nor connects it.
SPEC: MaterialX.Specification.md L1019
CLAIM: "If neither `value` or `defaultgeomprop` are defined, then the input becomes required" (L1019) -/
def declaredDefault (decl : List Port) (n : Str) : Option Str :=
  (lookupPort decl n).bind (·.value)

end MtlxSpec
