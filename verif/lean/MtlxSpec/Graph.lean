import MtlxSpec.NodeDef

/-!
# Node graph semantics

SPEC: MaterialX.Specification.md L110 (Node Graph), L611-613 (Inputs), L629-658 (Node Graph and
Output elements), L1157-1224 (nodegraph implementations, `interfacename`)

A graph is a set of named nodes whose inputs are bound to a uniform value, to an output of
another node at the same scope, or to an interface input of the enclosing graph. The meaning of
a node output is defined by demand-driven evaluation with a fuel bound; the theorems show the
result does not depend on the fuel (so the denotation is a partial function) and that a graph
with a ranking of its nodes — a directed acyclic graph — evaluates everywhere.
-/
namespace MtlxSpec

/-- Where a node input gets its data. -/
inductive Src (V : Type)
  | val (v : V)
  | node (name : Str) (out : Str)
  | iface (name : Str)
  deriving Repr

structure GNode (V : Type) where
  name : Str
  op : Str
  ins : List (Str × Src V)
  deriving Repr

/-- Node semantics: definition name, bound inputs, output name. `none` means the node has no
such output or the inputs are ill-formed. -/
abbrev Sem (V : Type) := Str → List (Str × V) → Str → Option V

variable {V : Type}

def findNode (g : List (GNode V)) (n : Str) : Option (GNode V) := g.find? (·.name == n)

/-- Apply a partial function to every element, failing if any application fails. -/
def allSome {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match f a, allSome f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

theorem allSome_congruent {α β : Type} (f g : α → Option β)
    (hfg : ∀ a, f a = g a) (xs : List α) :
    allSome f xs = allSome g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [allSome, hfg x, ih]

/-- Evaluate output `out` of node `n`. -/
def evalNode (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V) :
    Nat → Str → Str → Option V
  | 0, _, _ => none
  | fuel + 1, n, out =>
    match findNode g n with
    | none => none
    | some nd =>
      match allSome (fun (p : Str × Src V) =>
          match p.2 with
          | .val v => some (p.1, v)
          | .iface i => (iface i).map fun v => (p.1, v)
          | .node m o => (evalNode sem g iface fuel m o).map fun v => (p.1, v)) nd.ins with
      | none => none
      | some args => sem nd.op args out

/-- A named output on a nodegraph, connected either to a node output, an interface input,
or a literal value. -/
structure GOutput (V : Type) where
  name : Str
  src : Src V
  deriving Repr

def findGraphOutput (outputs : List (GOutput V)) (name : Str) : Option (GOutput V) :=
  outputs.find? (·.name == name)

/-- Resolve one graph-output connection using the graph's ordinary source semantics. -/
def evalSource (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (fuel : Nat) (src : Src V) : Option V :=
  match src with
  | .val v => some v
  | .iface name => iface name
  | .node node output => evalNode sem g iface fuel node output

def evalGraphOutput (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (outputs : List (GOutput V)) (fuel : Nat) (name : Str) : Option V :=
  match findGraphOutput outputs name with
  | none => none
  | some output => evalSource sem g iface fuel output.src

/-- A literal, interface, or node-port source denotes a value in a graph. -/
def DenotesSource (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (src : Src V) (value : V) : Prop :=
  ∃ fuel, evalSource sem g iface fuel src = some value

/-- Replacing each node's implementation with a pointwise equivalent semantic
function preserves every demand-evaluated node output. This is the congruence
lemma used when relating an inlined graph implementation to its node meaning. -/
theorem evalNode_sem_congruent (sem₁ sem₂ : Sem V) (g : List (GNode V))
    (iface : Str → Option V)
    (hsem : ∀ op args out, sem₁ op args out = sem₂ op args out) :
    ∀ fuel n out,
      evalNode sem₁ g iface fuel n out = evalNode sem₂ g iface fuel n out := by
  intro fuel
  induction fuel with
  | zero => intro n out; rfl
  | succ fuel ih =>
    intro n out
    simp only [evalNode]
    cases hfind : findNode g n with
    | none => rfl
    | some nd =>
      simp only
      have hargs :
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o => (evalNode sem₁ g iface fuel m o).map fun v => (p.1, v)) nd.ins =
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o => (evalNode sem₂ g iface fuel m o).map fun v => (p.1, v)) nd.ins := by
        apply allSome_congruent
        intro p
        cases hp : p.2 with
        | val v => rfl
        | iface i => rfl
        | node m o => simp [ih m o]
      rw [hargs]
      cases hinputs : allSome (fun (p : Str × Src V) =>
          match p.2 with
          | .val v => some (p.1, v)
          | .iface i => (iface i).map fun v => (p.1, v)
          | .node m o => (evalNode sem₂ g iface fuel m o).map fun v => (p.1, v)) nd.ins with
      | none => rfl
      | some args => exact hsem nd.op args out

/-- If two graph lists resolve every node name to the same declaration, their
fuel-bounded evaluations agree. This lets graph rewrites be proved by showing
that they preserve name lookup and then discharging the changed call sites. -/
theorem evalNode_graph_congruent (sem : Sem V) (g₁ g₂ : List (GNode V))
    (iface : Str → Option V)
    (hfind : ∀ n, findNode g₁ n = findNode g₂ n) :
    ∀ fuel n out, evalNode sem g₁ iface fuel n out = evalNode sem g₂ iface fuel n out := by
  intro fuel
  induction fuel with
  | zero => intro n out; rfl
  | succ fuel ih =>
    intro n out
    simp only [evalNode]
    rw [hfind n]
    cases hnode : findNode g₂ n with
    | none => rfl
    | some nd =>
      simp only
      have hargs :
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o => (evalNode sem g₁ iface fuel m o).map fun v => (p.1, v)) nd.ins =
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o => (evalNode sem g₂ iface fuel m o).map fun v => (p.1, v)) nd.ins := by
        apply allSome_congruent
        intro p
        cases hp : p.2 with
        | val v => rfl
        | iface i => rfl
        | node m o => simp [ih m o]
      rw [hargs]

/-- If two interface environments bind every name to the same value, graph
outputs agree. Interface substitution is the part of nodegraph inlining that
rebinds implementation `interfacename` ports to the caller's inputs. -/
theorem evalNode_iface_congruent (sem : Sem V) (g : List (GNode V))
    (iface₁ iface₂ : Str → Option V)
    (hiface : ∀ n, iface₁ n = iface₂ n) :
    ∀ fuel n out, evalNode sem g iface₁ fuel n out = evalNode sem g iface₂ fuel n out := by
  intro fuel
  induction fuel with
  | zero => intro n out; rfl
  | succ fuel ih =>
    intro n out
    simp only [evalNode]
    cases hnode : findNode g n with
    | none => rfl
    | some nd =>
      simp only
      have hargs :
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface₁ i).map fun v => (p.1, v)
            | .node m o => (evalNode sem g iface₁ fuel m o).map fun v => (p.1, v)) nd.ins =
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface₂ i).map fun v => (p.1, v)
            | .node m o => (evalNode sem g iface₂ fuel m o).map fun v => (p.1, v)) nd.ins := by
        apply allSome_congruent
        intro p
        cases hp : p.2 with
        | val v => rfl
        | iface i => simp [hiface i]
        | node m o => simp [ih m o]
      rw [hargs]

/-- Rename node references while leaving values, outputs, and interface names unchanged. -/
def renameSrc (f : Str → Str) : Src V → Src V
  | .val v => .val v
  | .node n out => .node (f n) out
  | .iface n => .iface n

def renameBinding (f : Str → Str) (p : Str × Src V) : Str × Src V :=
  (p.1, renameSrc f p.2)

def renameGNode (f : Str → Str) (nd : GNode V) : GNode V :=
  { nd with name := f nd.name, ins := nd.ins.map (renameBinding f) }

def renameGraph (f : Str → Str) (g : List (GNode V)) : List (GNode V) :=
  g.map (renameGNode f)

/-- Replace graph interface references whose call-site values are already known. Unbound
interfaces stay explicit so the enclosing interface environment can still supply them. -/
def bindIfaceSrc (bound : Str → Option V) : Src V → Src V
  | .val v => .val v
  | .node n out => .node n out
  | .iface n => match bound n with
    | some v => .val v
    | none => .iface n

def bindIfaceBinding (bound : Str → Option V) (p : Str × Src V) : Str × Src V :=
  (p.1, bindIfaceSrc bound p.2)

def bindIfaceGNode (bound : Str → Option V) (nd : GNode V) : GNode V :=
  { nd with ins := nd.ins.map (bindIfaceBinding bound) }

def bindIfaceGraph (bound : Str → Option V) (g : List (GNode V)) : List (GNode V) :=
  g.map (bindIfaceGNode bound)

/-- Replace implementation interface references with their original caller sources. Unlike
`bindIfaceSrc`, this keeps node and interface connections intact instead of evaluating them to
constants. -/
def bindIfaceSourceSrc (bound : Str → Option (Src V)) : Src V → Src V
  | .val v => .val v
  | .node n out => .node n out
  | .iface n => (bound n).getD (.iface n)

def bindIfaceSourceBinding (bound : Str → Option (Src V))
    (p : Str × Src V) : Str × Src V :=
  (p.1, bindIfaceSourceSrc bound p.2)

def bindIfaceSourceGNode (bound : Str → Option (Src V)) (nd : GNode V) : GNode V :=
  { nd with ins := nd.ins.map (bindIfaceSourceBinding bound) }

def bindIfaceSourceGraph (bound : Str → Option (Src V))
    (g : List (GNode V)) : List (GNode V) :=
  g.map (bindIfaceSourceGNode bound)

/-- Namespace body-local node references and replace the body's interface sources with caller
sources. The order matters: caller sources keep their caller-scope names. -/
def renameBindIfaceSourceSrc (f : Str → Str) (bound : Str → Option (Src V))
    (src : Src V) : Src V :=
  bindIfaceSourceSrc bound (renameSrc f src)

def renameBindIfaceSourceBinding (f : Str → Str) (bound : Str → Option (Src V))
    (p : Str × Src V) : Str × Src V :=
  (p.1, renameBindIfaceSourceSrc f bound p.2)

def renameBindIfaceSourceGNode (f : Str → Str) (bound : Str → Option (Src V))
    (nd : GNode V) : GNode V :=
  { nd with name := f nd.name, ins := nd.ins.map (renameBindIfaceSourceBinding f bound) }

/-- Resolve an implementation interface name to the source bound to the mapped call input.
Unmapped or absent inputs remain interface references in the flattened graph. -/
def graphCallSourceMap (interfaceMap : List (Str × Str))
    (callInputs : List (Str × Src V)) : Str → Option (Src V) := fun ifaceName =>
  match interfaceMap.lookup ifaceName with
  | none => none
  | some inputName => callInputs.lookup inputName

def mergeIface (bound iface : Str → Option V) (n : Str) : Option V :=
  match bound n with
  | some v => some v
  | none => iface n

/-- Redirect references to one graph-defined call to the namespaced implementation output. -/
def rewriteCallSrc (call replacement : Str) : Src V → Src V
  | .val v => .val v
  | .iface n => .iface n
  | .node n out => if n == call then .node replacement out else .node n out

def rewriteCallBinding (call replacement : Str) (p : Str × Src V) : Str × Src V :=
  (p.1, rewriteCallSrc call replacement p.2)

def rewriteCallGNode (call replacement : Str) (nd : GNode V) : GNode V :=
  { nd with ins := nd.ins.map (rewriteCallBinding call replacement) }

def removeCallNode (call : Str) (g : List (GNode V)) : List (GNode V) :=
  g.filter fun nd => !(nd.name == call)

def rewriteCallSiteGraph (call replacement : Str) (g : List (GNode V)) : List (GNode V) :=
  (removeCallNode call g).map (rewriteCallGNode call replacement)

theorem findNode_map_preserve_name (g : List (GNode V)) (f : GNode V → GNode V)
    (hname : ∀ nd, (f nd).name = nd.name) (n : Str) :
    findNode (g.map f) n = (findNode g n).map f := by
  simp only [findNode, List.find?_map, Function.comp_def]
  have hpred : (fun nd : GNode V => (f nd).name == n) =
      (fun nd => nd.name == n) := by
    funext nd
    rw [hname nd]
  rw [hpred]

private theorem allSome_map_eq {α β γ : Type} (f : α → β)
    (lhs : β → Option γ) (rhs : α → Option γ)
    (h : ∀ x, lhs (f x) = rhs x) :
    ∀ xs, allSome lhs (xs.map f) = allSome rhs xs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, allSome]
    rw [h x, ih]

/-- Evaluation commutes with consistent node namespacing. The lookup premise makes the
no-collision condition explicit: each renamed lookup must resolve to the renamed original node.
The result is the name-remapping simulation needed when implementation nodes are inserted into
an enclosing graph under a fresh namespace. -/
theorem evalNode_rename_congruent (sem : Sem V) (g : List (GNode V))
    (f : Str → Str) (iface : Str → Option V)
    (hlookup : ∀ n, findNode (renameGraph f g) (f n) =
      (findNode g n).map (renameGNode f)) :
    ∀ fuel n out,
      evalNode sem (renameGraph f g) iface fuel (f n) out =
        evalNode sem g iface fuel n out := by
  intro fuel
  induction fuel with
  | zero => intro n out; rfl
  | succ fuel ih =>
    intro n out
    simp only [evalNode]
    rw [hlookup n]
    cases hfind : findNode g n with
    | none => simp
    | some nd =>
      simp only [Option.map_some, renameGNode]
      have hargs :
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o =>
                (evalNode sem (renameGraph f g) iface fuel m o).map fun v => (p.1, v))
            (nd.ins.map (renameBinding f)) =
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o =>
                (evalNode sem g iface fuel m o).map fun v => (p.1, v)) nd.ins := by
        apply allSome_map_eq (renameBinding f)
        intro p
        cases p with
        | mk name src =>
          cases src with
          | val v => rfl
          | iface i => rfl
          | node m o => simp [renameBinding, renameSrc, ih m o]
      rw [hargs]

/-- Evaluate a namespaced body inside any containing graph, provided its renamed lookups
resolve to the copied declarations. This supports evaluation after the body has been appended to
caller nodes. -/
theorem evalNode_rename_into_congruent (sem : Sem V) (g flat : List (GNode V))
    (f : Str → Str) (iface : Str → Option V)
    (hlookup : ∀ n, findNode flat (f n) =
      (findNode g n).map (renameGNode f)) :
    ∀ fuel n out,
      evalNode sem flat iface fuel (f n) out = evalNode sem g iface fuel n out := by
  intro fuel
  induction fuel with
  | zero => intro n out; rfl
  | succ fuel ih =>
    intro n out
    simp only [evalNode]
    rw [hlookup n]
    cases hfind : findNode g n with
    | none => simp
    | some nd =>
      simp only [Option.map_some, renameGNode]
      have hargs :
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o =>
                (evalNode sem flat iface fuel m o).map fun v => (p.1, v))
            (nd.ins.map (renameBinding f)) =
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o =>
                (evalNode sem g iface fuel m o).map fun v => (p.1, v)) nd.ins := by
        apply allSome_map_eq (renameBinding f)
        intro p
        cases p with
        | mk name src =>
          cases src with
          | val v => rfl
          | iface i => rfl
          | node m o => simp [renameBinding, renameSrc, ih m o]
      rw [hargs]

/-- Binding a subset of graph interface values preserves evaluation when those inputs are
replaced by constants. The unbound interface names continue to use the supplied environment. -/
theorem evalNode_bindIface_congruent (sem : Sem V) (g : List (GNode V))
    (bound iface : Str → Option V) :
    ∀ fuel n out,
      evalNode sem (bindIfaceGraph bound g) iface fuel n out =
        evalNode sem g (mergeIface bound iface) fuel n out := by
  intro fuel
  induction fuel with
  | zero => intro n out; rfl
  | succ fuel ih =>
    intro n out
    simp only [evalNode]
    have hfind : findNode (bindIfaceGraph bound g) n =
        (findNode g n).map (bindIfaceGNode bound) :=
      findNode_map_preserve_name g (bindIfaceGNode bound) (by intro nd; rfl) n
    rw [hfind]
    cases hnode : findNode g n with
    | none => rfl
    | some nd =>
      simp only [Option.map_some, bindIfaceGNode]
      have hargs :
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o =>
                (evalNode sem (bindIfaceGraph bound g) iface fuel m o).map fun v => (p.1, v))
            (nd.ins.map (bindIfaceBinding bound)) =
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (mergeIface bound iface i).map fun v => (p.1, v)
            | .node m o =>
                (evalNode sem g (mergeIface bound iface) fuel m o).map fun v => (p.1, v))
            nd.ins := by
        apply allSome_map_eq (bindIfaceBinding bound)
        intro p
        cases p with
        | mk name src =>
          cases src with
          | val v => rfl
          | iface i =>
            cases hb : bound i <;>
              simp [bindIfaceBinding, bindIfaceSrc, mergeIface, hb]
          | node m o => simp [bindIfaceBinding, bindIfaceSrc, ih m o]
      rw [hargs]

/-- Inlining a graph body after its call-site inputs have been evaluated preserves each body
output. The lookup premise is the freshness condition for the copied node namespace. This is the
body simulation used by flattening; rewriting caller nodes that reference the call site is a
separate step. -/
theorem evalNode_inlineIface_congruent (sem : Sem V) (g : List (GNode V))
    (f : Str → Str) (bound iface : Str → Option V)
    (hlookup : ∀ n,
      findNode (renameGraph f (bindIfaceGraph bound g)) (f n) =
        (findNode (bindIfaceGraph bound g) n).map (renameGNode f)) :
    ∀ fuel n out,
      evalNode sem (renameGraph f (bindIfaceGraph bound g)) iface fuel (f n) out =
        evalNode sem g (mergeIface bound iface) fuel n out := by
  intro fuel n out
  calc
    evalNode sem (renameGraph f (bindIfaceGraph bound g)) iface fuel (f n) out =
        evalNode sem (bindIfaceGraph bound g) iface fuel n out :=
      evalNode_rename_congruent sem (bindIfaceGraph bound g) f iface hlookup fuel n out
    _ = evalNode sem g (mergeIface bound iface) fuel n out :=
      evalNode_bindIface_congruent sem g bound iface fuel n out

/-- Rewriting caller references preserves every non-call output, provided the call output is
already simulated by the copied implementation output. `hlookup` states that ordinary caller
nodes still resolve to their rewritten declarations in the combined graph. -/
theorem evalNode_callSite_rewrite_congruent (sem : Sem V) (caller flat : List (GNode V))
    (iface : Str → Option V) (call replacement : Str)
    (hlookup : ∀ n, n ≠ call →
      findNode (rewriteCallSiteGraph call replacement caller ++ flat) n =
        (findNode caller n).map (rewriteCallGNode call replacement))
    (hcall : ∀ fuel out,
      evalNode sem caller iface fuel call out =
        evalNode sem (rewriteCallSiteGraph call replacement caller ++ flat)
          iface fuel replacement out) :
    ∀ fuel n out, n ≠ call →
      evalNode sem (rewriteCallSiteGraph call replacement caller ++ flat) iface fuel n out =
        evalNode sem caller iface fuel n out := by
  intro fuel
  induction fuel with
  | zero => intro n out hnc; rfl
  | succ fuel ih =>
    intro n out hnc
    simp only [evalNode]
    rw [hlookup n hnc]
    cases hnode : findNode caller n with
    | none => rfl
    | some nd =>
      simp only [Option.map_some, rewriteCallGNode]
      have hargs :
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o =>
                (evalNode sem (rewriteCallSiteGraph call replacement caller ++ flat)
                  iface fuel m o).map fun v => (p.1, v))
            (nd.ins.map (rewriteCallBinding call replacement)) =
          allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o =>
                (evalNode sem caller iface fuel m o).map fun v => (p.1, v)) nd.ins := by
        apply allSome_map_eq (rewriteCallBinding call replacement)
        intro p
        cases p with
        | mk name src =>
          cases src with
          | val v => rfl
          | iface i => rfl
          | node m o =>
            by_cases hmc : m = call
            · subst m
              simp [rewriteCallBinding, rewriteCallSrc, hcall fuel o]
            · simp [rewriteCallBinding, rewriteCallSrc, hmc, ih m o hmc]
      rw [hargs]

/-- A single-call flattening transformation: remove the graph-call declaration, redirect
caller references to its replacement output, then append the bound implementation body under a
fresh namespace. -/
def flattenCall (call replacement : Str) (f : Str → Str) (bound : Str → Option V)
    (caller body : List (GNode V)) : List (GNode V) :=
  rewriteCallSiteGraph call replacement caller ++ renameGraph f (bindIfaceGraph bound body)

/-- Flatten a graph call while preserving each call input's original source connection. The body
is first namespaced, then its mapped interface inputs are replaced with the caller's literal,
interface, or node-port sources. -/
def flattenCallSources (call replacement : Str) (f : Str → Str)
    (interfaceMap : List (Str × Str)) (callInputs : List (Str × Src V))
    (caller body : List (GNode V)) : List (GNode V) :=
  rewriteCallSiteGraph call replacement caller ++
    bindIfaceSourceGraph (graphCallSourceMap interfaceMap callInputs) (renameGraph f body)

/-- The copied body keeps its output when evaluated inside the graph produced by flattening. The
lookup premise prevents caller nodes from shadowing the namespaced implementation nodes. -/
theorem evalNode_inlineIface_into_congruent (sem : Sem V) (body flat : List (GNode V))
    (f : Str → Str) (bound iface : Str → Option V)
    (hlookup : ∀ n, findNode flat (f n) =
      (findNode (bindIfaceGraph bound body) n).map (renameGNode f)) :
    ∀ fuel n out,
      evalNode sem flat iface fuel (f n) out =
        evalNode sem body (mergeIface bound iface) fuel n out := by
  intro fuel n out
  calc
    evalNode sem flat iface fuel (f n) out =
        evalNode sem (bindIfaceGraph bound body) iface fuel n out :=
      evalNode_rename_into_congruent sem (bindIfaceGraph bound body) flat f iface hlookup
        fuel n out
    _ = evalNode sem body (mergeIface bound iface) fuel n out :=
      evalNode_bindIface_congruent sem body bound iface fuel n out

/-- The denotation of a node output: the value some amount of fuel produces. -/
def Denotes (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V) (n out : Str) (v : V) :
    Prop :=
  ∃ fuel, evalNode sem g iface fuel n out = some v

/-- A graph output denotes a value when its connected source does. -/
def DenotesGraphOutput (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (outputs : List (GOutput V)) (name : Str) (v : V) : Prop :=
  ∃ fuel, evalGraphOutput sem g iface outputs fuel name = some v

/-- A named graph output connected to a node port has exactly that node-port denotation. -/
theorem DenotesGraphOutput_node_iff (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (outputs : List (GOutput V)) (name : Str)
    (output : GOutput V) (hfind : findGraphOutput outputs name = some output)
    (node port : Str) (hsrc : output.src = .node node port) (v : V) :
    DenotesGraphOutput sem g iface outputs name v ↔ Denotes sem g iface node port v := by
  constructor
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, by simpa [DenotesGraphOutput, evalGraphOutput, hfind, evalSource, hsrc] using h⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, by simpa [DenotesGraphOutput, evalGraphOutput, hfind, evalSource, hsrc] using h⟩

theorem allSome_mono {α β : Type} (f g : α → Option β) (l : List α) (r : List β)
    (hfg : ∀ a ∈ l, ∀ b, f a = some b → g a = some b) (h : allSome f l = some r) :
    allSome g l = some r := by
  induction l generalizing r with
  | nil => simpa [allSome] using h
  | cons a as ih =>
    simp only [allSome] at h ⊢
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hfs : allSome f as with
      | none => simp [hfa, hfs] at h
      | some bs =>
        simp only [hfa, hfs, Option.some.injEq] at h
        rw [hfg a List.mem_cons_self b hfa,
          ih bs (fun x hx => hfg x (List.mem_cons_of_mem _ hx)) hfs]
        simpa using h

/-- More fuel never changes a result already obtained. -/
theorem evalNode_succ (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V) :
    ∀ (fuel : Nat) (n out : Str) (v : V),
      evalNode sem g iface fuel n out = some v → evalNode sem g iface (fuel + 1) n out = some v
  | 0, _, _, _, h => by simp [evalNode] at h
  | fuel + 1, n, out, v, h => by
    rw [evalNode] at h ⊢
    cases hf : findNode g n with
    | none => simp [hf] at h
    | some nd =>
      simp only [hf] at h ⊢
      split at h
      · cases h
      · rename_i args hargs
        have := allSome_mono _ (fun (p : Str × Src V) =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o => (evalNode sem g iface (fuel + 1) m o).map fun v => (p.1, v))
          nd.ins args (by
            intro p _ b hb
            cases hp : p.2 with
            | val w => simpa [hp] using hb
            | iface i => simpa [hp] using hb
            | node m o =>
              simp only [hp, Option.map_eq_some_iff] at hb ⊢
              obtain ⟨w, hw, rfl⟩ := hb
              exact ⟨w, evalNode_succ sem g iface fuel m o w hw, rfl⟩) hargs
        simp only [this]
        exact h

theorem evalNode_le (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    {f f' : Nat} (hle : f ≤ f') (n out : Str) (v : V)
    (h : evalNode sem g iface f n out = some v) : evalNode sem g iface f' n out = some v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact evalNode_succ sem g iface _ n out v ih


def evalSourceBinding (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (fuel : Nat) (p : Str × Src V) : Option (Str × V) :=
  (evalSource sem g iface fuel p.2).map fun value => (p.1, value)

def evalSourceBindings (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (fuel : Nat) (ins : List (Str × Src V)) : Option (List (Str × V)) :=
  allSome (fun p => evalSourceBinding sem g iface fuel p) ins

theorem evalSourceBinding_raw (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (fuel : Nat) (p : Str × Src V) :
    evalSourceBinding sem g iface fuel p =
      match p.2 with
      | .val v => some (p.1, v)
      | .iface i => (iface i).map fun v => (p.1, v)
      | .node m o => (evalNode sem g iface fuel m o).map fun v => (p.1, v) := by
  cases p with
  | mk name src => cases src <;> rfl

theorem evalSource_succ (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (fuel : Nat) (src : Src V) (value : V)
    (h : evalSource sem g iface fuel src = some value) :
    evalSource sem g iface (fuel + 1) src = some value := by
  cases src with
  | val v => simpa [evalSource] using h
  | iface name => simpa [evalSource] using h
  | node name output =>
    simpa [evalSource] using evalNode_succ sem g iface fuel name output value h

theorem evalSource_le (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    {fuel fuel' : Nat} (hle : fuel ≤ fuel') (src : Src V) (value : V)
    (h : evalSource sem g iface fuel src = some value) :
    evalSource sem g iface fuel' src = some value := by
  induction hle with
  | refl => exact h
  | step _ ih => exact evalSource_succ sem g iface _ src value ih

/-- If every input that succeeds at one fuel has a denotation in another evaluator, the whole
finite input list succeeds there at a shared fuel. Fuel monotonicity lifts each input to the
maximum needed by the list. -/
theorem allSome_at_common_fuel {α β : Type} (old new : Nat → α → Option β)
    (xs : List α) (args : List β) (oldFuel : Nat)
    (hold : allSome (old oldFuel) xs = some args)
    (hden : ∀ a, a ∈ xs → ∀ b, old oldFuel a = some b → ∃ fuel, new fuel a = some b)
    (hmono : ∀ fuel fuel' a b, fuel ≤ fuel' → new fuel a = some b →
      new fuel' a = some b) :
    ∃ fuel, allSome (new fuel) xs = some args := by
  revert args hold hden
  induction xs with
  | nil =>
    intro args hold hden
    exact ⟨0, by simpa [allSome] using hold⟩
  | cons a xs ih =>
    intro args hold hden
    simp only [allSome] at hold
    cases hhead : old oldFuel a with
    | none => simp [hhead] at hold
    | some b =>
      cases htail : allSome (old oldFuel) xs with
      | none => simp [hhead, htail] at hold
      | some bs =>
        have hargs : b :: bs = args := by simpa [hhead, htail] using hold
        subst args
        obtain ⟨fuelHead, hHead⟩ := hden a List.mem_cons_self b hhead
        obtain ⟨fuelTail, hTail⟩ := ih bs htail
          (fun x hx value hxValue => hden x (List.mem_cons_of_mem _ hx) value hxValue)
        let common := max fuelHead fuelTail
        have hHead' : new common a = some b :=
          hmono fuelHead common a b (Nat.le_max_left _ _) hHead
        have hTail' : allSome (new common) xs = some bs := by
          apply allSome_mono (new fuelTail) (new common) xs bs
          · intro x hx value hxValue
            exact hmono fuelTail common x value (Nat.le_max_right _ _) hxValue
          · exact hTail
        exact ⟨common, by simp [allSome, hHead', hTail']⟩


/-- Forward simulation for a source-preserving copy of a graph body. Each implementation
interface source in the copied graph must denote the value supplied by the body interface
environment. Caller node sources may take more fuel than the body graph, so the proof lifts
successful inputs to a shared bound. -/
theorem evalNode_sourceBind_denotes_forward (sem : Sem V)
    (body flat : List (GNode V)) (iface : Str → Option V)
    (f : Str → Str) (bound : Str → Option (Src V)) (resolved : Str → Option V)
    (hlookup : ∀ n, findNode flat (f n) =
      (findNode body n).map (renameBindIfaceSourceGNode f bound))
    (hifaceSource : ∀ i value,
      DenotesSource sem flat iface (bindIfaceSourceSrc bound (.iface i)) value ↔
        mergeIface resolved iface i = some value) :
    ∀ fuel n out value,
      evalNode sem body (mergeIface resolved iface) fuel n out = some value →
        Denotes sem flat iface (f n) out value := by
  intro fuel
  induction fuel with
  | zero =>
    intro n out value h
    simp [evalNode] at h
  | succ fuel ih =>
    intro n out value h
    simp only [evalNode] at h
    cases hnode : findNode body n with
    | none => simp [hnode] at h
    | some nd =>
      simp only [hnode] at h
      have hinputEq :
          allSome (fun p =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (mergeIface resolved iface i).map fun v => (p.1, v)
            | .node m o =>
                (evalNode sem body (mergeIface resolved iface) fuel m o).map fun v => (p.1, v))
              nd.ins =
            allSome (fun p => evalSourceBinding sem body
              (mergeIface resolved iface) fuel p) nd.ins := by
        apply allSome_congruent
        intro p
        exact (evalSourceBinding_raw sem body (mergeIface resolved iface) fuel p).symm
      rw [hinputEq] at h
      let oldInput := fun k p =>
        evalSourceBinding sem body (mergeIface resolved iface) k p
      let newInput := fun k p =>
        evalSourceBinding sem flat iface k (renameBindIfaceSourceBinding f bound p)
      change (match allSome (oldInput fuel) nd.ins with
        | none => none
        | some args => sem nd.op args out) = some value at h
      cases hinputs : allSome (oldInput fuel) nd.ins with
      | none => simp [hinputs] at h
      | some args =>
        simp only [hinputs] at h
        have hdenInput : ∀ p, p ∈ nd.ins → ∀ pair,
            oldInput fuel p = some pair → ∃ k, newInput k p = some pair := by
          intro p _ pair hp
          have hp' : ∃ inputValue,
              evalSource sem body (mergeIface resolved iface) fuel p.2 = some inputValue ∧
                (p.1, inputValue) = pair := by
            apply Option.map_eq_some_iff.mp
            simpa [oldInput, evalSourceBinding] using hp
          obtain ⟨inputValue, hsource, hpair⟩ := hp'
          cases hsrc : p.2 with
          | val v =>
            have hsourceEq : v = inputValue := Option.some.inj (by
              simpa [evalSource, hsrc] using hsource)
            have hvalue : inputValue = v := hsourceEq.symm
            subst inputValue
            subst pair
            exact ⟨0, by
              simp only [newInput, evalSourceBinding, evalSource, bindIfaceSourceSrc,
                renameBindIfaceSourceBinding, renameBindIfaceSourceSrc, renameSrc, hsrc]
              rfl⟩
          | iface i =>
            have hvalue : mergeIface resolved iface i = some inputValue := by
              simpa [evalSource, hsrc] using hsource
            have hsourceDen : DenotesSource sem flat iface
                (bindIfaceSourceSrc bound (.iface i)) inputValue :=
              (hifaceSource i inputValue).mpr hvalue
            obtain ⟨k, hk⟩ := hsourceDen
            subst pair
            have hmapped : Option.map (fun v => (p.1, v))
                (evalSource sem flat iface k (bindIfaceSourceSrc bound (.iface i))) =
                some (p.1, inputValue) := by
              simp [hk]
            exact ⟨k, by
              simpa [newInput, evalSourceBinding, evalSource, bindIfaceSourceSrc,
                renameBindIfaceSourceBinding, renameBindIfaceSourceSrc, renameSrc, hsrc]
                using hmapped⟩
          | node m o =>
            have hbodyNode : evalNode sem body (mergeIface resolved iface) fuel m o =
                some inputValue := by
              simpa [evalSource, hsrc] using hsource
            obtain ⟨k, hk⟩ := ih m o inputValue hbodyNode
            subst pair
            have hmapped : Option.map (fun v => (p.1, v))
                (evalSource sem flat iface k (.node (f m) o)) =
                some (p.1, inputValue) := by
              simp [evalSource, hk]
            exact ⟨k, by
              simpa [newInput, evalSourceBinding, evalSource, bindIfaceSourceSrc,
                renameBindIfaceSourceBinding, renameBindIfaceSourceSrc, renameSrc, hsrc]
                using hmapped⟩
        have hmonoInput : ∀ k k' p pair, k ≤ k' →
            newInput k p = some pair → newInput k' p = some pair := by
          intro k k' p pair hle hp
          have hp' : ∃ inputValue,
              evalSource sem flat iface k (renameBindIfaceSourceBinding f bound p).2 =
                some inputValue ∧
                  ((renameBindIfaceSourceBinding f bound p).1, inputValue) = pair := by
            apply Option.map_eq_some_iff.mp
            simpa [newInput, evalSourceBinding] using hp
          obtain ⟨inputValue, hsource, hpair⟩ := hp'
          have hnext := evalSource_le sem flat iface hle
            (renameBindIfaceSourceBinding f bound p).2 inputValue hsource
          apply Option.map_eq_some_iff.mpr
          exact ⟨inputValue, hnext, by
            simpa [renameBindIfaceSourceBinding] using hpair⟩
        obtain ⟨newFuel, hinputsNew⟩ :=
          allSome_at_common_fuel oldInput newInput nd.ins args fuel hinputs
            hdenInput hmonoInput
        have htargetInputs :
            allSome (fun p => evalSourceBinding sem flat iface newFuel p)
              (renameBindIfaceSourceGNode f bound nd).ins = some args := by
          have hmap : allSome (fun p => evalSourceBinding sem flat iface newFuel p)
                (nd.ins.map (renameBindIfaceSourceBinding f bound)) =
              allSome (newInput newFuel) nd.ins := by
            apply allSome_map_eq (renameBindIfaceSourceBinding f bound)
              (evalSourceBinding sem flat iface newFuel) (newInput newFuel)
            intro p
            rfl
          simpa [newInput, renameBindIfaceSourceGNode] using hmap.trans hinputsNew
        have htargetInputsRaw :
            allSome (fun p =>
              match p.2 with
              | .val v => some (p.1, v)
              | .iface i => (iface i).map fun v => (p.1, v)
              | .node m o =>
                  (evalNode sem flat iface newFuel m o).map fun v => (p.1, v))
              (nd.ins.map (renameBindIfaceSourceBinding f bound)) = some args := by
          have hraw : allSome (fun p =>
                match p.2 with
                | .val v => some (p.1, v)
                | .iface i => (iface i).map fun v => (p.1, v)
                | .node m o =>
                    (evalNode sem flat iface newFuel m o).map fun v => (p.1, v))
              (nd.ins.map (renameBindIfaceSourceBinding f bound)) =
              allSome (fun p => evalSourceBinding sem flat iface newFuel p)
                (nd.ins.map (renameBindIfaceSourceBinding f bound)) := by
            apply allSome_congruent
            intro p
            exact (evalSourceBinding_raw sem flat iface newFuel p).symm
          rw [hraw]
          simpa [renameBindIfaceSourceGNode] using htargetInputs
        have hsem : sem nd.op args out = some value := h
        refine ⟨newFuel + 1, ?_⟩
        simp only [evalNode, hlookup n, hnode, Option.map_some,
          renameBindIfaceSourceGNode]
        rw [htargetInputsRaw]
        exact hsem

/-- Reverse simulation for a source-preserving copied graph body. The same interface-source
relation ensures that a successful caller source supplies exactly the interface value observed by
the original body. -/
theorem evalNode_sourceBind_denotes_reverse (sem : Sem V)
    (body flat : List (GNode V)) (iface : Str → Option V)
    (f : Str → Str) (bound : Str → Option (Src V)) (resolved : Str → Option V)
    (hlookup : ∀ n, findNode flat (f n) =
      (findNode body n).map (renameBindIfaceSourceGNode f bound))
    (hifaceSource : ∀ i value,
      DenotesSource sem flat iface (bindIfaceSourceSrc bound (.iface i)) value ↔
        mergeIface resolved iface i = some value) :
    ∀ fuel n out value,
      evalNode sem flat iface fuel (f n) out = some value →
        Denotes sem body (mergeIface resolved iface) n out value := by
  intro fuel
  induction fuel with
  | zero =>
    intro n out value h
    simp [evalNode] at h
  | succ fuel ih =>
    intro n out value h
    simp only [evalNode] at h
    cases hnode : findNode body n with
    | none =>
      rw [hlookup n, hnode] at h
      simp at h
    | some nd =>
      rw [hlookup n, hnode] at h
      simp only [Option.map_some] at h
      have hinputEq :
          allSome (fun p =>
            match p.2 with
            | .val v => some (p.1, v)
            | .iface i => (iface i).map fun v => (p.1, v)
            | .node m o =>
                (evalNode sem flat iface fuel m o).map fun v => (p.1, v))
              (renameBindIfaceSourceGNode f bound nd).ins =
            allSome (fun p => evalSourceBinding sem flat iface fuel p)
              (renameBindIfaceSourceGNode f bound nd).ins := by
        apply allSome_congruent
        intro p
        exact (evalSourceBinding_raw sem flat iface fuel p).symm
      rw [hinputEq] at h
      let oldInput := fun k p =>
        evalSourceBinding sem flat iface k (renameBindIfaceSourceBinding f bound p)
      let newInput := fun k p =>
        evalSourceBinding sem body (mergeIface resolved iface) k p
      cases hinputs : allSome (fun p => evalSourceBinding sem flat iface fuel p)
          (renameBindIfaceSourceGNode f bound nd).ins with
      | none => simp [hinputs] at h
      | some args =>
        simp only [hinputs] at h
        have hmap : allSome (oldInput fuel) nd.ins =
            allSome (fun p => evalSourceBinding sem flat iface fuel p)
              (renameBindIfaceSourceGNode f bound nd).ins := by
          have hmapped : allSome (fun p => evalSourceBinding sem flat iface fuel p)
                (nd.ins.map (renameBindIfaceSourceBinding f bound)) =
              allSome (oldInput fuel) nd.ins := by
            apply allSome_map_eq (renameBindIfaceSourceBinding f bound)
              (evalSourceBinding sem flat iface fuel) (oldInput fuel)
            intro p
            rfl
          simpa [oldInput, renameBindIfaceSourceGNode] using hmapped.symm
        have hinputsOld : allSome (oldInput fuel) nd.ins = some args := by
          rw [hmap]
          exact hinputs
        have hdenInput : ∀ p, p ∈ nd.ins → ∀ pair,
            oldInput fuel p = some pair → ∃ k, newInput k p = some pair := by
          intro p _ pair hp
          have hp' : ∃ inputValue,
              evalSource sem flat iface fuel
                (renameBindIfaceSourceSrc f bound p.2) = some inputValue ∧
                  (p.1, inputValue) = pair := by
            apply Option.map_eq_some_iff.mp
            simpa [oldInput, evalSourceBinding, renameBindIfaceSourceBinding] using hp
          obtain ⟨inputValue, hsource, hpair⟩ := hp'
          cases hsrc : p.2 with
          | val v =>
            have hsourceEq : v = inputValue := Option.some.inj (by
              simpa [evalSource, bindIfaceSourceSrc, renameBindIfaceSourceSrc,
                renameSrc, hsrc] using hsource)
            have hvalue : inputValue = v := hsourceEq.symm
            subst inputValue
            subst pair
            exact ⟨0, by simp [newInput, evalSourceBinding, evalSource, hsrc]⟩
          | iface i =>
            have hsourceDen : DenotesSource sem flat iface
                (bindIfaceSourceSrc bound (.iface i)) inputValue := ⟨fuel, by
                  simpa [renameBindIfaceSourceSrc, renameSrc, hsrc] using hsource⟩
            have hbodyIface := (hifaceSource i inputValue).mp hsourceDen
            subst pair
            exact ⟨0, by simp [newInput, evalSourceBinding, evalSource, hsrc, hbodyIface]⟩
          | node m o =>
            have hflatNode : evalNode sem flat iface fuel (f m) o =
                some inputValue := by
              simpa [evalSource, bindIfaceSourceSrc, renameBindIfaceSourceSrc, renameSrc, hsrc]
                using hsource
            obtain ⟨k, hk⟩ := ih m o inputValue hflatNode
            subst pair
            exact ⟨k, by
              simpa [newInput, evalSourceBinding, evalSource, hsrc] using
                (show Option.map (fun v => (p.1, v))
                    (evalNode sem body (mergeIface resolved iface) k m o) =
                    some (p.1, inputValue) from by simp [hk])⟩
        have hmonoInput : ∀ k k' p pair, k ≤ k' →
            newInput k p = some pair → newInput k' p = some pair := by
          intro k k' p pair hle hp
          have hp' : ∃ inputValue,
              evalSource sem body (mergeIface resolved iface) k p.2 = some inputValue ∧
                (p.1, inputValue) = pair := by
            apply Option.map_eq_some_iff.mp
            simpa [newInput, evalSourceBinding] using hp
          obtain ⟨inputValue, hsource, hpair⟩ := hp'
          have hnext := evalSource_le sem body (mergeIface resolved iface) hle
            p.2 inputValue hsource
          apply Option.map_eq_some_iff.mpr
          exact ⟨inputValue, hnext, hpair⟩
        obtain ⟨newFuel, hinputsNew⟩ :=
          allSome_at_common_fuel oldInput newInput nd.ins args fuel hinputsOld
            hdenInput hmonoInput
        have hbodyInputs :
            allSome (fun p =>
              match p.2 with
              | .val v => some (p.1, v)
              | .iface i => (mergeIface resolved iface i).map fun v => (p.1, v)
              | .node m o =>
                  (evalNode sem body (mergeIface resolved iface) newFuel m o).map
                    fun v => (p.1, v)) nd.ins = some args := by
          have hmapBody : allSome (fun p =>
                match p.2 with
                | .val v => some (p.1, v)
                | .iface i => (mergeIface resolved iface i).map fun v => (p.1, v)
                | .node m o =>
                    (evalNode sem body (mergeIface resolved iface) newFuel m o).map
                      fun v => (p.1, v)) nd.ins =
              allSome (newInput newFuel) nd.ins := by
            apply allSome_congruent
            intro p
            exact (evalSourceBinding_raw sem body (mergeIface resolved iface) newFuel p).symm
          rw [hmapBody]
          exact hinputsNew
        have hsem : sem nd.op args out = some value := by
          simpa [renameBindIfaceSourceGNode] using h
        refine ⟨newFuel + 1, ?_⟩
        simp only [evalNode, hnode]
        rw [hbodyInputs]
        exact hsem

/-- Denotation equivalence for a namespaced body whose mapped interface inputs remain connected
to caller sources. The source-denotation premise is the semantic contract for each mapped
interface; unlike value-bound flattening, no input source is prematurely reduced to a literal. -/
theorem Denotes_inlineIfaceSources_into_congruent (sem : Sem V)
    (body flat : List (GNode V)) (iface : Str → Option V)
    (f : Str → Str) (bound : Str → Option (Src V)) (resolved : Str → Option V)
    (hlookup : ∀ n, findNode flat (f n) =
      (findNode body n).map (renameBindIfaceSourceGNode f bound))
    (hifaceSource : ∀ i value,
      DenotesSource sem flat iface (bindIfaceSourceSrc bound (.iface i)) value ↔
        mergeIface resolved iface i = some value)
    (n out : Str) (v : V) :
    Denotes sem flat iface (f n) out v ↔
      Denotes sem body (mergeIface resolved iface) n out v := by
  constructor
  · rintro ⟨fuel, h⟩
    exact evalNode_sourceBind_denotes_reverse sem body flat iface f bound resolved
      hlookup hifaceSource fuel n out v h
  · rintro ⟨fuel, h⟩
    exact evalNode_sourceBind_denotes_forward sem body flat iface f bound resolved
      hlookup hifaceSource fuel n out v h

/-- A successful source evaluation of a caller output still has a denotation after replacing a
graph call by its copied implementation. The call output need only agree as a denotation: the
implementation may require more fuel than the single call node did. -/
theorem evalNode_callSite_rewrite_denotes_forward (sem : Sem V)
    (caller target : List (GNode V)) (iface : Str → Option V) (call replacement : Str)
    (hlookup : ∀ n nd, n ≠ call → findNode caller n = some nd →
      findNode target n = some (rewriteCallGNode call replacement nd))
    (hcall : ∀ out v, Denotes sem caller iface call out v →
      Denotes sem target iface replacement out v) :
    ∀ fuel n out, n ≠ call → ∀ v,
      evalNode sem caller iface fuel n out = some v →
        Denotes sem target iface n out v := by
  intro fuel
  induction fuel with
  | zero =>
    intro n out hnc v h
    simp [evalNode] at h
  | succ fuel ih =>
    intro n out hnc v h
    simp only [evalNode] at h
    cases hnode : findNode caller n with
    | none => simp [hnode] at h
    | some nd =>
      simp only [hnode] at h
      cases hinputs : allSome (fun (p : Str × Src V) =>
          match p.2 with
          | .val w => some (p.1, w)
          | .iface i => (iface i).map fun w => (p.1, w)
          | .node m o =>
              (evalNode sem caller iface fuel m o).map fun w => (p.1, w)) nd.ins with
      | none => simp [hinputs] at h
      | some args =>
        simp only [hinputs] at h
        let oldInput := fun (k : Nat) (p : Str × Src V) =>
          match p.2 with
          | .val w => some (p.1, w)
          | .iface i => (iface i).map fun w => (p.1, w)
          | .node m o => (evalNode sem caller iface k m o).map fun w => (p.1, w)
        let newInput := fun (k : Nat) (p : Str × Src V) =>
          match rewriteCallSrc call replacement p.2 with
          | .val w => some (p.1, w)
          | .iface i => (iface i).map fun w => (p.1, w)
          | .node m o => (evalNode sem target iface k m o).map fun w => (p.1, w)
        have hinputsOld : allSome (oldInput fuel) nd.ins = some args := by
          simpa [oldInput] using hinputs
        have hdenInput : ∀ p, p ∈ nd.ins → ∀ value, oldInput fuel p = some value →
            ∃ k, newInput k p = some value := by
          intro p _ value hp
          cases hsrc : p.2 with
          | val w =>
            have hp' : value = (p.1, w) :=
              (Option.some.inj (by simpa [oldInput, hsrc] using hp)).symm
            subst value
            exact ⟨0, by simp [newInput, hsrc, rewriteCallSrc]⟩
          | iface i =>
            cases hiv : iface i with
            | none => simp [oldInput, hsrc, hiv] at hp
            | some w =>
              have hp' : value = (p.1, w) :=
                (Option.some.inj (by simpa [oldInput, hsrc, hiv] using hp)).symm
              subst value
              exact ⟨0, by simp [newInput, hsrc, hiv, rewriteCallSrc]⟩
          | node m o =>
            cases hvalue : evalNode sem caller iface fuel m o with
            | none => simp [oldInput, hsrc, hvalue] at hp
            | some w =>
              have hp' : value = (p.1, w) :=
                (Option.some.inj (by simpa [oldInput, hsrc, hvalue] using hp)).symm
              subst value
              by_cases hm : m = call
              · subst m
                obtain ⟨k, hk⟩ := hcall o w ⟨fuel, hvalue⟩
                exact ⟨k, by simp [newInput, hsrc, rewriteCallSrc, hk]⟩
              · obtain ⟨k, hk⟩ := ih m o hm w hvalue
                exact ⟨k, by simp [newInput, hsrc, rewriteCallSrc, hm, hk]⟩
        have hmonoInput : ∀ k k' p value, k ≤ k' →
            newInput k p = some value → newInput k' p = some value := by
          intro k k' p value hle hp
          cases hsrc : p.2 with
          | val w => simpa [newInput, hsrc, rewriteCallSrc] using hp
          | iface i => simpa [newInput, hsrc, rewriteCallSrc] using hp
          | node m o =>
            by_cases hm : m = call
            · subst m
              have hp' : ∃ w, evalNode sem target iface k replacement o = some w ∧
                  (p.1, w) = value := by
                apply Option.map_eq_some_iff.mp
                simpa [newInput, hsrc, rewriteCallSrc] using hp
              obtain ⟨w, hw, hpair⟩ := hp'
              have hnext := evalNode_le sem target iface hle replacement o w hw
              have hmapped : Option.map (fun w => (p.1, w))
                  (evalNode sem target iface k' replacement o) = some value := by
                rw [hpair.symm]
                exact Option.map_eq_some_iff.mpr ⟨w, hnext, rfl⟩
              simpa [newInput, hsrc, rewriteCallSrc] using hmapped
            · have hp' : ∃ w, evalNode sem target iface k m o = some w ∧
                  (p.1, w) = value := by
                apply Option.map_eq_some_iff.mp
                simpa [newInput, hsrc, rewriteCallSrc, hm] using hp
              obtain ⟨w, hw, hpair⟩ := hp'
              have hnext := evalNode_le sem target iface hle m o w hw
              have hmapped : Option.map (fun w => (p.1, w))
                  (evalNode sem target iface k' m o) = some value := by
                rw [hpair.symm]
                exact Option.map_eq_some_iff.mpr ⟨w, hnext, rfl⟩
              simpa [newInput, hsrc, rewriteCallSrc, hm] using hmapped
        obtain ⟨newFuel, hinputsNew⟩ :=
          allSome_at_common_fuel oldInput newInput nd.ins args fuel hinputsOld
            hdenInput hmonoInput
        have hmap : allSome (fun (p : Str × Src V) =>
            match p.2 with
            | .val w => some (p.1, w)
            | .iface i => (iface i).map fun w => (p.1, w)
            | .node m o =>
                (evalNode sem target iface newFuel m o).map fun w => (p.1, w))
            (nd.ins.map (rewriteCallBinding call replacement)) =
            allSome (newInput newFuel) nd.ins := by
          calc
            _ = allSome (fun p =>
                (match (rewriteCallBinding call replacement p).2 with
                | .val w => some ((rewriteCallBinding call replacement p).1, w)
                | .iface i => (iface i).map fun w => ((rewriteCallBinding call replacement p).1, w)
                | .node m o => (evalNode sem target iface newFuel m o).map
                    fun w => ((rewriteCallBinding call replacement p).1, w))) nd.ins := by
                  apply allSome_map_eq (rewriteCallBinding call replacement)
                  intro p
                  rfl
            _ = allSome (newInput newFuel) nd.ins := by
                  apply allSome_congruent
                  intro p
                  cases p with
                  | mk name src =>
                    cases src <;>
                      simp [newInput, rewriteCallBinding, rewriteCallSrc]
        have hfindTarget : findNode target n =
            some (rewriteCallGNode call replacement nd) := hlookup n nd hnc hnode
        refine ⟨newFuel + 1, ?_⟩
        rw [evalNode, hfindTarget]
        simp only [rewriteCallGNode]
        rw [hmap]
        rw [hinputsNew]
        simpa [rewriteCallGNode] using h

/-- Reverse simulation for well-formed caller dependencies. Every ordinary node reference in a
caller declaration must resolve in that caller graph; references to the removed call are handled
by the denotational call-output contract. -/
theorem evalNode_callSite_rewrite_denotes_reverse (sem : Sem V)
    (caller target : List (GNode V)) (iface : Str → Option V) (call replacement : Str)
    (hlookup : ∀ n nd, n ≠ call → findNode caller n = some nd →
      findNode target n = some (rewriteCallGNode call replacement nd))
    (hclosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = call ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (hcall : ∀ out v, Denotes sem caller iface call out v ↔
      Denotes sem target iface replacement out v) :
    ∀ fuel n out, n ≠ call → ∀ nd, findNode caller n = some nd → ∀ v,
      evalNode sem target iface fuel n out = some v →
        Denotes sem caller iface n out v := by
  intro fuel
  induction fuel with
  | zero =>
    intro n out hnc nd hnode v h
    simp [evalNode] at h
  | succ fuel ih =>
    intro n out hnc nd hnode v h
    simp only [evalNode] at h
    rw [hlookup n nd hnc hnode] at h
    simp only [rewriteCallGNode] at h
    cases hinputsTarget : allSome (fun (p : Str × Src V) =>
        match p.2 with
        | .val w => some (p.1, w)
        | .iface i => (iface i).map fun w => (p.1, w)
        | .node m o =>
            (evalNode sem target iface fuel m o).map fun w => (p.1, w))
        (nd.ins.map (rewriteCallBinding call replacement)) with
    | none => simp [hinputsTarget] at h
    | some args =>
      simp only [hinputsTarget] at h
      let oldInput := fun (k : Nat) (p : Str × Src V) =>
        match rewriteCallSrc call replacement p.2 with
        | .val w => some (p.1, w)
        | .iface i => (iface i).map fun w => (p.1, w)
        | .node m o => (evalNode sem target iface k m o).map fun w => (p.1, w)
      let newInput := fun (k : Nat) (p : Str × Src V) =>
        match p.2 with
        | .val w => some (p.1, w)
        | .iface i => (iface i).map fun w => (p.1, w)
        | .node m o => (evalNode sem caller iface k m o).map fun w => (p.1, w)
      have hmap : allSome (fun (p : Str × Src V) =>
          match p.2 with
          | .val w => some (p.1, w)
          | .iface i => (iface i).map fun w => (p.1, w)
          | .node m o =>
              (evalNode sem target iface fuel m o).map fun w => (p.1, w))
          (nd.ins.map (rewriteCallBinding call replacement)) =
          allSome (oldInput fuel) nd.ins := by
        calc
          _ = allSome (fun p =>
              (match (rewriteCallBinding call replacement p).2 with
              | .val w => some ((rewriteCallBinding call replacement p).1, w)
              | .iface i => (iface i).map fun w => ((rewriteCallBinding call replacement p).1, w)
              | .node m o => (evalNode sem target iface fuel m o).map
                  fun w => ((rewriteCallBinding call replacement p).1, w))) nd.ins := by
                apply allSome_map_eq (rewriteCallBinding call replacement)
                intro p
                rfl
          _ = allSome (oldInput fuel) nd.ins := by
                apply allSome_congruent
                intro p
                cases p with
                | mk name src =>
                  cases src <;>
                    simp [oldInput, rewriteCallBinding, rewriteCallSrc]
      have hinputsOld : allSome (oldInput fuel) nd.ins = some args := by
        rw [← hmap]
        exact hinputsTarget
      have hmem : nd ∈ caller := by
        exact List.mem_of_find?_eq_some hnode
      have hdenInput : ∀ p, p ∈ nd.ins → ∀ value, oldInput fuel p = some value →
          ∃ k, newInput k p = some value := by
        intro p hpMem value hp
        cases hsrc : p.2 with
        | val w =>
          have hp' : value = (p.1, w) :=
            (Option.some.inj (by simpa [oldInput, hsrc, rewriteCallSrc] using hp)).symm
          subst value
          exact ⟨0, by simp [newInput, hsrc]⟩
        | iface i =>
          cases hiv : iface i with
          | none => simp [oldInput, hsrc, hiv, rewriteCallSrc] at hp
          | some w =>
            have hp' : value = (p.1, w) :=
              (Option.some.inj (by simpa [oldInput, hsrc, hiv, rewriteCallSrc] using hp)).symm
            subst value
            exact ⟨0, by simp [newInput, hsrc, hiv]⟩
        | node m o =>
          have hdep := hclosed nd hmem p hpMem
          simp only [hsrc] at hdep
          by_cases hm : m = call
          · subst m
            cases hvalue : evalNode sem target iface fuel replacement o with
            | none => simp [oldInput, hsrc, rewriteCallSrc, hvalue] at hp
            | some w =>
              have hp' : value = (p.1, w) :=
                (Option.some.inj (by simpa [oldInput, hsrc, rewriteCallSrc, hvalue] using hp)).symm
              subst value
              obtain ⟨k, hk⟩ := (hcall o w).mpr ⟨fuel, hvalue⟩
              exact ⟨k, by simp [newInput, hsrc, hk]⟩
          · have hdecl : ∃ md, findNode caller m = some md := by
              rcases hdep with hcall' | hdecl
              · exact (hm hcall').elim
              · exact hdecl
            obtain ⟨md, hmd⟩ := hdecl
            cases hvalue : evalNode sem target iface fuel m o with
            | none => simp [oldInput, hsrc, rewriteCallSrc, hm, hvalue] at hp
            | some w =>
              have hp' : value = (p.1, w) :=
                (Option.some.inj (by simpa [oldInput, hsrc, rewriteCallSrc, hm, hvalue] using hp)).symm
              subst value
              obtain ⟨k, hk⟩ := ih m o hm md hmd w hvalue
              exact ⟨k, by simp [newInput, hsrc, hk]⟩
      have hmonoInput : ∀ k k' p value, k ≤ k' →
          newInput k p = some value → newInput k' p = some value := by
        intro k k' p value hle hp
        cases hsrc : p.2 with
        | val w => simpa [newInput, hsrc] using hp
        | iface i => simpa [newInput, hsrc] using hp
        | node m o =>
          have hp' : ∃ w, evalNode sem caller iface k m o = some w ∧
              (p.1, w) = value := by
            apply Option.map_eq_some_iff.mp
            simpa [newInput, hsrc] using hp
          obtain ⟨w, hw, hpair⟩ := hp'
          have hnext := evalNode_le sem caller iface hle m o w hw
          have hmapped : Option.map (fun w => (p.1, w))
              (evalNode sem caller iface k' m o) = some value := by
            rw [hpair.symm]
            exact Option.map_eq_some_iff.mpr ⟨w, hnext, rfl⟩
          simpa [newInput, hsrc] using hmapped
      obtain ⟨newFuel, hinputsNew⟩ :=
        allSome_at_common_fuel oldInput newInput nd.ins args fuel hinputsOld
          hdenInput hmonoInput
      refine ⟨newFuel + 1, ?_⟩
      rw [evalNode, hnode]
      change (match allSome (newInput newFuel) nd.ins with
        | none => none
        | some args => sem nd.op args out) = some v
      rw [hinputsNew]
      exact h

/-- Reverse denotation preservation at a declared caller node, assuming its ordinary dependency
references stay inside the caller graph and the call-output contract holds in both directions. -/
theorem Denotes_callSite_rewrite_reverse (sem : Sem V)
    (caller target : List (GNode V)) (iface : Str → Option V) (call replacement : Str)
    (hlookup : ∀ n nd, n ≠ call → findNode caller n = some nd →
      findNode target n = some (rewriteCallGNode call replacement nd))
    (hclosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = call ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (hcall : ∀ out v, Denotes sem caller iface call out v ↔
      Denotes sem target iface replacement out v)
    (n out : Str) (v : V) (hn : n ≠ call) (nd : GNode V)
    (hdecl : findNode caller n = some nd) :
    Denotes sem target iface n out v → Denotes sem caller iface n out v := by
  rintro ⟨fuel, h⟩
  exact evalNode_callSite_rewrite_denotes_reverse sem caller target iface call replacement
    hlookup hclosed hcall fuel n out hn nd hdecl v h

/-- The denotation is a partial function: a node output has at most one value, whatever the
evaluation order or depth. -/
theorem Denotes.unique (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (n out : Str) (v w : V) (hv : Denotes sem g iface n out v) (hw : Denotes sem g iface n out w) :
    v = w := by
  obtain ⟨f1, h1⟩ := hv
  obtain ⟨f2, h2⟩ := hw
  have a := evalNode_le sem g iface (Nat.le_max_left f1 f2) n out v h1
  have b := evalNode_le sem g iface (Nat.le_max_right f1 f2) n out w h2
  rw [a] at b
  exact Option.some.inj b

theorem DenotesGraphOutput_unique (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (outputs : List (GOutput V)) (name : Str)
    (v w : V) (hv : DenotesGraphOutput sem g iface outputs name v)
    (hw : DenotesGraphOutput sem g iface outputs name w) : v = w := by
  obtain ⟨fuelV, hv⟩ := hv
  obtain ⟨fuelW, hw⟩ := hw
  cases hfind : findGraphOutput outputs name with
  | none => simp [evalGraphOutput, hfind] at hv
  | some output =>
    cases hsrc : output.src with
    | val value =>
      have hv' : some value = some v := by
        simpa [DenotesGraphOutput, evalGraphOutput, hfind, evalSource, hsrc] using hv
      have hw' : some value = some w := by
        simpa [DenotesGraphOutput, evalGraphOutput, hfind, evalSource, hsrc] using hw
      exact (Option.some.inj hv').symm.trans (Option.some.inj hw')
    | iface input =>
      cases hvalue : iface input with
      | none => simp [evalGraphOutput, hfind, evalSource, hsrc, hvalue] at hv
      | some value =>
        have hv' : some value = some v := by
          simpa [DenotesGraphOutput, evalGraphOutput, hfind, evalSource, hsrc, hvalue] using hv
        have hw' : some value = some w := by
          simpa [DenotesGraphOutput, evalGraphOutput, hfind, evalSource, hsrc, hvalue] using hw
        exact (Option.some.inj hv').symm.trans (Option.some.inj hw')
    | node node port =>
      have hv' : evalNode sem g iface fuelV node port = some v := by
        simpa [DenotesGraphOutput, evalGraphOutput, hfind, evalSource, hsrc] using hv
      have hw' : evalNode sem g iface fuelW node port = some w := by
        simpa [DenotesGraphOutput, evalGraphOutput, hfind, evalSource, hsrc] using hw
      have hv'' := evalNode_le sem g iface (Nat.le_max_left fuelV fuelW) node port v hv'
      have hw'' := evalNode_le sem g iface (Nat.le_max_right fuelV fuelW) node port w hw'
      rw [hv''] at hw''
      exact Option.some.inj hw''

/-- Choose the unique value denoted by a graph output, if that output is defined. -/
noncomputable def graphOutputValue (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (outputs : List (GOutput V)) (name : Str) : Option V := by
  classical
  exact if h : ∃ value, DenotesGraphOutput sem g iface outputs name value then
    some (Classical.choose h)
  else none

theorem graphOutputValue_spec (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (outputs : List (GOutput V)) (name : Str) (value : V) :
    graphOutputValue sem g iface outputs name = some value ↔
      DenotesGraphOutput sem g iface outputs name value := by
  classical
  unfold graphOutputValue
  by_cases h : ∃ candidate, DenotesGraphOutput sem g iface outputs name candidate
  · simp only [dite_eq_left h]
    have hchosen := Classical.choose_spec h
    constructor
    · intro heq
      have hv : Classical.choose h = value := Option.some.inj heq
      simpa [hv] using hchosen
    · intro hvalue
      have hv := DenotesGraphOutput_unique sem g iface outputs name
        (Classical.choose h) value hchosen hvalue
      simp [hv]
  · simp only [dite_eq_right h]
    constructor
    · intro hnone
      cases hnone
    · intro hvalue
      exact (h ⟨value, hvalue⟩).elim

/-- The semantics of a graph-implemented node with no interface inputs. Its output is the
denotation of the named source connected to the implementation graph's corresponding output. -/
noncomputable def graphCallSem (sem : Sem V) (callOp : Str)
    (body : List (GNode V)) (bodyIface : Str → Option V) (outputs : List (GOutput V)) : Sem V :=
  fun op args out =>
    if op == callOp then graphOutputValue sem body bodyIface outputs out
    else sem op args out

/-- Resolve an implementation interface from the call node's authored input arguments, falling
back to the caller's interface environment when no mapped argument is present. -/
def graphCallIface (fallback : Str → Option V) (interfaceMap : List (Str × Str))
    (args : List (Str × V)) : Str → Option V := fun ifaceName =>
  match interfaceMap.lookup ifaceName with
  | none => fallback ifaceName
  | some inputName =>
    match args.lookup inputName with
    | none => fallback ifaceName
    | some value => some value


theorem graphCallIface_mergeIface (fallback : Str → Option V)
    (interfaceMap : List (Str × Str)) (args : List (Str × V)) :
    graphCallIface fallback interfaceMap args =
      mergeIface (graphCallIface fallback interfaceMap args) fallback := by
  funext name
  unfold graphCallIface mergeIface
  cases hmap : interfaceMap.lookup name with
  | none =>
    simp only [hmap]
    cases fallback name <;> rfl
  | some input =>
    cases hargs : args.lookup input with
    | none =>
      simp only [hmap, hargs]
      cases fallback name <;> rfl
    | some value => simp only [hmap, hargs]

/-- Evaluate a node's input bindings at one fuel bound. -/
def evalGraphInputs (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (fuel : Nat) (ins : List (Str × Src V)) : Option (List (Str × V)) :=
  allSome (fun (p : Str × Src V) =>
    match p.2 with
    | .val value => some (p.1, value)
    | .iface name => (iface name).map fun value => (p.1, value)
    | .node node output =>
        (evalNode sem g iface fuel node output).map fun value => (p.1, value)) ins

/-- Graph-call semantics whose implementation interfaces read the call's evaluated input
arguments through an explicit interface-to-input map. -/
noncomputable def graphCallSemWithInputs (sem : Sem V) (callOp : Str)
    (body : List (GNode V)) (callerIface : Str → Option V)
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V)) : Sem V :=
  fun op args out =>
    if op == callOp then
      graphOutputValue sem body (graphCallIface callerIface interfaceMap args) outputs out
    else sem op args out

/-- A graph-call node with no inputs denotes exactly the value of its source-connected
implementation output. This derives the call-output contract from the named graph output. -/
theorem Denotes_graphCallSem_call_iff (sem : Sem V) (callOp callName : Str)
    (body : List (GNode V)) (bodyIface : Str → Option V) (outputs : List (GOutput V))
    (out : Str) (value : V) :
    Denotes (graphCallSem sem callOp body bodyIface outputs)
        [⟨callName, callOp, []⟩] bodyIface callName out value ↔
      DenotesGraphOutput sem body bodyIface outputs out value := by
  constructor
  · rintro ⟨fuel, heval⟩
    cases fuel with
    | zero => simp [evalNode] at heval
    | succ fuel =>
      have hvalue : graphOutputValue sem body bodyIface outputs out = some value := by
        simpa [evalNode, findNode, allSome, graphCallSem] using heval
      exact (graphOutputValue_spec sem body bodyIface outputs out value).mp hvalue
  · intro hdenotes
    have hvalue := (graphOutputValue_spec sem body bodyIface outputs out value).mpr hdenotes
    refine ⟨1, ?_⟩
    simp [evalNode, findNode, allSome, graphCallSem, hvalue]

/-- A graph call with connected inputs denotes an implementation output evaluated under the
interface environment obtained from those evaluated call arguments. This exposes caller-side
connections explicitly in the denotation contract. -/
theorem Denotes_graphCallSemWithInputs_call_iff (sem : Sem V) (callOp : Str)
    (g : List (GNode V)) (callerIface : Str → Option V) (callNode : GNode V)
    (hfind : findNode g callNode.name = some callNode) (hop : callNode.op = callOp)
    (body : List (GNode V)) (interfaceMap : List (Str × Str))
    (outputs : List (GOutput V)) (out : Str) (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        g callerIface callNode.name out value ↔
      ∃ args, (∃ fuel, evalGraphInputs
          (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
          g callerIface fuel callNode.ins = some args) ∧
        DenotesGraphOutput sem body (graphCallIface callerIface interfaceMap args)
          outputs out value := by
  constructor
  · rintro ⟨fuel, hvalue⟩
    cases fuel with
    | zero => simp [evalNode] at hvalue
    | succ fuel =>
      have hnode := hvalue
      rw [evalNode, hfind] at hnode
      change (match evalGraphInputs
          (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
          g callerIface fuel callNode.ins with
        | none => none
        | some args => graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs
            callNode.op args out) = some value at hnode
      cases hargs : evalGraphInputs
          (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
          g callerIface fuel callNode.ins with
      | none => simp [hargs] at hnode
      | some args =>
        have houtput : graphOutputValue sem body
            (graphCallIface callerIface interfaceMap args) outputs out = some value := by
          simpa [hargs, graphCallSemWithInputs, hop] using hnode
        exact ⟨args, ⟨fuel, hargs⟩,
          (graphOutputValue_spec sem body
            (graphCallIface callerIface interfaceMap args) outputs out value).mp houtput⟩
  · rintro ⟨args, ⟨fuel, hargs⟩, houtput⟩
    have hvalue := graphOutputValue_spec sem body
      (graphCallIface callerIface interfaceMap args) outputs out value |>.mpr houtput
    refine ⟨fuel + 1, ?_⟩
    rw [evalNode, hfind]
    change (match evalGraphInputs
        (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        g callerIface fuel callNode.ins with
      | none => none
      | some args => graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs
          callNode.op args out) = some value
    rw [hargs]
    simpa [graphCallSemWithInputs, hop] using hvalue

/-- Denotation also commutes with a consistent node-name remapping. -/
theorem Denotes_rename_congruent (sem : Sem V) (g : List (GNode V))
    (f : Str → Str) (iface : Str → Option V)
    (hlookup : ∀ n, findNode (renameGraph f g) (f n) =
      (findNode g n).map (renameGNode f)) (n out : Str) (v : V) :
    Denotes sem (renameGraph f g) iface (f n) out v ↔ Denotes sem g iface n out v := by
  constructor
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_rename_congruent sem g f iface hlookup fuel n out).symm.trans h⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_rename_congruent sem g f iface hlookup fuel n out).trans h⟩

/-- Denotation is preserved when a graph body is copied under a fresh namespace and its
resolved call-site interface values are substituted. -/
theorem Denotes_inlineIface_congruent (sem : Sem V) (g : List (GNode V))
    (f : Str → Str) (bound iface : Str → Option V)
    (hlookup : ∀ n,
      findNode (renameGraph f (bindIfaceGraph bound g)) (f n) =
        (findNode (bindIfaceGraph bound g) n).map (renameGNode f)) (n out : Str) (v : V) :
    Denotes sem (renameGraph f (bindIfaceGraph bound g)) iface (f n) out v ↔
      Denotes sem g (mergeIface bound iface) n out v := by
  constructor
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_inlineIface_congruent sem g f bound iface hlookup fuel n out).symm.trans h⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_inlineIface_congruent sem g f bound iface hlookup fuel n out).trans h⟩

/-- The caller-context rewrite preserves denotation for every node other than the removed call.
The call-output simulation is the only semantic premise. -/
theorem Denotes_callSite_rewrite_congruent (sem : Sem V)
    (caller flat : List (GNode V)) (iface : Str → Option V) (call replacement : Str)
    (hlookup : ∀ n, n ≠ call →
      findNode (rewriteCallSiteGraph call replacement caller ++ flat) n =
        (findNode caller n).map (rewriteCallGNode call replacement))
    (hcall : ∀ fuel out,
      evalNode sem caller iface fuel call out =
        evalNode sem (rewriteCallSiteGraph call replacement caller ++ flat)
          iface fuel replacement out) (n out : Str) (v : V) (hn : n ≠ call) :
    Denotes sem (rewriteCallSiteGraph call replacement caller ++ flat) iface n out v ↔
      Denotes sem caller iface n out v := by
  constructor
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_callSite_rewrite_congruent sem caller flat iface call replacement
      hlookup hcall fuel n out hn).symm.trans h⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_callSite_rewrite_congruent sem caller flat iface call replacement
      hlookup hcall fuel n out hn).trans h⟩

/-- Forward denotation preservation at caller nodes when the removed call's denotation is
preserved by the replacement node. The source and target may require different fuel. -/
theorem Denotes_callSite_rewrite_forward (sem : Sem V)
    (caller target : List (GNode V)) (iface : Str → Option V) (call replacement : Str)
    (hlookup : ∀ n nd, n ≠ call → findNode caller n = some nd →
      findNode target n = some (rewriteCallGNode call replacement nd))
    (hcall : ∀ out v, Denotes sem caller iface call out v →
      Denotes sem target iface replacement out v)
    (n out : Str) (v : V) (hn : n ≠ call) :
    Denotes sem caller iface n out v → Denotes sem target iface n out v := by
  rintro ⟨fuel, h⟩
  exact evalNode_callSite_rewrite_denotes_forward sem caller target iface call replacement
    hlookup hcall fuel n out hn v h

/-- The copied implementation body retains its denotation inside the flattened caller graph. -/
theorem Denotes_inlineIface_into_congruent (sem : Sem V) (body flat : List (GNode V))
    (f : Str → Str) (bound iface : Str → Option V)
    (hlookup : ∀ n, findNode flat (f n) =
      (findNode (bindIfaceGraph bound body) n).map (renameGNode f)) (n out : Str) (v : V) :
    Denotes sem flat iface (f n) out v ↔
      Denotes sem body (mergeIface bound iface) n out v := by
  constructor
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_inlineIface_into_congruent sem body flat f bound iface hlookup
      fuel n out).symm.trans h⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_inlineIface_into_congruent sem body flat f bound iface hlookup
      fuel n out).trans h⟩

/-- The implementation body retains its denotation in the concrete single-call flattened graph. -/
theorem Denotes_flattenCall_body (sem : Sem V) (caller body : List (GNode V))
    (iface : Str → Option V) (call replacement : Str) (f : Str → Str)
    (bound : Str → Option V)
    (hlookup : ∀ n, findNode (flattenCall call replacement f bound caller body) (f n) =
      (findNode (bindIfaceGraph bound body) n).map (renameGNode f))
    (n out : Str) (v : V) :
    Denotes sem (flattenCall call replacement f bound caller body) iface (f n) out v ↔
      Denotes sem body (mergeIface bound iface) n out v := by
  exact Denotes_inlineIface_into_congruent sem body
    (flattenCall call replacement f bound caller body) f bound iface hlookup n out v

/-- A connected graph call denotes the corresponding copied body output after flattening, when
every successful evaluation of the call inputs binds the implementation interfaces to the same
values used by the flattening substitution. This connects the graph-call output contract to the
concrete flattened body, while leaving the caller-input evaluation and freshness obligations
explicit. -/
theorem Denotes_graphCall_flattenCall_output_iff (sem : Sem V)
    (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (bodyNode bodyPort : Str) (hsrc : output.src = .node bodyNode bodyPort)
    (replacement : Str) (f : Str → Str) (bound iface : Str → Option V)
    (hlookup : ∀ n,
      findNode (flattenCall callNode.name replacement f bound caller body) (f n) =
        (findNode (bindIfaceGraph bound body) n).map (renameGNode f))
    (hiface : ∀ args,
      (∃ fuel, evalGraphInputs
        (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface fuel callNode.ins = some args) →
      ∀ name, graphCallIface callerIface interfaceMap args name = mergeIface bound iface name)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      Denotes sem (flattenCall callNode.name replacement f bound caller body) iface
        (f bodyNode) bodyPort value := by
  have hcall := Denotes_graphCallSemWithInputs_call_iff sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs outputName value
  have hbodyFlat := Denotes_flattenCall_body sem caller body iface callNode.name replacement f
    bound hlookup bodyNode bodyPort value
  rw [hcall]
  constructor
  · rintro ⟨args, ⟨fuel, hargs⟩, hgraphOutput⟩
    have hbodyOutput := (DenotesGraphOutput_node_iff sem body
      (graphCallIface callerIface interfaceMap args) outputs outputName output houtput
      bodyNode bodyPort hsrc value).mp hgraphOutput
    have hsame : Denotes sem body (graphCallIface callerIface interfaceMap args)
        bodyNode bodyPort value ↔ Denotes sem body (mergeIface bound iface)
        bodyNode bodyPort value := by
      constructor
      · rintro ⟨bodyFuel, hbody⟩
        exact ⟨bodyFuel, (evalNode_iface_congruent sem body
          (graphCallIface callerIface interfaceMap args) (mergeIface bound iface)
          (hiface args ⟨fuel, hargs⟩) bodyFuel bodyNode bodyPort).symm.trans hbody⟩
      · rintro ⟨bodyFuel, hbody⟩
        exact ⟨bodyFuel, (evalNode_iface_congruent sem body
          (graphCallIface callerIface interfaceMap args) (mergeIface bound iface)
          (hiface args ⟨fuel, hargs⟩) bodyFuel bodyNode bodyPort).trans hbody⟩
    exact hbodyFlat.mpr (hsame.mp hbodyOutput)
  · intro hflat
    have hbody := hbodyFlat.mp hflat
    obtain ⟨args, fuel, hargs⟩ := hinputs
    have hsame : Denotes sem body (graphCallIface callerIface interfaceMap args)
        bodyNode bodyPort value ↔ Denotes sem body (mergeIface bound iface)
        bodyNode bodyPort value := by
      constructor
      · rintro ⟨bodyFuel, hbody⟩
        exact ⟨bodyFuel, (evalNode_iface_congruent sem body
          (graphCallIface callerIface interfaceMap args) (mergeIface bound iface)
          (hiface args ⟨fuel, hargs⟩) bodyFuel bodyNode bodyPort).symm.trans hbody⟩
      · rintro ⟨bodyFuel, hbody⟩
        exact ⟨bodyFuel, (evalNode_iface_congruent sem body
          (graphCallIface callerIface interfaceMap args) (mergeIface bound iface)
          (hiface args ⟨fuel, hargs⟩) bodyFuel bodyNode bodyPort).trans hbody⟩
    have hgraphOutput := (DenotesGraphOutput_node_iff sem body
      (graphCallIface callerIface interfaceMap args) outputs outputName output houtput
      bodyNode bodyPort hsrc value).mpr (hsame.mpr hbody)
    exact ⟨args, ⟨fuel, hargs⟩, hgraphOutput⟩


/-- A connected-input graph call denotes the same named implementation output after
source-preserving flattening, provided each copied interface source denotes the value observed by
the call's evaluated inputs. The premise is stated for every successful caller-input evaluation,
so the theorem does not assume a particular evaluation fuel. -/
theorem Denotes_graphCall_flattenCallSources_output_iff (sem : Sem V)
    (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (bodyNode bodyPort : Str) (hsrc : output.src = .node bodyNode bodyPort)
    (replacement : Str) (f : Str → Str)
    (hlookup : ∀ n,
      findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
        caller body) (f n) =
        (findNode body n).map
          (renameBindIfaceSourceGNode f
            (graphCallSourceMap interfaceMap callNode.ins)))
    (hsource : ∀ args,
      (∃ fuel, evalGraphInputs
        (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface fuel callNode.ins = some args) →
      ∀ name value,
        DenotesSource sem
          (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
            caller body)
          callerIface
          (bindIfaceSourceSrc (graphCallSourceMap interfaceMap callNode.ins) (.iface name))
          value ↔
        mergeIface (graphCallIface callerIface interfaceMap args) callerIface name =
          some value)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      Denotes sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface (f bodyNode) bodyPort value := by
  have hcall := Denotes_graphCallSemWithInputs_call_iff sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs outputName value
  rw [hcall]
  constructor
  · rintro ⟨args, ⟨inputFuel, hargs⟩, hgraphOutput⟩
    have hbodyOutput := (DenotesGraphOutput_node_iff sem body
      (graphCallIface callerIface interfaceMap args) outputs outputName output houtput
      bodyNode bodyPort hsrc value).mp hgraphOutput
    have hbodyFlat := Denotes_inlineIfaceSources_into_congruent sem body
      (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
        caller body)
      callerIface f (graphCallSourceMap interfaceMap callNode.ins)
      (graphCallIface callerIface interfaceMap args) hlookup (hsource args ⟨inputFuel, hargs⟩)
      bodyNode bodyPort value
    have hiface := graphCallIface_mergeIface callerIface interfaceMap args
    have hbodyMerged : Denotes sem body
        (mergeIface (graphCallIface callerIface interfaceMap args) callerIface)
        bodyNode bodyPort value := by
      obtain ⟨fuel, hbody⟩ := hbodyOutput
      exact ⟨fuel, (evalNode_iface_congruent sem body
        (graphCallIface callerIface interfaceMap args)
        (mergeIface (graphCallIface callerIface interfaceMap args) callerIface)
        (by intro name; exact congrFun hiface name) fuel bodyNode bodyPort).symm.trans hbody⟩
    exact hbodyFlat.mpr hbodyMerged
  · intro hflat
    obtain ⟨args, inputFuel, hargs⟩ := hinputs
    have hbodyFlat := Denotes_inlineIfaceSources_into_congruent sem body
      (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
        caller body)
      callerIface f (graphCallSourceMap interfaceMap callNode.ins)
      (graphCallIface callerIface interfaceMap args) hlookup (hsource args ⟨inputFuel, hargs⟩)
      bodyNode bodyPort value
    have hbodyMerged := hbodyFlat.mp hflat
    have hiface := graphCallIface_mergeIface callerIface interfaceMap args
    have hbodyGraph : Denotes sem body
        (graphCallIface callerIface interfaceMap args) bodyNode bodyPort value := by
      obtain ⟨fuel, hbody⟩ := hbodyMerged
      exact ⟨fuel, (evalNode_iface_congruent sem body
        (graphCallIface callerIface interfaceMap args)
        (mergeIface (graphCallIface callerIface interfaceMap args) callerIface)
        (by intro name; exact congrFun hiface name) fuel bodyNode bodyPort).trans hbody⟩
    exact ⟨args, ⟨inputFuel, hargs⟩,
      (DenotesGraphOutput_node_iff sem body
        (graphCallIface callerIface interfaceMap args) outputs outputName output houtput
        bodyNode bodyPort hsrc value).mpr hbodyGraph⟩

/-- Every caller output other than the removed call retains its denotation in the flattened graph,
assuming the call output itself agrees at every fuel and ordinary caller lookups are preserved. -/
theorem Denotes_flattenCall_caller (sem : Sem V) (caller body : List (GNode V))
    (iface : Str → Option V) (call replacement : Str) (f : Str → Str)
    (bound : Str → Option V)
    (hlookup : ∀ n, n ≠ call →
      findNode (flattenCall call replacement f bound caller body) n =
        (findNode caller n).map (rewriteCallGNode call replacement))
    (hcall : ∀ fuel out,
      evalNode sem caller iface fuel call out =
        evalNode sem (flattenCall call replacement f bound caller body) iface fuel replacement out)
    (n out : Str) (v : V) (hn : n ≠ call) :
    Denotes sem (flattenCall call replacement f bound caller body) iface n out v ↔
      Denotes sem caller iface n out v := by
  have hlookup' : ∀ m, m ≠ call →
      findNode (rewriteCallSiteGraph call replacement caller ++
        renameGraph f (bindIfaceGraph bound body)) m =
        (findNode caller m).map (rewriteCallGNode call replacement) := by
    intro m hm
    simpa [flattenCall] using hlookup m hm
  have hcall' : ∀ fuel out,
      evalNode sem caller iface fuel call out =
        evalNode sem (rewriteCallSiteGraph call replacement caller ++
          renameGraph f (bindIfaceGraph bound body)) iface fuel replacement out := by
    intro fuel out
    simpa [flattenCall] using hcall fuel out
  simpa [flattenCall] using
    (Denotes_callSite_rewrite_congruent sem caller
      (renameGraph f (bindIfaceGraph bound body)) iface call replacement
      hlookup' hcall' n out v hn)

/-- Forward preservation of caller denotations in a concrete flattened graph, with a denotational
call-output contract. This avoids requiring exact equality at every fuel, which generally fails
when the copied body is deeper than the original call node. -/
theorem Denotes_flattenCall_caller_forward (sem : Sem V)
    (caller body : List (GNode V)) (iface : Str → Option V) (call replacement : Str)
    (f : Str → Str) (bound : Str → Option V)
    (hlookup : ∀ n nd, n ≠ call → findNode caller n = some nd →
      findNode (flattenCall call replacement f bound caller body) n =
        some (rewriteCallGNode call replacement nd))
    (hcall : ∀ out v,
      Denotes sem caller iface call out v →
      Denotes sem (flattenCall call replacement f bound caller body) iface replacement out v)
    (n out : Str) (v : V) (hn : n ≠ call) :
    Denotes sem caller iface n out v →
      Denotes sem (flattenCall call replacement f bound caller body) iface n out v := by
  exact Denotes_callSite_rewrite_forward sem caller
    (flattenCall call replacement f bound caller body) iface call replacement
    hlookup hcall n out v hn

/-- Full denotation equivalence for a declared caller node, given a bidirectional denotational
contract for the removed call and a caller graph with no dangling node references. -/
theorem Denotes_flattenCall_caller_equiv (sem : Sem V)
    (caller body : List (GNode V)) (iface : Str → Option V) (call replacement : Str)
    (f : Str → Str) (bound : Str → Option V)
    (hlookup : ∀ n nd, n ≠ call → findNode caller n = some nd →
      findNode (flattenCall call replacement f bound caller body) n =
        some (rewriteCallGNode call replacement nd))
    (hclosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = call ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (hcall : ∀ out v,
      Denotes sem caller iface call out v ↔
        Denotes sem (flattenCall call replacement f bound caller body) iface replacement out v)
    (n out : Str) (v : V) (hn : n ≠ call) (nd : GNode V)
    (hdecl : findNode caller n = some nd) :
    Denotes sem caller iface n out v ↔
      Denotes sem (flattenCall call replacement f bound caller body) iface n out v := by
  constructor
  · exact Denotes_flattenCall_caller_forward sem caller body iface call replacement f bound
      hlookup (fun out v h => (hcall out v).mp h) n out v hn
  · exact Denotes_callSite_rewrite_reverse sem caller
      (flattenCall call replacement f bound caller body) iface call replacement
      hlookup hclosed hcall n out v hn nd hdecl


/-- Caller-node denotation equivalence for source-preserving flattening. The call-output
contract and ordinary lookup correspondence are explicit, while the transformation keeps caller
input sources connected to their original declarations. -/
theorem Denotes_flattenCallSources_caller_equiv (sem : Sem V)
    (caller body : List (GNode V)) (iface : Str → Option V)
    (call replacement : Str) (f : Str → Str)
    (interfaceMap : List (Str × Str)) (callInputs : List (Str × Src V))
    (hlookup : ∀ n nd, n ≠ call → findNode caller n = some nd →
      findNode (flattenCallSources call replacement f interfaceMap callInputs caller body) n =
        some (rewriteCallGNode call replacement nd))
    (hclosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = call ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (hcall : ∀ out value,
      Denotes sem caller iface call out value ↔
        Denotes sem
          (flattenCallSources call replacement f interfaceMap callInputs caller body)
          iface replacement out value)
    (n out : Str) (value : V) (hn : n ≠ call) (nd : GNode V)
    (hdecl : findNode caller n = some nd) :
    Denotes sem caller iface n out value ↔
      Denotes sem
        (flattenCallSources call replacement f interfaceMap callInputs caller body)
        iface n out value := by
  constructor
  · intro h
    exact Denotes_callSite_rewrite_forward sem caller
      (flattenCallSources call replacement f interfaceMap callInputs caller body)
      iface call replacement hlookup (fun out value => (hcall out value).mp)
      n out value hn h
  · intro h
    exact Denotes_callSite_rewrite_reverse sem caller
      (flattenCallSources call replacement f interfaceMap callInputs caller body)
      iface call replacement hlookup hclosed hcall n out value hn nd hdecl h

theorem Denotes_graph_congruent (sem : Sem V) (g₁ g₂ : List (GNode V))
    (iface : Str → Option V) (hfind : ∀ n, findNode g₁ n = findNode g₂ n)
    (n out : Str) (v : V) :
    Denotes sem g₁ iface n out v ↔ Denotes sem g₂ iface n out v := by
  constructor
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_graph_congruent sem g₁ g₂ iface hfind fuel n out).symm.trans h⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_graph_congruent sem g₁ g₂ iface hfind fuel n out).trans h⟩

/-- Denotation is preserved by pointwise-equal interface rebinding. -/
theorem Denotes_iface_congruent (sem : Sem V) (g : List (GNode V))
    (iface₁ iface₂ : Str → Option V) (hiface : ∀ n, iface₁ n = iface₂ n)
    (n out : Str) (v : V) :
    Denotes sem g iface₁ n out v ↔ Denotes sem g iface₂ n out v := by
  constructor
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_iface_congruent sem g iface₁ iface₂ hiface fuel n out).symm.trans h⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, (evalNode_iface_congruent sem g iface₁ iface₂ hiface fuel n out).trans h⟩

/-- Denotation is invariant under pointwise-equivalent node implementations. -/
theorem Denotes_sem_congruent (sem₁ sem₂ : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (hsem : ∀ op args out, sem₁ op args out = sem₂ op args out)
    (n out : Str) (v : V) :
    Denotes sem₁ g iface n out v ↔ Denotes sem₂ g iface n out v := by
  constructor
  · rintro ⟨fuel, h⟩
    refine ⟨fuel, ?_⟩
    rw [← evalNode_sem_congruent sem₁ sem₂ g iface hsem fuel n out]
    exact h
  · rintro ⟨fuel, h⟩
    refine ⟨fuel, ?_⟩
    rw [evalNode_sem_congruent sem₁ sem₂ g iface hsem fuel n out]
    exact h

theorem findNode_some {g : List (GNode V)} {n : Str} {nd : GNode V}
    (h : findNode g n = some nd) : nd ∈ g ∧ nd.name = n := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem allSome_exists {α β : Type} (f : α → Option β) (l : List α)
    (h : ∀ a ∈ l, ∃ b, f a = some b) : ∃ r, allSome f l = some r := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: bs, by simp [allSome, hb, hbs]⟩

/-- Well-formedness with respect to a ranking: every connection points at an existing node of
strictly smaller rank, and every interface reference is bound. The converse for acyclic
graphs additionally needs bound sources and unambiguous node declarations; it is proved
in GraphAcyclic (L110: "a directed acyclic graph of nodes"). -/
def WellRanked (g : List (GNode V)) (iface : Str → Option V) (rank : Str → Nat) : Prop :=
  ∀ nd ∈ g, ∀ p ∈ nd.ins,
    match p.2 with
    | .val _ => True
    | .iface i => ∃ v, iface i = some v
    | .node m _ => (∃ md, findNode g m = some md) ∧ rank m < rank nd.name

/-- A well-ranked graph whose node functions are total evaluates at every node and output, with
fuel bounded by the rank. -/
theorem evalNode_total (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (hwf : WellRanked g iface rank)
    (hsem : ∀ op args out, ∃ v, sem op args out = some v) :
    ∀ (k : Nat) (n : Str) (nd : GNode V), rank n ≤ k → findNode g n = some nd →
      ∀ out, ∃ v, evalNode sem g iface (k + 1) n out = some v := by
  intro k
  induction k with
  | zero =>
    intro n nd hk hf out
    obtain ⟨hmem, hname⟩ := findNode_some hf
    have hins : ∀ p ∈ nd.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode sem g iface 0 m o).map fun v => (p.1, v)) = some b := by
      intro p hp
      have := hwf nd hmem p hp
      cases hp2 : p.2 with
      | val w => exact ⟨_, rfl⟩
      | iface i =>
        simp only [hp2] at this
        obtain ⟨w, hw⟩ := this
        exact ⟨(p.1, w), by simp [hw]⟩
      | node m o =>
        simp only [hp2] at this
        rw [hname] at this
        omega
    obtain ⟨args, hargs⟩ := allSome_exists _ nd.ins hins
    obtain ⟨v, hv⟩ := hsem nd.op args out
    exact ⟨v, by rw [evalNode]; simp only [hf, hargs]; exact hv⟩
  | succ k ih =>
    intro n nd hk hf out
    obtain ⟨hmem, hname⟩ := findNode_some hf
    have hins : ∀ p ∈ nd.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode sem g iface (k + 1) m o).map fun v => (p.1, v)) = some b := by
      intro p hp
      have := hwf nd hmem p hp
      cases hp2 : p.2 with
      | val w => exact ⟨_, rfl⟩
      | iface i =>
        simp only [hp2] at this
        obtain ⟨w, hw⟩ := this
        exact ⟨(p.1, w), by simp [hw]⟩
      | node m o =>
        simp only [hp2] at this
        obtain ⟨⟨md, hmd⟩, hlt⟩ := this
        rw [hname] at hlt
        obtain ⟨w, hw⟩ := ih m md (by omega) hmd o
        exact ⟨(p.1, w), by simp [hw]⟩
    obtain ⟨args, hargs⟩ := allSome_exists _ nd.ins hins
    obtain ⟨v, hv⟩ := hsem nd.op args out
    exact ⟨v, by rw [evalNode]; simp only [hf, hargs]; exact hv⟩

/-- Every node output of an acyclic, fully bound graph with total node functions has a value. -/
theorem denotes_total (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (hwf : WellRanked g iface rank)
    (hsem : ∀ op args out, ∃ v, sem op args out = some v)
    (n : Str) (nd : GNode V) (hf : findNode g n = some nd) (out : Str) :
    ∃ v, Denotes sem g iface n out v := by
  obtain ⟨v, hv⟩ := evalNode_total sem g iface rank hwf hsem (rank n) n nd (le_refl _) hf out
  exact ⟨v, _, hv⟩

/-- A node that feeds itself has no value at any fuel: cycles are not given a meaning. -/
theorem self_loop_undefined (sem : Sem V) (iface : Str → Option V) (n op k o : Str) :
    ∀ fuel out, evalNode sem [⟨n, op, [(k, .node n o)]⟩] iface fuel n out = none
  | 0, _ => rfl
  | fuel + 1, out => by
    rw [evalNode]
    simp [findNode, allSome, self_loop_undefined sem iface n op k o fuel o]


theorem evalGraphInputs_lookup_source (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (fuel : Nat) (inputs : List (Str × Src V))
    (args : List (Str × V)) (key : Str)
    (h : evalGraphInputs sem g iface fuel inputs = some args) :
    args.lookup key = (inputs.lookup key).bind (evalSource sem g iface fuel) := by
  induction inputs generalizing args with
  | nil => simp [evalGraphInputs, allSome] at h; subst args; simp
  | cons p ps ih =>
    cases p with
    | mk name src =>
      have heq (xs : List (Str × Src V)) :
          evalGraphInputs sem g iface fuel xs = evalSourceBindings sem g iface fuel xs := by
        unfold evalGraphInputs evalSourceBindings
        apply allSome_congruent
        intro p
        exact (evalSourceBinding_raw sem g iface fuel p).symm
      rw [heq] at h
      simp only [evalSourceBindings, allSome, evalSourceBinding] at h
      cases hs : evalSource sem g iface fuel src with
      | none => simp [hs] at h
      | some value =>
        cases ht : allSome (fun (p : Str × Src V) =>
            (evalSource sem g iface fuel p.2).map fun v => (p.1, v)) ps with
        | none => simp [hs, ht] at h
        | some rest =>
          simp only [hs, ht, Option.map_some, Option.some.injEq] at h
          subst args
          cases hb : (key == name) <;>
            simp [List.lookup, hb, hs, ih rest ((heq ps).trans (by simpa [evalSourceBindings, evalSourceBinding] using ht))]

theorem evalGraphInputs_lookup_defined (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (fuel : Nat) (inputs : List (Str × Src V))
    (args : List (Str × V)) (key : Str) (src : Src V)
    (h : evalGraphInputs sem g iface fuel inputs = some args)
    (hsrc : inputs.lookup key = some src) :
    ∃ value, evalSource sem g iface fuel src = some value := by
  induction inputs generalizing args with
  | nil => simp at hsrc
  | cons p ps ih =>
    cases p with
    | mk name head =>
      have heq (xs : List (Str × Src V)) :
          evalGraphInputs sem g iface fuel xs = evalSourceBindings sem g iface fuel xs := by
        unfold evalGraphInputs evalSourceBindings
        apply allSome_congruent
        intro p
        exact (evalSourceBinding_raw sem g iface fuel p).symm
      rw [heq] at h
      simp only [evalSourceBindings, allSome, evalSourceBinding] at h
      cases hs : evalSource sem g iface fuel head with
      | none => simp [hs] at h
      | some value =>
        cases ht : allSome (fun (p : Str × Src V) =>
            (evalSource sem g iface fuel p.2).map fun v => (p.1, v)) ps with
        | none => simp [hs, ht] at h
        | some rest =>
          cases hb : (key == name) with
          | true =>
            simp [List.lookup, hb] at hsrc
            subst src
            exact ⟨value, hs⟩
          | false =>
            simp [List.lookup, hb] at hsrc
            exact ih rest ((heq ps).trans (by simpa [evalSourceBindings, evalSourceBinding] using ht)) hsrc


theorem DenotesSource_iff_eq_of_eval (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (src : Src V) (fuel : Nat) (observed : V)
    (h : evalSource sem g iface fuel src = some observed) (value : V) :
    DenotesSource sem g iface src value ↔ value = observed := by
  constructor
  · rintro ⟨other, hother⟩
    have h₁ := evalSource_le sem g iface (Nat.le_max_left other fuel) src value hother
    have h₂ := evalSource_le sem g iface (Nat.le_max_right other fuel) src observed h
    exact Option.some.inj (h₁.symm.trans h₂)
  · intro heq
    subst value
    exact ⟨fuel, h⟩

theorem graphCall_source_correspondence_of_input_preservation
    (semCall semFlat : Sem V) (caller flat : List (GNode V))
    (iface : Str → Option V) (interfaceMap : List (Str × Str))
    (inputs : List (Str × Src V)) (args : List (Str × V)) (fuel : Nat)
    (hargs : evalGraphInputs semCall caller iface fuel inputs = some args)
    (hpreserve : ∀ input src, inputs.lookup input = some src → ∀ value,
      DenotesSource semFlat flat iface src value ↔ DenotesSource semCall caller iface src value)
    (name : Str) (value : V) :
    DenotesSource semFlat flat iface
      (bindIfaceSourceSrc (graphCallSourceMap interfaceMap inputs) (.iface name)) value ↔
    mergeIface (graphCallIface iface interfaceMap args) iface name = some value := by
  cases hm : interfaceMap.lookup name with
  | none =>
    simp only [graphCallSourceMap, hm, bindIfaceSourceSrc, Option.getD_none,
      graphCallIface, mergeIface, DenotesSource, evalSource]
    cases iface name <;> simp
  | some input =>
    cases hs : inputs.lookup input with
    | none =>
      have ha : args.lookup input = none := by
        simpa only [hs, Option.bind_none] using
          evalGraphInputs_lookup_source semCall caller iface fuel inputs args input hargs
      simp only [graphCallSourceMap, hm, hs, bindIfaceSourceSrc, Option.getD_none,
        graphCallIface, ha, mergeIface, DenotesSource, evalSource]
      cases iface name <;> simp
    | some src =>
      obtain ⟨observed, hobs⟩ := evalGraphInputs_lookup_defined semCall caller iface fuel
        inputs args input src hargs hs
      have ha := evalGraphInputs_lookup_source semCall caller iface fuel inputs args input hargs
      simp [hs, hobs] at ha
      simp only [graphCallSourceMap, hm, hs, bindIfaceSourceSrc, Option.getD_some,
        graphCallIface, ha, mergeIface]
      rw [hpreserve input src hs value,
        DenotesSource_iff_eq_of_eval semCall caller iface src fuel observed hobs value]
      simp [eq_comm]


/-- Source-preserving call flattening follows from preservation of the authored
caller input sources, rather than a separate per-interface value premise. -/
theorem Denotes_graphCall_flattenCallSources_output_of_input_preservation
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (bodyNode bodyPort : Str) (hsrc : output.src = .node bodyNode bodyPort)
    (replacement : Str) (f : Str → Str)
    (hlookup : ∀ n,
      findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
        caller body) (f n) =
        (findNode body n).map
          (renameBindIfaceSourceGNode f (graphCallSourceMap interfaceMap callNode.ins)))
    (hpreserve : ∀ input src, callNode.ins.lookup input = some src → ∀ value,
      DenotesSource sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface src value ↔
      DenotesSource (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface src value)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      Denotes sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface (f bodyNode) bodyPort value := by
  apply Denotes_graphCall_flattenCallSources_output_iff sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs outputName output houtput bodyNode bodyPort hsrc
    replacement f hlookup ?_ hinputs value
  intro args hargs name value
  obtain ⟨fuel, hargs⟩ := hargs
  exact graphCall_source_correspondence_of_input_preservation
    (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs) sem caller
    (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
    callerIface interfaceMap callNode.ins args fuel hargs hpreserve name value


/-- Literal and caller-interface inputs preserve their denotation automatically.
Only node-port call inputs need a separate upstream preservation proof. -/
theorem Denotes_graphCall_flattenCallSources_output_of_node_input_preservation
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (bodyNode bodyPort : Str) (hsrc : output.src = .node bodyNode bodyPort)
    (replacement : Str) (f : Str → Str)
    (hlookup : ∀ n,
      findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
        caller body) (f n) =
        (findNode body n).map
          (renameBindIfaceSourceGNode f (graphCallSourceMap interfaceMap callNode.ins)))
    (hnodes : ∀ input node port, callNode.ins.lookup input = some (.node node port) → ∀ value,
      DenotesSource sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface (.node node port) value ↔
      DenotesSource (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface (.node node port) value)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      Denotes sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface (f bodyNode) bodyPort value := by
  apply Denotes_graphCall_flattenCallSources_output_of_input_preservation sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs outputName output houtput bodyNode bodyPort hsrc
    replacement f hlookup ?_ hinputs value
  intro input src hinput v
  cases src with
  | val x => simp [DenotesSource, evalSource]
  | iface x => simp [DenotesSource, evalSource]
  | node n o => exact hnodes input n o hinput v


theorem allSome_congruent_on {α β : Type} (f g : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : allSome f xs = allSome g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [allSome]
    rw [h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem evalNode_leaf_congruent (sem₁ sem₂ : Sem V) (g₁ g₂ : List (GNode V))
    (iface : Str → Option V) (node : GNode V)
    (h₁ : findNode g₁ node.name = some node) (h₂ : findNode g₂ node.name = some node)
    (hclosed : ∀ p ∈ node.ins, ∀ n o, p.2 ≠ .node n o)
    (hsem : ∀ args out, sem₁ node.op args out = sem₂ node.op args out)
    (fuel : Nat) (out : Str) :
    evalNode sem₁ g₁ iface fuel node.name out = evalNode sem₂ g₂ iface fuel node.name out := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalNode, h₁, evalNode, h₂]
    simp only
    change (match evalGraphInputs sem₁ g₁ iface fuel node.ins with
      | none => none | some args => sem₁ node.op args out) =
      (match evalGraphInputs sem₂ g₂ iface fuel node.ins with
      | none => none | some args => sem₂ node.op args out)
    have hargs : evalGraphInputs sem₁ g₁ iface fuel node.ins =
        evalGraphInputs sem₂ g₂ iface fuel node.ins := by
      unfold evalGraphInputs
      apply allSome_congruent_on
      intro p hp
      cases hsrc : p.2 with
      | val x => simp
      | iface x => simp
      | node n o => exact (hclosed p hp n o hsrc).elim
    rw [hargs]
    cases evalGraphInputs sem₂ g₂ iface fuel node.ins with
    | none => rfl
    | some args => exact hsem args out

theorem DenotesSource_node_leaf_congruent (sem₁ sem₂ : Sem V) (g₁ g₂ : List (GNode V))
    (iface : Str → Option V) (node : GNode V)
    (h₁ : findNode g₁ node.name = some node) (h₂ : findNode g₂ node.name = some node)
    (hclosed : ∀ p ∈ node.ins, ∀ n o, p.2 ≠ .node n o)
    (hsem : ∀ args out, sem₁ node.op args out = sem₂ node.op args out)
    (out : Str) (value : V) :
    DenotesSource sem₁ g₁ iface (.node node.name out) value ↔
      DenotesSource sem₂ g₂ iface (.node node.name out) value := by
  simp only [DenotesSource, evalSource]
  constructor <;> rintro ⟨fuel, h⟩
  · exact ⟨fuel, (evalNode_leaf_congruent sem₁ sem₂ g₁ g₂ iface node h₁ h₂ hclosed hsem fuel out).symm.trans h⟩
  · exact ⟨fuel, (evalNode_leaf_congruent sem₁ sem₂ g₁ g₂ iface node h₁ h₂ hclosed hsem fuel out).trans h⟩


/-- A graph-call output is preserved when each node-connected call input comes
from an unchanged leaf node with an ordinary (non-call) operation. -/
theorem Denotes_graphCall_flattenCallSources_output_of_leaf_inputs
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (bodyNode bodyPort : Str) (hsrc : output.src = .node bodyNode bodyPort)
    (replacement : Str) (f : Str → Str)
    (hlookup : ∀ n,
      findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
        caller body) (f n) =
        (findNode body n).map
          (renameBindIfaceSourceGNode f (graphCallSourceMap interfaceMap callNode.ins)))
    (hleaves : ∀ input node port, callNode.ins.lookup input = some (.node node port) →
      ∃ leaf : GNode V, leaf.name = node ∧
        findNode caller node = some leaf ∧
        findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
          caller body) node = some leaf ∧
        leaf.op ≠ callOp ∧ (∀ p ∈ leaf.ins, ∀ n o, p.2 ≠ .node n o))
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      Denotes sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface (f bodyNode) bodyPort value := by
  apply Denotes_graphCall_flattenCallSources_output_of_node_input_preservation
    sem callOp caller callerIface callNode hfind hop body interfaceMap outputs outputName
    output houtput bodyNode bodyPort hsrc replacement f hlookup ?_ hinputs value
  intro input node port hinput v
  obtain ⟨leaf, hname, hcaller, hflat, hnotcall, hclosed⟩ := hleaves input node port hinput
  subst node
  apply DenotesSource_node_leaf_congruent sem
    (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
    (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
    caller callerIface leaf hflat hcaller hclosed
  intro args out
  simp [graphCallSemWithInputs, hnotcall]



/-- Fuel-by-fuel equivalence for a dependency-closed region. No acyclicity
is needed: both sides fail or succeed together at each finite fuel. -/
theorem evalNode_region_congruent (sem₁ sem₂ : Sem V) (g₁ g₂ : List (GNode V))
    (iface : Str → Option V) (region : Str → Prop)
    (hlookup : ∀ n, region n → findNode g₁ n = findNode g₂ n)
    (hclosed : ∀ n, region n → ∀ nd, findNode g₁ n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hsem : ∀ n, region n → ∀ nd, findNode g₁ n = some nd →
      ∀ args out, sem₁ nd.op args out = sem₂ nd.op args out) :
    ∀ fuel n, region n → ∀ out,
      evalNode sem₁ g₁ iface fuel n out = evalNode sem₂ g₂ iface fuel n out := by
  intro fuel
  induction fuel with
  | zero => intro n hn out; rfl
  | succ fuel ih =>
    intro n hn out
    simp only [evalNode]
    rw [hlookup n hn]
    cases hf : findNode g₂ n with
    | none => rfl
    | some nd =>
      simp only
      have hf₁ : findNode g₁ n = some nd := (hlookup n hn).trans hf
      have hargs : evalGraphInputs sem₁ g₁ iface fuel nd.ins =
          evalGraphInputs sem₂ g₂ iface fuel nd.ins := by
        unfold evalGraphInputs
        apply allSome_congruent_on
        intro p hp
        cases hs : p.2 with
        | val x => simp
        | iface x => simp
        | node dep port =>
          have hdep := hclosed n hn nd hf₁ p hp dep port hs
          simp [ih dep hdep port]
      change (match evalGraphInputs sem₁ g₁ iface fuel nd.ins with
        | none => none | some args => sem₁ nd.op args out) =
        (match evalGraphInputs sem₂ g₂ iface fuel nd.ins with
        | none => none | some args => sem₂ nd.op args out)
      rw [hargs]
      cases evalGraphInputs sem₂ g₂ iface fuel nd.ins with
      | none => rfl
      | some args => exact hsem n hn nd hf₁ args out

/-- The same closed-region simulation lifts to source denotations. -/
theorem DenotesSource_node_region_congruent (sem₁ sem₂ : Sem V) (g₁ g₂ : List (GNode V))
    (iface : Str → Option V) (region : Str → Prop)
    (hlookup : ∀ n, region n → findNode g₁ n = findNode g₂ n)
    (hclosed : ∀ n, region n → ∀ nd, findNode g₁ n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hsem : ∀ n, region n → ∀ nd, findNode g₁ n = some nd →
      ∀ args out, sem₁ nd.op args out = sem₂ nd.op args out)
    (node : Str) (hn : region node) (out : Str) (value : V) :
    DenotesSource sem₁ g₁ iface (.node node out) value ↔
      DenotesSource sem₂ g₂ iface (.node node out) value := by
  simp only [DenotesSource, evalSource]
  constructor <;> rintro ⟨fuel, h⟩
  · exact ⟨fuel, (evalNode_region_congruent sem₁ sem₂ g₁ g₂ iface region
      hlookup hclosed hsem fuel node hn out).symm.trans h⟩
  · exact ⟨fuel, (evalNode_region_congruent sem₁ sem₂ g₁ g₂ iface region
      hlookup hclosed hsem fuel node hn out).trans h⟩

/-- Connected call inputs may depend on an arbitrary dependency-closed caller
region whose lookups are unchanged and whose operations are not the removed call.
The region may contain cycles; the successful-call-input premise remains explicit. -/
theorem Denotes_graphCall_flattenCallSources_output_of_caller_region
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (bodyNode bodyPort : Str) (hsrc : output.src = .node bodyNode bodyPort)
    (replacement : Str) (f : Str → Str)
    (hbodyLookup : ∀ n,
      findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
        caller body) (f n) =
        (findNode body n).map
          (renameBindIfaceSourceGNode f (graphCallSourceMap interfaceMap callNode.ins)))
    (region : Str → Prop)
    (hroots : ∀ input node port, callNode.ins.lookup input = some (.node node port) → region node)
    (hregionLookup : ∀ n, region n →
      findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body) n =
        findNode caller n)
    (hregionClosed : ∀ n, region n → ∀ nd,
      findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body) n =
        some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hregionNonCall : ∀ n, region n → ∀ nd,
      findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body) n =
        some nd → nd.op ≠ callOp)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      Denotes sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface (f bodyNode) bodyPort value := by
  apply Denotes_graphCall_flattenCallSources_output_of_node_input_preservation
    sem callOp caller callerIface callNode hfind hop body interfaceMap outputs outputName
    output houtput bodyNode bodyPort hsrc replacement f hbodyLookup ?_ hinputs value
  intro input node port hinput v
  apply DenotesSource_node_region_congruent sem
    (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
    (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
    caller callerIface region hregionLookup hregionClosed ?_ node (hroots input node port hinput) port v
  intro n hn nd hfind args out
  simp [graphCallSemWithInputs, hregionNonCall n hn nd hfind]


theorem findNode_remove_other (g : List (GNode V)) (call n : Str) (hne : n ≠ call) :
    findNode (removeCallNode call g) n = findNode g n := by
  simp only [findNode, removeCallNode, List.find?_filter]
  congr 1
  funext nd
  cases hmatch : (nd.name == n) with
  | false => simp
  | true =>
    have heq : nd.name = n := beq_iff_eq.mp hmatch
    have hcall : (nd.name == call) = false := beq_eq_false_iff_ne.mpr (heq ▸ hne)
    simp [hcall]

theorem findNode_append_some (xs ys : List (GNode V)) (n : Str) (nd : GNode V)
    (h : findNode xs n = some nd) : findNode (xs ++ ys) n = some nd := by
  unfold findNode at h ⊢
  rw [List.find?_append, h]
  rfl

theorem rewriteCallGNode_no_reference (call replacement : Str) (nd : GNode V)
    (h : ∀ p ∈ nd.ins, ∀ n out, p.2 = .node n out → n ≠ call) :
    rewriteCallGNode call replacement nd = nd := by
  cases nd with
  | mk name op ins =>
    have hm : ins.map (rewriteCallBinding call replacement) = ins := by
      induction ins with
      | nil => rfl
      | cons p ps ih =>
        have hp : rewriteCallBinding call replacement p = p := by
          cases p with
          | mk key src =>
            cases src with
            | val x => rfl
            | iface x => rfl
            | node n out =>
              have hn := h (key, .node n out) (List.mem_cons_self) n out rfl
              simp [rewriteCallBinding, rewriteCallSrc, beq_eq_false_iff_ne.mpr hn]
        have ht : ps.map (rewriteCallBinding call replacement) = ps := by
          apply ih
          intro p hp n out hs
          exact h p (List.mem_cons_of_mem _ hp) n out hs
        simp [hp, ht]
    simp [rewriteCallGNode, hm]

/-- Lookup of any retained caller declaration is determined by the rewrite.
The appended implementation body cannot shadow it, even if names collide. -/
theorem findNode_flattenCallSources_rewritten
    (call replacement : Str) (f : Str → Str) (interfaceMap : List (Str × Str))
    (inputs : List (Str × Src V)) (caller body : List (GNode V))
    (n : Str) (nd : GNode V) (hne : n ≠ call) (hfind : findNode caller n = some nd) :
    findNode (flattenCallSources call replacement f interfaceMap inputs caller body) n =
      some (rewriteCallGNode call replacement nd) := by
  have hr : findNode (removeCallNode call caller) n = some nd := by
    rw [findNode_remove_other caller call n hne]
    exact hfind
  have hm : findNode (rewriteCallSiteGraph call replacement caller) n =
      some (rewriteCallGNode call replacement nd) := by
    unfold rewriteCallSiteGraph
    rw [findNode_map_preserve_name _ _ (by intro x; rfl), hr]
    rfl
  exact findNode_append_some (rewriteCallSiteGraph call replacement caller)
    (bindIfaceSourceGraph (graphCallSourceMap interfaceMap inputs) (renameGraph f body))
    n (rewriteCallGNode call replacement nd) hm

/-- A caller declaration with no direct reference to the removed call is unchanged. -/
theorem findNode_flattenCallSources_preserved
    (call replacement : Str) (f : Str → Str) (interfaceMap : List (Str × Str))
    (inputs : List (Str × Src V)) (caller body : List (GNode V))
    (n : Str) (nd : GNode V) (hne : n ≠ call) (hfind : findNode caller n = some nd)
    (hno : ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → dep ≠ call) :
    findNode (flattenCallSources call replacement f interfaceMap inputs caller body) n = some nd := by
  simpa [rewriteCallGNode_no_reference call replacement nd hno] using
    findNode_flattenCallSources_rewritten call replacement f interfaceMap inputs caller body n nd hne hfind

/-- The caller-side lookup obligation for source-preserving flattening follows
from the transformation itself; closure and call-output correspondence remain. -/
theorem Denotes_flattenCallSources_caller_equiv_of_closed
    (sem : Sem V) (caller body : List (GNode V)) (iface : Str → Option V)
    (call replacement : Str) (f : Str → Str)
    (interfaceMap : List (Str × Str)) (callInputs : List (Str × Src V))
    (hclosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = call ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (hcall : ∀ out value,
      Denotes sem caller iface call out value ↔
        Denotes sem (flattenCallSources call replacement f interfaceMap callInputs caller body)
          iface replacement out value)
    (n out : Str) (value : V) (hn : n ≠ call) (nd : GNode V)
    (hdecl : findNode caller n = some nd) :
    Denotes sem caller iface n out value ↔
      Denotes sem (flattenCallSources call replacement f interfaceMap callInputs caller body)
        iface n out value := by
  apply Denotes_flattenCallSources_caller_equiv sem caller body iface call replacement f
    interfaceMap callInputs ?_ hclosed hcall n out value hn nd hdecl
  intro node decl hnotcall hnode
  exact findNode_flattenCallSources_rewritten call replacement f interfaceMap callInputs
    caller body node decl hnotcall hnode

/-- A declared caller region closed away from the removed call has unchanged
lookups after flattening. -/
theorem flattenCallSources_region_lookup
    (call replacement : Str) (f : Str → Str) (interfaceMap : List (Str × Str))
    (inputs : List (Str × Src V)) (caller body : List (GNode V))
    (region : Str → Prop)
    (hdecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
    (hexclude : ∀ n, region n → n ≠ call)
    (hclosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep) :
    ∀ n, region n →
      findNode (flattenCallSources call replacement f interfaceMap inputs caller body) n =
        findNode caller n := by
  intro n hn
  obtain ⟨nd, hnode⟩ := hdecl n hn
  rw [hnode]
  apply findNode_flattenCallSources_preserved call replacement f interfaceMap inputs
    caller body n nd (hexclude n hn) hnode
  intro p hp dep out hsrc
  exact hexclude dep (hclosed n hn nd hnode p hp dep out hsrc)

/-- The call-output theorem for a declared caller region whose dependencies stay
inside the region. Its region lookup preservation is derived, not assumed. -/
theorem Denotes_graphCall_flattenCallSources_output_of_closed_caller_region
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (bodyNode bodyPort : Str) (hsrc : output.src = .node bodyNode bodyPort)
    (replacement : Str) (f : Str → Str)
    (hbodyLookup : ∀ n,
      findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
        caller body) (f n) =
        (findNode body n).map
          (renameBindIfaceSourceGNode f (graphCallSourceMap interfaceMap callNode.ins)))
    (region : Str → Prop)
    (hroots : ∀ input node port, callNode.ins.lookup input = some (.node node port) → region node)
    (hdecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
    (hexclude : ∀ n, region n → n ≠ callNode.name)
    (hclosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hnoncall : ∀ n, region n → ∀ nd, findNode caller n = some nd → nd.op ≠ callOp)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      Denotes sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface (f bodyNode) bodyPort value := by
  have hlookup := flattenCallSources_region_lookup callNode.name replacement f interfaceMap
    callNode.ins caller body region hdecl hexclude hclosed
  apply Denotes_graphCall_flattenCallSources_output_of_caller_region sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs outputName output houtput bodyNode bodyPort hsrc
    replacement f hbodyLookup region hroots hlookup ?_ ?_ hinputs value
  · intro n hn nd hflat p hp dep out hsrc
    have hcaller : findNode caller n = some nd := by
      rw [← hlookup n hn]
      exact hflat
    exact hclosed n hn nd hcaller p hp dep out hsrc
  · intro n hn nd hflat
    have hcaller : findNode caller n = some nd := by
      rw [← hlookup n hn]
      exact hflat
    exact hnoncall n hn nd hcaller


theorem findNode_rename_injective (g : List (GNode V)) (f : Str → Str)
    (hinj : Function.Injective f) (n : Str) :
    findNode (renameGraph f g) (f n) = (findNode g n).map (renameGNode f) := by
  simp only [findNode, renameGraph, List.find?_map, Function.comp_def]
  have hp : (fun nd : GNode V => (renameGNode f nd).name == f n) =
      (fun nd => nd.name == n) := by
    funext nd
    change (f nd.name == f n) = (nd.name == n)
    by_cases heq : nd.name = n
    · subst n; simp
    · have hf : f nd.name ≠ f n := fun h => heq (hinj h)
      simp [beq_eq_false_iff_ne.mpr heq, beq_eq_false_iff_ne.mpr hf]
  rw [hp]

theorem bindIfaceSourceGNode_rename (f : Str → Str) (bound : Str → Option (Src V))
    (nd : GNode V) :
    bindIfaceSourceGNode bound (renameGNode f nd) = renameBindIfaceSourceGNode f bound nd := by
  cases nd with
  | mk name op ins =>
    simp [bindIfaceSourceGNode, renameGNode, renameBindIfaceSourceGNode, List.map_map,
      Function.comp_def, bindIfaceSourceBinding, renameBinding,
      renameBindIfaceSourceBinding, renameBindIfaceSourceSrc]

theorem findNode_rewritten_fresh (call replacement : Str) (caller : List (GNode V))
    (f : Str → Str)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ call → ∀ n, nd.name ≠ f n) (n : Str) :
    findNode (rewriteCallSiteGraph call replacement caller) (f n) = none := by
  unfold findNode rewriteCallSiteGraph removeCallNode
  apply List.find?_eq_none.mpr
  intro nd hnd
  obtain ⟨original, horiginal, heq⟩ := List.mem_map.mp hnd
  obtain ⟨hmem, hnot⟩ := List.mem_filter.mp horiginal
  have hne : original.name ≠ call := by
    simpa using hnot
  intro hmatch
  have hname : original.name = f n := by
    have h := beq_iff_eq.mp hmatch
    simpa [← heq, rewriteCallGNode] using h
  exact hfresh original hmem hne n hname

theorem findNode_flattenCallSources_body_fresh
    (call replacement : Str) (f : Str → Str) (hinj : Function.Injective f)
    (interfaceMap : List (Str × Str)) (inputs : List (Str × Src V))
    (caller body : List (GNode V))
    (hfresh : ∀ nd ∈ caller, nd.name ≠ call → ∀ n, nd.name ≠ f n) :
    ∀ n, findNode (flattenCallSources call replacement f interfaceMap inputs caller body) (f n) =
      (findNode body n).map (renameBindIfaceSourceGNode f (graphCallSourceMap interfaceMap inputs)) := by
  intro n
  unfold flattenCallSources
  unfold findNode at *
  rw [List.find?_append]
  have hnone : (rewriteCallSiteGraph call replacement caller).find?
      (fun nd => nd.name == f n) = none :=
    findNode_rewritten_fresh call replacement caller f hfresh n
  rw [hnone]
  simp only [Option.none_or]
  change findNode (bindIfaceSourceGraph (graphCallSourceMap interfaceMap inputs) (renameGraph f body)) (f n) = _
  unfold bindIfaceSourceGraph
  rw [findNode_map_preserve_name _ _ (by intro nd; rfl), findNode_rename_injective body f hinj n]
  cases h : body.find? (fun x => x.name == n) with
  | none => simp [findNode, h]
  | some nd => simp [findNode, h, bindIfaceSourceGNode_rename]

/-- Source-preserving call-output flattening from structural caller-region and
namespace assumptions, without assuming caller-region or body lookup equalities. -/
theorem Denotes_graphCall_flattenCallSources_output_of_structural_conditions
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (bodyNode bodyPort : Str) (hsrc : output.src = .node bodyNode bodyPort)
    (replacement : Str) (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (region : Str → Prop)
    (hroots : ∀ input node port, callNode.ins.lookup input = some (.node node port) → region node)
    (hdecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
    (hexclude : ∀ n, region n → n ≠ callNode.name)
    (hclosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hnoncall : ∀ n, region n → ∀ nd, findNode caller n = some nd → nd.op ≠ callOp)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      Denotes sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface (f bodyNode) bodyPort value := by
  apply Denotes_graphCall_flattenCallSources_output_of_closed_caller_region
    sem callOp caller callerIface callNode hfind hop body interfaceMap outputs outputName
    output houtput bodyNode bodyPort hsrc replacement f ?_ region hroots hdecl hexclude
    hclosed hnoncall hinputs value
  exact findNode_flattenCallSources_body_fresh callNode.name replacement f hinj
    interfaceMap callNode.ins caller body hfresh



theorem DenotesGraphOutput_source_iff (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (outputs : List (GOutput V)) (name : Str)
    (output : GOutput V) (hfind : findGraphOutput outputs name = some output) (value : V) :
    DenotesGraphOutput sem g iface outputs name value ↔
      DenotesSource sem g iface output.src value := by
  simp [DenotesGraphOutput, evalGraphOutput, hfind, DenotesSource]

/-- Source-preserving inlining also preserves graph-output sources, including
literal and interface outputs as well as node ports. -/
theorem DenotesSource_inlineIfaceSources_into_congruent (sem : Sem V)
    (body flat : List (GNode V)) (iface : Str → Option V)
    (f : Str → Str) (bound : Str → Option (Src V)) (resolved : Str → Option V)
    (hlookup : ∀ n, findNode flat (f n) =
      (findNode body n).map (renameBindIfaceSourceGNode f bound))
    (hifaceSource : ∀ i value,
      DenotesSource sem flat iface (bindIfaceSourceSrc bound (.iface i)) value ↔
        mergeIface resolved iface i = some value)
    (src : Src V) (value : V) :
    DenotesSource sem flat iface (renameBindIfaceSourceSrc f bound src) value ↔
      DenotesSource sem body (mergeIface resolved iface) src value := by
  cases src with
  | val v => simp [renameBindIfaceSourceSrc, renameSrc, bindIfaceSourceSrc, DenotesSource, evalSource]
  | iface i =>
    simpa [renameBindIfaceSourceSrc, renameSrc, DenotesSource, evalSource] using hifaceSource i value
  | node n out =>
    simpa [renameBindIfaceSourceSrc, renameSrc, bindIfaceSourceSrc, DenotesSource, evalSource, Denotes] using
      Denotes_inlineIfaceSources_into_congruent sem body flat iface f bound resolved
        hlookup hifaceSource n out value

/-- A named graph-call output of any source kind has the same denotation as
its source-preserving, namespaced copy. -/
theorem Denotes_graphCall_flattenCallSources_any_output_iff (sem : Sem V)
    (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (replacement : Str) (f : Str → Str)
    (hlookup : ∀ n,
      findNode (flattenCallSources callNode.name replacement f interfaceMap callNode.ins
        caller body) (f n) =
        (findNode body n).map
          (renameBindIfaceSourceGNode f (graphCallSourceMap interfaceMap callNode.ins)))
    (hsource : ∀ args,
      (∃ fuel, evalGraphInputs
        (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface fuel callNode.ins = some args) →
      ∀ name value,
        DenotesSource sem
          (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
          callerIface
          (bindIfaceSourceSrc (graphCallSourceMap interfaceMap callNode.ins) (.iface name)) value ↔
        mergeIface (graphCallIface callerIface interfaceMap args) callerIface name = some value)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      DenotesSource sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface
        (renameBindIfaceSourceSrc f (graphCallSourceMap interfaceMap callNode.ins) output.src)
        value := by
  rw [Denotes_graphCallSemWithInputs_call_iff sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs outputName value]
  constructor
  · rintro ⟨args, ⟨fuel, hargs⟩, houtputValue⟩
    have hbody := (DenotesGraphOutput_source_iff sem body
      (graphCallIface callerIface interfaceMap args) outputs outputName output houtput value).mp houtputValue
    have hsim := DenotesSource_inlineIfaceSources_into_congruent sem body
      (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
      callerIface f (graphCallSourceMap interfaceMap callNode.ins)
      (graphCallIface callerIface interfaceMap args) hlookup (hsource args ⟨fuel, hargs⟩)
      output.src value
    rw [← graphCallIface_mergeIface callerIface interfaceMap args] at hsim
    exact hsim.mpr hbody
  · intro hflat
    obtain ⟨args, fuel, hargs⟩ := hinputs
    have hsim := DenotesSource_inlineIfaceSources_into_congruent sem body
      (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
      callerIface f (graphCallSourceMap interfaceMap callNode.ins)
      (graphCallIface callerIface interfaceMap args) hlookup (hsource args ⟨fuel, hargs⟩)
      output.src value
    rw [← graphCallIface_mergeIface callerIface interfaceMap args] at hsim
    exact ⟨args, ⟨fuel, hargs⟩,
      (DenotesGraphOutput_source_iff sem body
        (graphCallIface callerIface interfaceMap args) outputs outputName output houtput value).mpr
        (hsim.mp hflat)⟩

/-- Structural source-preserving flattening covers every declared graph-output
source kind under the same namespace and caller-region assumptions. -/
theorem Denotes_graphCall_flattenCallSources_any_output_of_structural_conditions
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (replacement : Str) (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (region : Str → Prop)
    (hroots : ∀ input node port, callNode.ins.lookup input = some (.node node port) → region node)
    (hdecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
    (hexclude : ∀ n, region n → n ≠ callNode.name)
    (hclosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hnoncall : ∀ n, region n → ∀ nd, findNode caller n = some nd → nd.op ≠ callOp)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      DenotesSource sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface
        (renameBindIfaceSourceSrc f (graphCallSourceMap interfaceMap callNode.ins) output.src)
        value := by
  have hregion := flattenCallSources_region_lookup callNode.name replacement f interfaceMap
    callNode.ins caller body region hdecl hexclude hclosed
  have hpreserve : ∀ input src, callNode.ins.lookup input = some src → ∀ v,
      DenotesSource sem
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        callerIface src v ↔
      DenotesSource (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface src v := by
    intro input src hinput v
    cases src with
    | val x => simp [DenotesSource, evalSource]
    | iface x => simp [DenotesSource, evalSource]
    | node n port =>
      apply DenotesSource_node_region_congruent sem
        (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
        caller callerIface region hregion ?_ ?_ n (hroots input n port hinput) port v
      · intro name hn nd hflat p hp dep out hs
        have hc : findNode caller name = some nd := by rw [← hregion name hn]; exact hflat
        exact hclosed name hn nd hc p hp dep out hs
      · intro name hn nd hflat args out
        have hc : findNode caller name = some nd := by rw [← hregion name hn]; exact hflat
        simp [graphCallSemWithInputs, hnoncall name hn nd hc]
  apply Denotes_graphCall_flattenCallSources_any_output_iff sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs outputName output houtput replacement f
    (findNode_flattenCallSources_body_fresh callNode.name replacement f hinj interfaceMap
      callNode.ins caller body hfresh) ?_ hinputs value
  intro args hargs name v
  obtain ⟨fuel, hargs⟩ := hargs
  exact graphCall_source_correspondence_of_input_preservation
    (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs) sem caller
    (flattenCallSources callNode.name replacement f interfaceMap callNode.ins caller body)
    callerIface interfaceMap callNode.ins args fuel hargs hpreserve name v


/-- An undeclared graph output cannot be produced by a connected graph call. -/
theorem graphCall_missing_output_undefined (sem : Sem V)
    (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (hmissing : findGraphOutput outputs outputName = none) (value : V) :
    ¬ Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface callNode.name outputName value := by
  intro h
  obtain ⟨args, _, fuel, hvalue⟩ :=
    (Denotes_graphCallSemWithInputs_call_iff sem callOp caller callerIface
      callNode hfind hop body interfaceMap outputs outputName value).mp h
  simp [evalGraphOutput, hmissing] at hvalue



/-- Rewrite each call port to its own source; non-call sources stay unchanged. -/
def rewriteCallPortSrc (call : Str) (route : Str → Src V) : Src V → Src V
  | .node n out => if n == call then route out else .node n out
  | .val v => .val v
  | .iface i => .iface i

def rewriteCallPortBinding (call : Str) (route : Str → Src V)
    (p : Str × Src V) : Str × Src V := (p.1, rewriteCallPortSrc call route p.2)

def rewriteCallPortGNode (call : Str) (route : Str → Src V) (nd : GNode V) : GNode V :=
  { nd with ins := nd.ins.map (rewriteCallPortBinding call route) }

def rewriteCallPortGraph (call : Str) (route : Str → Src V) (caller : List (GNode V)) :
    List (GNode V) := (removeCallNode call caller).map (rewriteCallPortGNode call route)

/-- Map each declared graph output to the copied body source. Missing outputs
point to a caller-selected node which must be absent in the flattened graph. -/
def graphCallOutputRoute (outputs : List (GOutput V)) (f : Str → Str)
    (bound : Str → Option (Src V)) (missing : Str) (out : Str) : Src V :=
  match findGraphOutput outputs out with
  | none => .node missing out
  | some output => renameBindIfaceSourceSrc f bound output.src

/-- Source-preserving flattening with an independent destination per output. -/
def flattenCallPorts (call : Str) (f : Str → Str) (interfaceMap : List (Str × Str))
    (inputs : List (Str × Src V)) (outputs : List (GOutput V)) (missing : Str)
    (caller body : List (GNode V)) : List (GNode V) :=
  let bound := graphCallSourceMap interfaceMap inputs
  rewriteCallPortGraph call (graphCallOutputRoute outputs f bound missing) caller ++
    bindIfaceSourceGraph bound (renameGraph f body)

/-- Retained caller declarations win lookups, independent of body collisions. -/
theorem findNode_flattenCallPorts_rewritten
    (call : Str) (f : Str → Str) (interfaceMap : List (Str × Str))
    (inputs : List (Str × Src V)) (outputs : List (GOutput V)) (missing : Str)
    (caller body : List (GNode V)) (n : Str) (nd : GNode V)
    (hne : n ≠ call) (hfind : findNode caller n = some nd) :
    findNode (flattenCallPorts call f interfaceMap inputs outputs missing caller body) n =
      some (rewriteCallPortGNode call
        (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap inputs) missing) nd) := by
  have hr : findNode (removeCallNode call caller) n = some nd := by
    rw [findNode_remove_other caller call n hne]
    exact hfind
  have hm : findNode (rewriteCallPortGraph call
      (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap inputs) missing) caller) n =
      some (rewriteCallPortGNode call
        (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap inputs) missing) nd) := by
    unfold rewriteCallPortGraph
    rw [findNode_map_preserve_name _ _ (by intro x; rfl), hr]
    rfl
  exact findNode_append_some _ _ n _ hm

/-- Fresh names ensure every copied body lookup resolves to the intended node. -/
theorem findNode_flattenCallPorts_body_fresh
    (call : Str) (f : Str → Str) (hinj : Function.Injective f)
    (interfaceMap : List (Str × Str)) (inputs : List (Str × Src V))
    (outputs : List (GOutput V)) (missing : Str) (caller body : List (GNode V))
    (hfresh : ∀ nd ∈ caller, nd.name ≠ call → ∀ n, nd.name ≠ f n) :
    ∀ n, findNode (flattenCallPorts call f interfaceMap inputs outputs missing caller body) (f n) =
      (findNode body n).map (renameBindIfaceSourceGNode f (graphCallSourceMap interfaceMap inputs)) := by
  intro n
  have hnone : findNode (rewriteCallPortGraph call
      (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap inputs) missing) caller) (f n) = none := by
    unfold findNode rewriteCallPortGraph removeCallNode
    apply List.find?_eq_none.mpr
    intro nd hnd
    obtain ⟨original, horiginal, heq⟩ := List.mem_map.mp hnd
    obtain ⟨hmem, hnot⟩ := List.mem_filter.mp horiginal
    have hne : original.name ≠ call := by simpa using hnot
    intro hmatch
    have hname : original.name = f n := by
      have h := beq_iff_eq.mp hmatch
      simpa [← heq, rewriteCallPortGNode] using h
    exact hfresh original hmem hne n hname
  unfold flattenCallPorts findNode at *
  rw [List.find?_append, hnone]
  simp only [Option.none_or]
  change findNode (bindIfaceSourceGraph (graphCallSourceMap interfaceMap inputs) (renameGraph f body)) (f n) = _
  unfold bindIfaceSourceGraph
  rw [findNode_map_preserve_name _ _ (by intro nd; rfl), findNode_rename_injective body f hinj n]
  cases h : body.find? (fun x => x.name == n) with
  | none => simp [findNode, h]
  | some nd => simp [findNode, h, bindIfaceSourceGNode_rename]

private theorem evalGraphInputs_as_sourceBindings (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (fuel : Nat) (ins : List (Str × Src V)) :
    evalGraphInputs sem g iface fuel ins = evalSourceBindings sem g iface fuel ins := by
  unfold evalGraphInputs evalSourceBindings
  apply allSome_congruent
  intro p
  exact (evalSourceBinding_raw sem g iface fuel p).symm

private theorem evalSourceBindings_port_map (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (fuel : Nat) (call : Str) (route : Str → Src V)
    (ins : List (Str × Src V)) :
    evalSourceBindings sem g iface fuel (ins.map (rewriteCallPortBinding call route)) =
      allSome (fun p => evalSourceBinding sem g iface fuel (rewriteCallPortBinding call route p)) ins := by
  induction ins with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, evalSourceBindings, allSome] at *; rw [ih]

private theorem evalSourceBinding_le (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (p : Str × Src V) (value : Str × V)
    (h : evalSourceBinding sem g iface fuel p = some value) :
    evalSourceBinding sem g iface fuel' p = some value := by
  obtain ⟨v, hv, hp⟩ := Option.map_eq_some_iff.mp h
  have hv' := evalSource_le sem g iface hle p.2 v hv
  exact Option.map_eq_some_iff.mpr ⟨v, hv', hp⟩

/-- Forward simulation of arbitrary caller-port routing. The route's denotation
can be a node, literal or interface and may require a different fuel bound. -/
theorem evalNode_callPort_rewrite_forward
    (semCaller semFlat : Sem V) (caller target : List (GNode V))
    (iface : Str → Option V) (call : Str) (route : Str → Src V)
    (hlookup : ∀ n nd, n ≠ call → findNode caller n = some nd →
      findNode target n = some (rewriteCallPortGNode call route nd))
    (hsem : ∀ n nd, n ≠ call → findNode caller n = some nd → ∀ args out,
      semCaller nd.op args out = semFlat nd.op args out)
    (hcall : ∀ out v, Denotes semCaller caller iface call out v →
      DenotesSource semFlat target iface (route out) v) :
    ∀ fuel n out, n ≠ call → ∀ v,
      evalNode semCaller caller iface fuel n out = some v →
        Denotes semFlat target iface n out v := by
  intro fuel
  induction fuel with
  | zero => intro n out hn v h; simp [evalNode] at h
  | succ fuel ih =>
    intro n out hn v h
    rw [evalNode] at h
    cases hnode : findNode caller n with
    | none => simp [hnode] at h
    | some nd =>
      simp only [hnode] at h
      change (match evalGraphInputs semCaller caller iface fuel nd.ins with
        | none => none | some args => semCaller nd.op args out) = some v at h
      rw [evalGraphInputs_as_sourceBindings] at h
      cases hinputs : evalSourceBindings semCaller caller iface fuel nd.ins with
      | none => simp [hinputs] at h
      | some args =>
        simp only [hinputs] at h
        let oldInput := fun k p => evalSourceBinding semCaller caller iface k p
        let newInput := fun k p => evalSourceBinding semFlat target iface k
          (rewriteCallPortBinding call route p)
        have hden : ∀ p, p ∈ nd.ins → ∀ value, oldInput fuel p = some value →
            ∃ k, newInput k p = some value := by
          intro p _ value hp
          obtain ⟨w, hw, hpair⟩ := Option.map_eq_some_iff.mp hp
          subst value
          cases hs : p.2 with
          | val x =>
            have hx : x = w := by simpa [evalSource, hs] using hw
            subst w
            exact ⟨0, by simp [newInput, evalSourceBinding, evalSource,
              rewriteCallPortBinding, rewriteCallPortSrc, hs]⟩
          | iface x =>
            refine ⟨0, ?_⟩
            simpa [newInput, evalSourceBinding, evalSource, rewriteCallPortBinding,
              rewriteCallPortSrc, hs, oldInput] using hp
          | node m o =>
            by_cases hm : m = call
            · subst m
              have hv : evalNode semCaller caller iface fuel call o = some w := by
                simpa [evalSource, hs] using hw
              obtain ⟨k, hk⟩ := hcall o w ⟨fuel, hv⟩
              refine ⟨k, ?_⟩
              simp [newInput, evalSourceBinding, rewriteCallPortBinding,
                rewriteCallPortSrc, hs, hk]
            · have hv : evalNode semCaller caller iface fuel m o = some w := by
                simpa [evalSource, hs] using hw
              obtain ⟨k, hk⟩ := ih m o hm w hv
              refine ⟨k, ?_⟩
              simp [newInput, evalSourceBinding, evalSource, rewriteCallPortBinding,
                rewriteCallPortSrc, hs, hm, hk]
        have hmono : ∀ k k' p value, k ≤ k' → newInput k p = some value →
            newInput k' p = some value := by
          intro k k' p value hle hp
          exact evalSourceBinding_le semFlat target iface hle
            (rewriteCallPortBinding call route p) value hp
        have hold : allSome (oldInput fuel) nd.ins = some args := hinputs
        obtain ⟨k, hk⟩ := allSome_at_common_fuel oldInput newInput nd.ins args fuel hold hden hmono
        have ht := hlookup n nd hn hnode
        refine ⟨k + 1, ?_⟩
        rw [evalNode, ht]
        simp only [rewriteCallPortGNode]
        change (match evalGraphInputs semFlat target iface k
            (nd.ins.map (rewriteCallPortBinding call route)) with
          | none => none | some args => semFlat nd.op args out) = some v
        rw [evalGraphInputs_as_sourceBindings, evalSourceBindings_port_map]
        change (match allSome (newInput k) nd.ins with
          | none => none | some args => semFlat nd.op args out) = some v
        rw [hk]
        exact (hsem n nd hn hnode args out).symm.trans h

/-- Reverse simulation requires ordinary caller dependencies to be declared and
requires each routed call port to preserve denotation in both directions. -/
theorem evalNode_callPort_rewrite_reverse
    (semCaller semFlat : Sem V) (caller target : List (GNode V))
    (iface : Str → Option V) (call : Str) (route : Str → Src V)
    (hlookup : ∀ n nd, n ≠ call → findNode caller n = some nd →
      findNode target n = some (rewriteCallPortGNode call route nd))
    (hsem : ∀ n nd, n ≠ call → findNode caller n = some nd → ∀ args out,
      semCaller nd.op args out = semFlat nd.op args out)
    (hclosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = call ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (hcall : ∀ out v, Denotes semCaller caller iface call out v ↔
      DenotesSource semFlat target iface (route out) v) :
    ∀ fuel n out, n ≠ call → ∀ nd, findNode caller n = some nd → ∀ v,
      evalNode semFlat target iface fuel n out = some v →
        Denotes semCaller caller iface n out v := by
  intro fuel
  induction fuel with
  | zero => intro n out hn nd hnode v h; simp [evalNode] at h
  | succ fuel ih =>
    intro n out hn nd hnode v h
    rw [evalNode, hlookup n nd hn hnode] at h
    simp only [rewriteCallPortGNode] at h
    change (match evalGraphInputs semFlat target iface fuel
        (nd.ins.map (rewriteCallPortBinding call route)) with
      | none => none | some args => semFlat nd.op args out) = some v at h
    rw [evalGraphInputs_as_sourceBindings, evalSourceBindings_port_map] at h
    let oldInput := fun k p => evalSourceBinding semFlat target iface k
      (rewriteCallPortBinding call route p)
    let newInput := fun k p => evalSourceBinding semCaller caller iface k p
    change (match allSome (oldInput fuel) nd.ins with
      | none => none | some args => semFlat nd.op args out) = some v at h
    cases hinputs : allSome (oldInput fuel) nd.ins with
    | none => simp [hinputs] at h
    | some args =>
      simp only [hinputs] at h
      have hmem : nd ∈ caller := List.mem_of_find?_eq_some hnode
      have hden : ∀ p, p ∈ nd.ins → ∀ value, oldInput fuel p = some value →
          ∃ k, newInput k p = some value := by
        intro p hpMem value hp
        change (evalSource semFlat target iface fuel (rewriteCallPortSrc call route p.2)).map
          (fun w => (p.1, w)) = some value at hp
        obtain ⟨w, hw, hpair⟩ := Option.map_eq_some_iff.mp hp
        subst value
        cases hs : p.2 with
        | val x =>
          have hx : x = w := by
            simpa [oldInput, rewriteCallPortBinding, rewriteCallPortSrc, evalSource, hs] using hw
          subst w
          exact ⟨0, by simp [newInput, evalSourceBinding, evalSource, hs]⟩
        | iface x =>
          refine ⟨0, ?_⟩
          simpa [newInput, evalSourceBinding, evalSource, rewriteCallPortBinding,
            rewriteCallPortSrc, hs, oldInput] using hp
        | node m o =>
          have hdep := hclosed nd hmem p hpMem
          simp only [hs] at hdep
          by_cases hm : m = call
          · subst m
            have hv : evalSource semFlat target iface fuel (route o) = some w := by
              simpa [oldInput, rewriteCallPortBinding, rewriteCallPortSrc, hs] using hw
            obtain ⟨k, hk⟩ := (hcall o w).mpr ⟨fuel, hv⟩
            exact ⟨k, by simp [newInput, evalSourceBinding, evalSource, hs, hk]⟩
          · have hdecl : ∃ md, findNode caller m = some md := by
              rcases hdep with hcall' | hdecl
              · exact (hm hcall').elim
              · exact hdecl
            obtain ⟨md, hmd⟩ := hdecl
            have hv : evalNode semFlat target iface fuel m o = some w := by
              simpa [oldInput, rewriteCallPortBinding, rewriteCallPortSrc, evalSource,
                hs, hm] using hw
            obtain ⟨k, hk⟩ := ih m o hm md hmd w hv
            exact ⟨k, by simp [newInput, evalSourceBinding, evalSource, hs, hk]⟩
      have hmono : ∀ k k' p value, k ≤ k' → newInput k p = some value →
          newInput k' p = some value := by
        intro k k' p value hle hp
        exact evalSourceBinding_le semCaller caller iface hle p value hp
      obtain ⟨k, hk⟩ := allSome_at_common_fuel oldInput newInput nd.ins args fuel hinputs hden hmono
      refine ⟨k + 1, ?_⟩
      rw [evalNode, hnode]
      change (match evalGraphInputs semCaller caller iface k nd.ins with
        | none => none | some args => semCaller nd.op args out) = some v
      rw [evalGraphInputs_as_sourceBindings]
      change (match allSome (newInput k) nd.ins with
        | none => none | some args => semCaller nd.op args out) = some v
      rw [hk]
      exact (hsem n nd hn hnode args out).trans h

/-- Caller denotation equivalence for a port-aware rewrite, given an explicit
per-port semantic correspondence and preserved ordinary caller lookups. -/
theorem Denotes_callPort_rewrite_equiv
    (semCaller semFlat : Sem V) (caller target : List (GNode V))
    (iface : Str → Option V) (call : Str) (route : Str → Src V)
    (hlookup : ∀ n nd, n ≠ call → findNode caller n = some nd →
      findNode target n = some (rewriteCallPortGNode call route nd))
    (hsem : ∀ n nd, n ≠ call → findNode caller n = some nd → ∀ args out,
      semCaller nd.op args out = semFlat nd.op args out)
    (hclosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = call ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (hcall : ∀ out v, Denotes semCaller caller iface call out v ↔
      DenotesSource semFlat target iface (route out) v)
    (n out : Str) (value : V) (hn : n ≠ call) (nd : GNode V)
    (hdecl : findNode caller n = some nd) :
    Denotes semCaller caller iface n out value ↔ Denotes semFlat target iface n out value := by
  constructor
  · rintro ⟨fuel, h⟩
    exact evalNode_callPort_rewrite_forward semCaller semFlat caller target iface call route
      hlookup hsem (fun out value => (hcall out value).mp) fuel n out hn value h
  · rintro ⟨fuel, h⟩
    exact evalNode_callPort_rewrite_reverse semCaller semFlat caller target iface call route
      hlookup hsem hclosed hcall fuel n out hn nd hdecl value h

theorem rewriteCallPortGNode_no_reference (call : Str) (route : Str → Src V) (nd : GNode V)
    (h : ∀ p ∈ nd.ins, ∀ n out, p.2 = .node n out → n ≠ call) :
    rewriteCallPortGNode call route nd = nd := by
  cases nd with
  | mk name op ins =>
    have hm : ins.map (rewriteCallPortBinding call route) = ins := by
      induction ins with
      | nil => rfl
      | cons p ps ih =>
        have hp : rewriteCallPortBinding call route p = p := by
          cases p with
          | mk key src =>
            cases src with
            | val x => rfl
            | iface x => rfl
            | node n out =>
              have hn := h (key, .node n out) (List.mem_cons_self) n out rfl
              simp [rewriteCallPortBinding, rewriteCallPortSrc, beq_eq_false_iff_ne.mpr hn]
        have ht : ps.map (rewriteCallPortBinding call route) = ps := by
          apply ih
          intro p hp n out hs
          exact h p (List.mem_cons_of_mem _ hp) n out hs
        simp [hp, ht]
    simp [rewriteCallPortGNode, hm]


/-- A dependency-closed, declared caller region excluding the call is left
unchanged by the port-aware rewrite. -/
theorem flattenCallPorts_region_lookup
    (call : Str) (f : Str → Str) (interfaceMap : List (Str × Str))
    (inputs : List (Str × Src V)) (outputs : List (GOutput V)) (missing : Str)
    (caller body : List (GNode V)) (region : Str → Prop)
    (hdecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
    (hexclude : ∀ n, region n → n ≠ call)
    (hclosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep) :
    ∀ n, region n → findNode (flattenCallPorts call f interfaceMap inputs outputs missing caller body) n =
      findNode caller n := by
  intro n hn
  obtain ⟨nd, hnode⟩ := hdecl n hn
  have hno : ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → dep ≠ call := by
    intro p hp dep out hs
    exact hexclude dep (hclosed n hn nd hnode p hp dep out hs)
  have hret := findNode_flattenCallPorts_rewritten call f interfaceMap inputs outputs missing
    caller body n nd (hexclude n hn) hnode
  rw [rewriteCallPortGNode_no_reference call
    (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap inputs) missing) nd hno] at hret
  exact hret.trans hnode.symm


/-- Graph-call source correspondence into any graph containing the copied body. -/
theorem Denotes_graphCall_output_into_target_iff (sem : Sem V)
    (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (outputName : Str) (output : GOutput V)
    (houtput : findGraphOutput outputs outputName = some output)
    (target : List (GNode V)) (f : Str → Str)
    (hlookup : ∀ n,
      findNode target (f n) =
        (findNode body n).map
          (renameBindIfaceSourceGNode f (graphCallSourceMap interfaceMap callNode.ins)))
    (hsource : ∀ args,
      (∃ fuel, evalGraphInputs
        (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface fuel callNode.ins = some args) →
      ∀ name value,
        DenotesSource sem
          target
          callerIface
          (bindIfaceSourceSrc (graphCallSourceMap interfaceMap callNode.ins) (.iface name)) value ↔
        mergeIface (graphCallIface callerIface interfaceMap args) callerIface name = some value)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (value : V) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface callNode.name outputName value ↔
      DenotesSource sem
        target
        callerIface
        (renameBindIfaceSourceSrc f (graphCallSourceMap interfaceMap callNode.ins) output.src)
        value := by
  rw [Denotes_graphCallSemWithInputs_call_iff sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs outputName value]
  constructor
  · rintro ⟨args, ⟨fuel, hargs⟩, houtputValue⟩
    have hbody := (DenotesGraphOutput_source_iff sem body
      (graphCallIface callerIface interfaceMap args) outputs outputName output houtput value).mp houtputValue
    have hsim := DenotesSource_inlineIfaceSources_into_congruent sem body
      target
      callerIface f (graphCallSourceMap interfaceMap callNode.ins)
      (graphCallIface callerIface interfaceMap args) hlookup (hsource args ⟨fuel, hargs⟩)
      output.src value
    rw [← graphCallIface_mergeIface callerIface interfaceMap args] at hsim
    exact hsim.mpr hbody
  · intro hflat
    obtain ⟨args, fuel, hargs⟩ := hinputs
    have hsim := DenotesSource_inlineIfaceSources_into_congruent sem body
      target
      callerIface f (graphCallSourceMap interfaceMap callNode.ins)
      (graphCallIface callerIface interfaceMap args) hlookup (hsource args ⟨fuel, hargs⟩)
      output.src value
    rw [← graphCallIface_mergeIface callerIface interfaceMap args] at hsim
    exact ⟨args, ⟨fuel, hargs⟩,
      (DenotesGraphOutput_source_iff sem body
        (graphCallIface callerIface interfaceMap args) outputs outputName output houtput value).mpr
        (hsim.mp hflat)⟩


theorem DenotesSource_missing_node_false (sem : Sem V) (g : List (GNode V))
    (iface : Str → Option V) (node out : Str) (hmissing : findNode g node = none) (v : V) :
    ¬ DenotesSource sem g iface (.node node out) v := by
  rintro ⟨fuel, h⟩
  cases fuel <;> simp [evalSource, evalNode, hmissing] at h

/-- The graph-call contract for every port follows from the output-source
simulation; missing ports route to a node absent from the target graph. -/
theorem graphCall_flattenCallPorts_route_contract
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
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
    (hnoncall : ∀ n, region n → ∀ nd, findNode caller n = some nd → nd.op ≠ callOp)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args) :
    ∀ out value,
      Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
          caller callerIface callNode.name out value ↔
      DenotesSource sem (flattenCallPorts callNode.name f interfaceMap callNode.ins
          outputs missing caller body) callerIface
        (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing out) value := by
  let target := flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body
  let callSem := graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs
  have hregion : ∀ n, region n → findNode target n = findNode caller n :=
    flattenCallPorts_region_lookup callNode.name f interfaceMap callNode.ins outputs missing
      caller body region hdecl hexclude hclosed
  have hpreserve : ∀ input src, callNode.ins.lookup input = some src → ∀ v,
      DenotesSource sem target callerIface src v ↔ DenotesSource callSem caller callerIface src v := by
    intro input src hinput v
    cases src with
    | val x => simp [DenotesSource, evalSource]
    | iface x => simp [DenotesSource, evalSource]
    | node n port =>
      apply DenotesSource_node_region_congruent sem callSem target caller callerIface region
        hregion ?_ ?_ n (hroots input n port hinput) port v
      · intro name hn nd hflat p hp dep out hs
        have hc : findNode caller name = some nd := by rw [← hregion name hn]; exact hflat
        exact hclosed name hn nd hc p hp dep out hs
      · intro name hn nd hflat args out
        have hc : findNode caller name = some nd := by rw [← hregion name hn]; exact hflat
        simp [callSem, graphCallSemWithInputs, hnoncall name hn nd hc]
  have hsource : ∀ args,
      (∃ fuel, evalGraphInputs callSem caller callerIface fuel callNode.ins = some args) →
      ∀ name value,
        DenotesSource sem target callerIface
          (bindIfaceSourceSrc (graphCallSourceMap interfaceMap callNode.ins) (.iface name)) value ↔
        mergeIface (graphCallIface callerIface interfaceMap args) callerIface name = some value := by
    intro args hargs name v
    obtain ⟨fuel, hargs⟩ := hargs
    exact graphCall_source_correspondence_of_input_preservation callSem sem caller target
      callerIface interfaceMap callNode.ins args fuel hargs hpreserve name v
  have hbody := findNode_flattenCallPorts_body_fresh callNode.name f hinj interfaceMap
    callNode.ins outputs missing caller body hfresh
  intro out value
  cases hout : findGraphOutput outputs out with
  | none =>
    have hc := graphCall_missing_output_undefined sem callOp caller callerIface callNode hfind hop
      body interfaceMap outputs out hout value
    have ht := DenotesSource_missing_node_false sem target callerIface missing out hmissing value
    simpa [graphCallOutputRoute, hout] using (Iff.intro (fun h => (hc h).elim) (fun h => (ht h).elim))
  | some output =>
    have hc := Denotes_graphCall_output_into_target_iff sem callOp caller callerIface
      callNode hfind hop body interfaceMap outputs out output hout target f hbody hsource hinputs value
    simpa [graphCallOutputRoute, hout] using hc


/-- Complete caller denotation equivalence for a single graph call with
per-port routing, under explicit namespace, dependency and semantic conditions. -/
theorem Denotes_flattenCallPorts_caller_equiv
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (missing : Str)
    (hmissing : findNode (flattenCallPorts callNode.name f interfaceMap callNode.ins
      outputs missing caller body) missing = none)
    (region : Str → Prop)
    (hroots : ∀ input node port, callNode.ins.lookup input = some (.node node port) → region node)
    (hregionDecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
    (hexclude : ∀ n, region n → n ≠ callNode.name)
    (hregionClosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hregionNonCall : ∀ n, region n → ∀ nd, findNode caller n = some nd → nd.op ≠ callOp)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (hcallerClosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = callNode.name ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (hcallerNonCall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp)
    (node out : Str) (value : V) (hne : node ≠ callNode.name) (nd : GNode V)
    (hnode : findNode caller node = some nd) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface node out value ↔
      Denotes sem (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body)
        callerIface node out value := by
  apply Denotes_callPort_rewrite_equiv
    (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs) sem caller
    (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body)
    callerIface callNode.name
    (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing)
    ?_ ?_ hcallerClosed ?_ node out value hne nd hnode
  · intro n decl hnotcall hdecl
    exact findNode_flattenCallPorts_rewritten callNode.name f interfaceMap callNode.ins
      outputs missing caller body n decl hnotcall hdecl
  · intro n decl hnotcall hdecl args port
    simp [graphCallSemWithInputs, hcallerNonCall n decl hnotcall hdecl]
  · exact graphCall_flattenCallPorts_route_contract sem callOp caller callerIface callNode
      hfind hop body interfaceMap outputs f hinj hfresh missing hmissing region hroots hregionDecl
      hexclude hregionClosed hregionNonCall hinputs


/-- A missing-output sentinel is absent when distinct from all retained caller
names and all namespaced body declarations. -/
theorem flattenCallPorts_missing_fresh
    (call : Str) (f : Str → Str) (interfaceMap : List (Str × Str))
    (inputs : List (Str × Src V)) (outputs : List (GOutput V)) (missing : Str)
    (caller body : List (GNode V))
    (hcaller : ∀ nd ∈ caller, nd.name ≠ call → nd.name ≠ missing)
    (hbody : ∀ nd ∈ body, f nd.name ≠ missing) :
    findNode (flattenCallPorts call f interfaceMap inputs outputs missing caller body) missing = none := by
  unfold findNode flattenCallPorts
  apply List.find?_eq_none.mpr
  intro nd hmem hmatch
  rcases List.mem_append.mp hmem with hcallerMem | hbodyMem
  · unfold rewriteCallPortGraph removeCallNode at hcallerMem
    obtain ⟨original, hfiltered, heq⟩ := List.mem_map.mp hcallerMem
    obtain ⟨hmember, hnot⟩ := List.mem_filter.mp hfiltered
    have hne : original.name ≠ call := by simpa using hnot
    have hname : original.name = missing := by
      have h := beq_iff_eq.mp hmatch
      simpa [← heq, rewriteCallPortGNode] using h
    exact hcaller original hmember hne hname
  · unfold bindIfaceSourceGraph renameGraph at hbodyMem
    obtain ⟨renamed, hrenamed, heq⟩ := List.mem_map.mp hbodyMem
    obtain ⟨original, hmember, hrenamedEq⟩ := List.mem_map.mp hrenamed
    have hname : f original.name = missing := by
      have h := beq_iff_eq.mp hmatch
      simpa [← heq, ← hrenamedEq, bindIfaceSourceGNode, renameGNode] using h
    exact hbody original hmember hname


/-- Structural form of the multi-port caller theorem: sentinel absence follows
from name freshness rather than a semantic lookup premise. -/
theorem Denotes_flattenCallPorts_caller_equiv_of_fresh_names
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (missing : Str)
    (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
    (region : Str → Prop)
    (hroots : ∀ input node port, callNode.ins.lookup input = some (.node node port) → region node)
    (hregionDecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
    (hexclude : ∀ n, region n → n ≠ callNode.name)
    (hregionClosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hregionNonCall : ∀ n, region n → ∀ nd, findNode caller n = some nd → nd.op ≠ callOp)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (hcallerClosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = callNode.name ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (hcallerNonCall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp)
    (node out : Str) (value : V) (hne : node ≠ callNode.name) (nd : GNode V)
    (hnode : findNode caller node = some nd) :
    Denotes (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface node out value ↔
      Denotes sem (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body)
        callerIface node out value := by
  apply Denotes_flattenCallPorts_caller_equiv sem callOp caller callerIface callNode hfind hop body
    interfaceMap outputs f hinj hfresh missing ?_ region hroots hregionDecl hexclude hregionClosed
    hregionNonCall hinputs hcallerClosed hcallerNonCall node out value hne nd hnode
  exact flattenCallPorts_missing_fresh callNode.name f interfaceMap callNode.ins outputs missing
    caller body hcallerMissing hbodyMissing



def rewriteCallPortOutput (call : Str) (route : Str → Src V) (o : GOutput V) : GOutput V :=
  { o with src := rewriteCallPortSrc call route o.src }

def rewriteCallPortOutputs (call : Str) (route : Str → Src V) (outputs : List (GOutput V)) : List (GOutput V) :=
  outputs.map (rewriteCallPortOutput call route)

theorem findGraphOutput_rewriteCallPortOutputs (call : Str) (route : Str → Src V)
    (outputs : List (GOutput V)) (name : Str) :
    findGraphOutput (rewriteCallPortOutputs call route outputs) name =
      (findGraphOutput outputs name).map (rewriteCallPortOutput call route) := by
  simp [rewriteCallPortOutputs, findGraphOutput, List.find?_map, Function.comp_def, rewriteCallPortOutput]

theorem DenotesSource_callPort_rewrite_equiv
    (semCaller semFlat : Sem V) (caller target : List (GNode V))
    (iface : Str → Option V) (call : Str) (route : Str → Src V)
    (hnode : ∀ n out v, n ≠ call → (∃ nd, findNode caller n = some nd) →
      (Denotes semCaller caller iface n out v ↔ Denotes semFlat target iface n out v))
    (hcall : ∀ out v, Denotes semCaller caller iface call out v ↔
      DenotesSource semFlat target iface (route out) v)
    (src : Src V) (hdecl : ∀ n out, src = .node n out → n ≠ call →
      ∃ nd, findNode caller n = some nd) (value : V) :
    DenotesSource semCaller caller iface src value ↔
      DenotesSource semFlat target iface (rewriteCallPortSrc call route src) value := by
  cases src with
  | val v => simp [DenotesSource, evalSource, rewriteCallPortSrc]
  | iface i => simp [DenotesSource, evalSource, rewriteCallPortSrc]
  | node n out =>
    by_cases hn : n = call
    · subst n
      simpa [rewriteCallPortSrc, DenotesSource, evalSource, Denotes] using hcall out value
    · simpa [rewriteCallPortSrc, hn, DenotesSource, evalSource, Denotes] using
        hnode n out value hn (hdecl n out rfl hn)

theorem DenotesGraphOutput_callPort_rewrite_equiv
    (semCaller semFlat : Sem V) (caller target : List (GNode V))
    (iface : Str → Option V) (call : Str) (route : Str → Src V)
    (hnode : ∀ n out v, n ≠ call → (∃ nd, findNode caller n = some nd) →
      (Denotes semCaller caller iface n out v ↔ Denotes semFlat target iface n out v))
    (hcall : ∀ out v, Denotes semCaller caller iface call out v ↔
      DenotesSource semFlat target iface (route out) v)
    (outputs : List (GOutput V)) (name : Str)
    (hdecl : ∀ output, findGraphOutput outputs name = some output → ∀ n out,
      output.src = .node n out → n ≠ call → ∃ nd, findNode caller n = some nd)
    (value : V) :
    DenotesGraphOutput semCaller caller iface outputs name value ↔
      DenotesGraphOutput semFlat target iface (rewriteCallPortOutputs call route outputs) name value := by
  cases hfind : findGraphOutput outputs name with
  | none => simp [DenotesGraphOutput, evalGraphOutput, findGraphOutput_rewriteCallPortOutputs, hfind]
  | some output =>
    have hs := DenotesSource_callPort_rewrite_equiv semCaller semFlat caller target iface call route
      hnode hcall output.src (hdecl output hfind) value
    simpa [DenotesGraphOutput, evalGraphOutput, findGraphOutput_rewriteCallPortOutputs,
      hfind, rewriteCallPortOutput, DenotesSource] using hs

/-- Graph output equivalence for a single port-routed call, including outputs
connected directly to the call. Ordinary referenced nodes must be declared. -/
theorem DenotesGraphOutput_flattenCallPorts_equiv_of_fresh_names
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (missing : Str)
    (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
    (region : Str → Prop)
    (hroots : ∀ input node port, callNode.ins.lookup input = some (.node node port) → region node)
    (hregionDecl : ∀ n, region n → ∃ nd, findNode caller n = some nd)
    (hexclude : ∀ n, region n → n ≠ callNode.name)
    (hregionClosed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hregionNonCall : ∀ n, region n → ∀ nd, findNode caller n = some nd → nd.op ≠ callOp)
    (hinputs : ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface fuel callNode.ins = some args)
    (hcallerClosed : ∀ nd ∈ caller, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = callNode.name ∨ ∃ md, findNode caller m = some md
      | _ => True)
    (hcallerNonCall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp)
    (callerOutputs : List (GOutput V)) (outputName : Str)
    (houtputDecl : ∀ output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
      output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd)
    (value : V) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface callerOutputs outputName value ↔
    DenotesGraphOutput sem (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body)
      callerIface (rewriteCallPortOutputs callNode.name
        (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs)
      outputName value := by
  apply DenotesGraphOutput_callPort_rewrite_equiv
    (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs) sem caller
    (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body)
    callerIface callNode.name
    (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing)
    ?_ ?_ callerOutputs outputName houtputDecl value
  · intro n out v hne ⟨nd, hnode⟩
    exact Denotes_flattenCallPorts_caller_equiv_of_fresh_names sem callOp caller callerIface callNode
      hfind hop body interfaceMap outputs f hinj hfresh missing hcallerMissing hbodyMissing region
      hroots hregionDecl hexclude hregionClosed hregionNonCall hinputs hcallerClosed hcallerNonCall
      n out v hne nd hnode
  · apply graphCall_flattenCallPorts_route_contract sem callOp caller callerIface callNode hfind hop
      body interfaceMap outputs f hinj hfresh missing ?_ region hroots hregionDecl hexclude
      hregionClosed hregionNonCall hinputs
    exact flattenCallPorts_missing_fresh callNode.name f interfaceMap callNode.ins outputs missing
      caller body hcallerMissing hbodyMissing



theorem evalGraphInputs_total_of_wellRanked
    (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (hwf : WellRanked g iface rank)
    (hsem : ∀ op args out, ∃ v, sem op args out = some v)
    (n : Str) (nd : GNode V) (hfind : findNode g n = some nd) :
    ∃ args, evalGraphInputs sem g iface (rank n + 1) nd.ins = some args := by
  have hmem := (findNode_some hfind).1
  have hname := (findNode_some hfind).2
  unfold evalGraphInputs
  apply allSome_exists
  intro p hp
  have hinput := hwf nd hmem p hp
  cases hs : p.2 with
  | val v => exact ⟨(p.1, v), by simp⟩
  | iface i =>
    simp only [hs] at hinput
    obtain ⟨v, hv⟩ := hinput
    exact ⟨(p.1, v), by simp [hv]⟩
  | node dep out =>
    simp only [hs] at hinput
    obtain ⟨⟨other, hother⟩, hlt⟩ := hinput
    rw [hname] at hlt
    obtain ⟨v, hv⟩ := evalNode_total sem g iface rank hwf hsem (rank n) dep other (by omega) hother out
    exact ⟨(p.1, v), by simp [hv]⟩

/-- A ranked caller with total ordinary operations evaluates all of its call
inputs, even though the graph-call operation itself may be partial. -/
theorem graphCall_inputs_total_of_wellRanked
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (iface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (body : List (GNode V)) (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (rank : Str → Nat) (hwf : WellRanked caller iface rank)
    (hsem : ∀ op args out, ∃ v, sem op args out = some v)
    (hnoncall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp) :
    ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller iface fuel callNode.ins = some args := by
  let region : Str → Prop := fun n => rank n < rank callNode.name
  have closed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep := by
    intro n hn nd hnd p hp dep out hsrc
    have hinput := hwf nd (findNode_some hnd).1 p hp
    simp only [hsrc] at hinput
    have hname := (findNode_some hnd).2
    dsimp [region] at hn ⊢
    rw [hname] at hinput
    exact Nat.lt_trans hinput.2 hn
  have heq : evalGraphInputs sem caller iface (rank callNode.name + 1) callNode.ins =
      evalGraphInputs (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
        caller iface (rank callNode.name + 1) callNode.ins := by
    unfold evalGraphInputs
    apply allSome_congruent_on
    intro p hp
    cases hs : p.2 with
    | val v => rfl
    | iface i => rfl
    | node dep out =>
      have hinput := hwf callNode (findNode_some hfind).1 p hp
      simp only [hs] at hinput
      have hdep : region dep := hinput.2
      have equal := evalNode_region_congruent sem
        (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
        caller caller iface region (by intros; rfl) closed (by
          intro n hn nd hnd args out
          have hne : n ≠ callNode.name := by
            dsimp [region] at hn
            intro h; subst n; exact (Nat.lt_irrefl _) hn
          simp [graphCallSemWithInputs, hnoncall n nd hne hnd])
        (rank callNode.name + 1) dep hdep out
      simp [equal]
  obtain ⟨args, ha⟩ := evalGraphInputs_total_of_wellRanked sem caller iface rank hwf hsem
    callNode.name callNode hfind
  exact ⟨args, rank callNode.name + 1, heq.symm.trans ha⟩

/-- Port-aware graph-output flattening for a ranked caller: the dependency
region and successful call-input evaluation follow from well-rankedness and
total ordinary semantics. Namespace freshness and output declarations remain
explicit. -/
theorem DenotesGraphOutput_flattenCallPorts_equiv_of_wellRanked
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (missing : Str)
    (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
    (rank : Str → Nat) (hwf : WellRanked caller callerIface rank)
    (hsem : ∀ op args out, ∃ v, sem op args out = some v)
    (hcallerNonCall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp)
    (callerOutputs : List (GOutput V)) (outputName : Str)
    (houtputDecl : ∀ output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
      output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd)
    (value : V) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface callerOutputs outputName value ↔
    DenotesGraphOutput sem (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body)
      callerIface (rewriteCallPortOutputs callNode.name
        (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs)
      outputName value := by
  let region : Str → Prop := fun n => rank n < rank callNode.name ∧ ∃ nd, findNode caller n = some nd
  apply DenotesGraphOutput_flattenCallPorts_equiv_of_fresh_names sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs f hinj hfresh missing hcallerMissing hbodyMissing
    region ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcallerNonCall callerOutputs outputName houtputDecl value
  · intro input node port hlookup
    obtain ⟨l₁,l₂,heq,_⟩ := List.lookup_eq_some_iff.mp hlookup
    have hp : (input, Src.node node port) ∈ callNode.ins := by
      rw [heq]; simp
    have h := hwf callNode (findNode_some hfind).1 (input, Src.node node port) hp
    exact ⟨h.2, h.1⟩
  · intro n hn
    exact hn.2
  · intro n hn heq
    subst n
    exact (Nat.lt_irrefl _) hn.1
  · intro n hn nd hnd p hp dep out hsrc
    have h := hwf nd (findNode_some hnd).1 p hp
    simp only [hsrc] at h
    have hname := (findNode_some hnd).2
    rw [hname] at h
    exact ⟨Nat.lt_trans h.2 hn.1, h.1⟩
  · intro n hn nd hnd
    apply hcallerNonCall n nd ?_ hnd
    intro h; subst n; exact (Nat.lt_irrefl _) hn.1
  · exact graphCall_inputs_total_of_wellRanked sem callOp caller callerIface callNode hfind
      body interfaceMap outputs rank hwf hsem hcallerNonCall
  · intro nd hnd p hp
    have h := hwf nd hnd p hp
    cases hs : p.2 with
    | val v => trivial
    | iface i => trivial
    | node dep out =>
      simp only [hs] at h ⊢
      exact Or.inr h.1



theorem evalNode_total_below (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (hwf : WellRanked g iface rank)
    (limit : Nat)
    (hsem : ∀ nd ∈ g, rank nd.name < limit → ∀ args out, ∃ v, sem nd.op args out = some v) :
    ∀ (k : Nat) (n : Str) (nd : GNode V), rank n ≤ k → k < limit → findNode g n = some nd →
      ∀ out, ∃ v, evalNode sem g iface (k + 1) n out = some v := by
  intro k
  induction k with
  | zero =>
    intro n nd hk hlimit hf out
    obtain ⟨hmem, hname⟩ := findNode_some hf
    have hins : ∀ p ∈ nd.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode sem g iface 0 m o).map fun v => (p.1, v)) = some b := by
      intro p hp
      have := hwf nd hmem p hp
      cases hp2 : p.2 with
      | val w => exact ⟨_, rfl⟩
      | iface i =>
        simp only [hp2] at this
        obtain ⟨w, hw⟩ := this
        exact ⟨(p.1, w), by simp [hw]⟩
      | node m o =>
        simp only [hp2] at this
        rw [hname] at this
        omega
    obtain ⟨args, hargs⟩ := allSome_exists _ nd.ins hins
    obtain ⟨v, hv⟩ := hsem nd hmem (by rw [hname]; omega) args out
    refine ⟨v, ?_⟩
    rw [evalNode, hf]
    change (match evalGraphInputs sem g iface _ nd.ins with
      | none => none | some args => sem nd.op args out) = some v
    change evalGraphInputs sem g iface _ nd.ins = some args at hargs
    rw [hargs]
    exact hv
  | succ k ih =>
    intro n nd hk hlimit hf out
    obtain ⟨hmem, hname⟩ := findNode_some hf
    have hins : ∀ p ∈ nd.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode sem g iface (k + 1) m o).map fun v => (p.1, v)) = some b := by
      intro p hp
      have := hwf nd hmem p hp
      cases hp2 : p.2 with
      | val w => exact ⟨_, rfl⟩
      | iface i =>
        simp only [hp2] at this
        obtain ⟨w, hw⟩ := this
        exact ⟨(p.1, w), by simp [hw]⟩
      | node m o =>
        simp only [hp2] at this
        obtain ⟨⟨md, hmd⟩, hlt⟩ := this
        rw [hname] at hlt
        obtain ⟨w, hw⟩ := ih m md (by omega) (by omega) hmd o
        exact ⟨(p.1, w), by simp [hw]⟩
    obtain ⟨args, hargs⟩ := allSome_exists _ nd.ins hins
    obtain ⟨v, hv⟩ := hsem nd hmem (by rw [hname]; omega) args out
    refine ⟨v, ?_⟩
    rw [evalNode, hf]
    change (match evalGraphInputs sem g iface _ nd.ins with
      | none => none | some args => sem nd.op args out) = some v
    change evalGraphInputs sem g iface _ nd.ins = some args at hargs
    rw [hargs]
    exact hv


theorem evalGraphInputs_total_of_local_sem
    (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (hwf : WellRanked g iface rank)
    (n : Str) (nd : GNode V) (hfind : findNode g n = some nd)
    (hsem : ∀ other ∈ g, rank other.name < rank n → ∀ args out, ∃ v, sem other.op args out = some v) :
    ∃ args, evalGraphInputs sem g iface (rank n + 1) nd.ins = some args := by
  have hmem := (findNode_some hfind).1
  have hname := (findNode_some hfind).2
  unfold evalGraphInputs
  apply allSome_exists
  intro p hp
  have hinput := hwf nd hmem p hp
  cases hs : p.2 with
  | val v => exact ⟨(p.1, v), by simp⟩
  | iface i =>
    simp only [hs] at hinput
    obtain ⟨v, hv⟩ := hinput
    exact ⟨(p.1, v), by simp [hv]⟩
  | node dep out =>
    simp only [hs] at hinput
    obtain ⟨⟨other, hother⟩, hlt⟩ := hinput
    rw [hname] at hlt
    obtain ⟨v, hv⟩ := evalNode_total_below sem g iface rank hwf (rank n) hsem
      (rank dep) dep other (le_refl _) hlt hother out
    have hlift := evalNode_le sem g iface (show rank dep + 1 ≤ rank n + 1 by omega) dep out v hv
    exact ⟨(p.1, v), by simp [hlift]⟩

/-- Call inputs evaluate when the declared nodes below the call's rank have
total semantics; other operations, including the graph call, may be partial. -/
theorem graphCall_inputs_total_of_local_sem
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (iface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (body : List (GNode V)) (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (rank : Str → Nat) (hwf : WellRanked caller iface rank)
    (hsem : ∀ nd ∈ caller, rank nd.name < rank callNode.name →
      ∀ args out, ∃ v, sem nd.op args out = some v)
    (hnoncall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp) :
    ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller iface fuel callNode.ins = some args := by
  let region : Str → Prop := fun n => rank n < rank callNode.name
  have closed : ∀ n, region n → ∀ nd, findNode caller n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep := by
    intro n hn nd hnd p hp dep out hsrc
    have hinput := hwf nd (findNode_some hnd).1 p hp
    simp only [hsrc] at hinput
    have hname := (findNode_some hnd).2
    dsimp [region] at hn ⊢
    rw [hname] at hinput
    exact Nat.lt_trans hinput.2 hn
  have heq : evalGraphInputs sem caller iface (rank callNode.name + 1) callNode.ins =
      evalGraphInputs (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
        caller iface (rank callNode.name + 1) callNode.ins := by
    unfold evalGraphInputs
    apply allSome_congruent_on
    intro p hp
    cases hs : p.2 with
    | val v => rfl
    | iface i => rfl
    | node dep out =>
      have hinput := hwf callNode (findNode_some hfind).1 p hp
      simp only [hs] at hinput
      have hdep : region dep := hinput.2
      have equal := evalNode_region_congruent sem
        (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
        caller caller iface region (by intros; rfl) closed (by
          intro n hn nd hnd args out
          have hne : n ≠ callNode.name := by
            dsimp [region] at hn
            intro h; subst n; exact (Nat.lt_irrefl _) hn
          simp [graphCallSemWithInputs, hnoncall n nd hne hnd])
        (rank callNode.name + 1) dep hdep out
      simp [equal]
  obtain ⟨args, ha⟩ := evalGraphInputs_total_of_local_sem sem caller iface rank hwf
    callNode.name callNode hfind hsem
  exact ⟨args, rank callNode.name + 1, heq.symm.trans ha⟩


/-- Port-aware graph-output flattening for a ranked caller: the dependency
region and successful call-input evaluation follow from well-rankedness and
total semantics for declared nodes ranked before the call. Namespace freshness and output declarations remain
explicit. -/
theorem DenotesGraphOutput_flattenCallPorts_equiv_of_local_sem
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (missing : Str)
    (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
    (rank : Str → Nat) (hwf : WellRanked caller callerIface rank)
    (hsem : ∀ nd ∈ caller, rank nd.name < rank callNode.name →
      ∀ args out, ∃ v, sem nd.op args out = some v)
    (hcallerNonCall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp)
    (callerOutputs : List (GOutput V)) (outputName : Str)
    (houtputDecl : ∀ output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
      output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd)
    (value : V) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface callerOutputs outputName value ↔
    DenotesGraphOutput sem (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body)
      callerIface (rewriteCallPortOutputs callNode.name
        (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs)
      outputName value := by
  let region : Str → Prop := fun n => rank n < rank callNode.name ∧ ∃ nd, findNode caller n = some nd
  apply DenotesGraphOutput_flattenCallPorts_equiv_of_fresh_names sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs f hinj hfresh missing hcallerMissing hbodyMissing
    region ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcallerNonCall callerOutputs outputName houtputDecl value
  · intro input node port hlookup
    obtain ⟨l₁,l₂,heq,_⟩ := List.lookup_eq_some_iff.mp hlookup
    have hp : (input, Src.node node port) ∈ callNode.ins := by
      rw [heq]; simp
    have h := hwf callNode (findNode_some hfind).1 (input, Src.node node port) hp
    exact ⟨h.2, h.1⟩
  · intro n hn
    exact hn.2
  · intro n hn heq
    subst n
    exact (Nat.lt_irrefl _) hn.1
  · intro n hn nd hnd p hp dep out hsrc
    have h := hwf nd (findNode_some hnd).1 p hp
    simp only [hsrc] at h
    have hname := (findNode_some hnd).2
    rw [hname] at h
    exact ⟨Nat.lt_trans h.2 hn.1, h.1⟩
  · intro n hn nd hnd
    apply hcallerNonCall n nd ?_ hnd
    intro h; subst n; exact (Nat.lt_irrefl _) hn.1
  · exact graphCall_inputs_total_of_local_sem sem callOp caller callerIface callNode hfind
      body interfaceMap outputs rank hwf hsem hcallerNonCall
  · intro nd hnd p hp
    have h := hwf nd hnd p hp
    cases hs : p.2 with
    | val v => trivial
    | iface i => trivial
    | node dep out =>
      simp only [hs] at h ⊢
      exact Or.inr h.1




theorem evalNode_total_region (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (hwf : WellRanked g iface rank)
    (region : Str → Prop)
    (hclosed : ∀ n, region n → ∀ nd, findNode g n = some nd →
      ∀ p ∈ nd.ins, ∀ dep out, p.2 = .node dep out → region dep)
    (hsem : ∀ n, region n → ∀ nd, findNode g n = some nd →
      ∀ args out, ∃ v, sem nd.op args out = some v) :
    ∀ (k : Nat) (n : Str) (nd : GNode V), rank n ≤ k → region n → findNode g n = some nd →
      ∀ out, ∃ v, evalNode sem g iface (k + 1) n out = some v := by
  intro k
  induction k with
  | zero =>
    intro n nd hk hn hf out
    obtain ⟨hmem, hname⟩ := findNode_some hf
    have hins : ∀ p ∈ nd.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode sem g iface 0 m o).map fun v => (p.1, v)) = some b := by
      intro p hp
      have := hwf nd hmem p hp
      cases hp2 : p.2 with
      | val w => exact ⟨_, rfl⟩
      | iface i =>
        simp only [hp2] at this
        obtain ⟨w, hw⟩ := this
        exact ⟨(p.1, w), by simp [hw]⟩
      | node m o =>
        simp only [hp2] at this
        rw [hname] at this
        omega
    obtain ⟨args, hargs⟩ := allSome_exists _ nd.ins hins
    obtain ⟨v, hv⟩ := hsem n hn nd hf args out
    refine ⟨v, ?_⟩
    rw [evalNode, hf]
    change (match evalGraphInputs sem g iface _ nd.ins with
      | none => none | some args => sem nd.op args out) = some v
    change evalGraphInputs sem g iface _ nd.ins = some args at hargs
    rw [hargs]
    exact hv
  | succ k ih =>
    intro n nd hk hn hf out
    obtain ⟨hmem, hname⟩ := findNode_some hf
    have hins : ∀ p ∈ nd.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode sem g iface (k + 1) m o).map fun v => (p.1, v)) = some b := by
      intro p hp
      have := hwf nd hmem p hp
      cases hp2 : p.2 with
      | val w => exact ⟨_, rfl⟩
      | iface i =>
        simp only [hp2] at this
        obtain ⟨w, hw⟩ := this
        exact ⟨(p.1, w), by simp [hw]⟩
      | node m o =>
        simp only [hp2] at this
        obtain ⟨⟨md, hmd⟩, hlt⟩ := this
        rw [hname] at hlt
        obtain ⟨w, hw⟩ := ih m md (by omega) (hclosed n hn nd hf p hp m o hp2) hmd o
        exact ⟨(p.1, w), by simp [hw]⟩
    obtain ⟨args, hargs⟩ := allSome_exists _ nd.ins hins
    obtain ⟨v, hv⟩ := hsem n hn nd hf args out
    refine ⟨v, ?_⟩
    rw [evalNode, hf]
    change (match evalGraphInputs sem g iface _ nd.ins with
      | none => none | some args => sem nd.op args out) = some v
    change evalGraphInputs sem g iface _ nd.ins = some args at hargs
    rw [hargs]
    exact hv



/-- Nodes transitively read by a named caller node. Edges are resolved through
first-match graph lookup, matching evaluation. -/
inductive GraphUpstream (g : List (GNode V)) (root : Str) : Str → Prop
  | direct {nd p dep out} : findNode g root = some nd → p ∈ nd.ins →
      p.2 = .node dep out → GraphUpstream g root dep
  | step {n nd p dep out} : GraphUpstream g root n → findNode g n = some nd →
      p ∈ nd.ins → p.2 = .node dep out → GraphUpstream g root dep

theorem GraphUpstream.rank_lt (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (hwf : WellRanked g iface rank) (root n : Str)
    (h : GraphUpstream g root n) : rank n < rank root := by
  induction h with
  | direct hfind hp hsrc =>
    have hi := hwf _ (findNode_some hfind).1 _ hp
    simp only [hsrc] at hi
    rw [(findNode_some hfind).2] at hi
    exact hi.2
  | step _ hfind hp hsrc ih =>
    have hi := hwf _ (findNode_some hfind).1 _ hp
    simp only [hsrc] at hi
    rw [(findNode_some hfind).2] at hi
    exact Nat.lt_trans hi.2 ih

/-- Call input evaluation needs total semantics only for nodes reachable from
its input connections, regardless of unrelated lower-ranked nodes. -/
theorem graphCall_inputs_total_of_reachable_sem
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (iface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (body : List (GNode V)) (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (rank : Str → Nat) (hwf : WellRanked caller iface rank)
    (hsem : ∀ n, GraphUpstream caller callNode.name n → ∀ nd,
      findNode caller n = some nd → ∀ args out, ∃ v, sem nd.op args out = some v)
    (hnoncall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp) :
    ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller iface fuel callNode.ins = some args := by
  let cs := graphCallSemWithInputs sem callOp body iface interfaceMap outputs
  have closed : ∀ n, GraphUpstream caller callNode.name n → ∀ nd,
      findNode caller n = some nd → ∀ p ∈ nd.ins, ∀ dep out,
      p.2 = .node dep out → GraphUpstream caller callNode.name dep := by
    intro n hn nd hnd p hp dep out hsrc
    exact GraphUpstream.step hn hnd hp hsrc
  have total : ∀ n, GraphUpstream caller callNode.name n → ∀ nd,
      findNode caller n = some nd → ∀ args out, ∃ v, cs nd.op args out = some v := by
    intro n hn nd hnd args out
    have hlt := hn.rank_lt caller iface rank hwf callNode.name n
    have hne : n ≠ callNode.name := by intro h; subst n; exact (Nat.lt_irrefl _) hlt
    have hnot := hnoncall n nd hne hnd
    simpa [cs, graphCallSemWithInputs, hnot] using hsem n hn nd hnd args out
  have hmem := (findNode_some hfind).1
  have hinputs : ∀ p ∈ callNode.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode cs caller iface (rank callNode.name + 1) m o).map fun v => (p.1, v)) = some b := by
    intro p hp
    have hi := hwf callNode hmem p hp
    cases hs : p.2 with
    | val v => exact ⟨(p.1, v), by simp⟩
    | iface i =>
      simp only [hs] at hi
      obtain ⟨v, hv⟩ := hi
      exact ⟨(p.1, v), by simp [hv]⟩
    | node dep out =>
      simp only [hs] at hi
      obtain ⟨⟨nd, hnd⟩, hlt⟩ := hi
      have hr : GraphUpstream caller callNode.name dep := GraphUpstream.direct hfind hp hs
      obtain ⟨v, hv⟩ := evalNode_total_region cs caller iface rank hwf
        (GraphUpstream caller callNode.name) closed total (rank dep) dep nd (le_refl _) hr hnd out
      have hlift := evalNode_le cs caller iface (show rank dep + 1 ≤ rank callNode.name + 1 by omega)
        dep out v hv
      exact ⟨(p.1, v), by simp [hlift]⟩
  obtain ⟨args, ha⟩ := allSome_exists _ callNode.ins hinputs
  exact ⟨args, rank callNode.name + 1, ha⟩


theorem GraphUpstream.declared (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (hwf : WellRanked g iface rank) (root n : Str)
    (h : GraphUpstream g root n) : ∃ nd, findNode g n = some nd := by
  cases h with
  | direct hfind hp hsrc =>
    have hi := hwf _ (findNode_some hfind).1 _ hp
    simp only [hsrc] at hi
    exact hi.1
  | step _ hfind hp hsrc =>
    have hi := hwf _ (findNode_some hfind).1 _ hp
    simp only [hsrc] at hi
    exact hi.1

/-- Port-aware flattening with totality required only on actual upstream
nodes. Other single-call, namespace and output-declaration assumptions remain. -/
theorem DenotesGraphOutput_flattenCallPorts_equiv_of_reachable_sem
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (missing : Str)
    (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
    (rank : Str → Nat) (hwf : WellRanked caller callerIface rank)
    (hsem : ∀ n, GraphUpstream caller callNode.name n → ∀ nd,
      findNode caller n = some nd → ∀ args out, ∃ v, sem nd.op args out = some v)
    (hcallerNonCall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp)
    (callerOutputs : List (GOutput V)) (outputName : Str)
    (houtputDecl : ∀ output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
      output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd)
    (value : V) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface callerOutputs outputName value ↔
    DenotesGraphOutput sem (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body)
      callerIface (rewriteCallPortOutputs callNode.name
        (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs)
      outputName value := by
  apply DenotesGraphOutput_flattenCallPorts_equiv_of_fresh_names sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs f hinj hfresh missing hcallerMissing hbodyMissing
    (GraphUpstream caller callNode.name) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcallerNonCall callerOutputs outputName houtputDecl value
  · intro input node port hlookup
    obtain ⟨l₁,l₂,heq,_⟩ := List.lookup_eq_some_iff.mp hlookup
    have hp : (input, Src.node node port) ∈ callNode.ins := by rw [heq]; simp
    exact GraphUpstream.direct hfind hp rfl
  · intro n hn
    exact hn.declared caller callerIface rank hwf callNode.name n
  · intro n hn heq
    have hlt := hn.rank_lt caller callerIface rank hwf callNode.name n
    subst n
    exact (Nat.lt_irrefl _) hlt
  · intro n hn nd hnd p hp dep out hsrc
    exact GraphUpstream.step hn hnd hp hsrc
  · intro n hn nd hnd
    apply hcallerNonCall n nd ?_ hnd
    have hlt := hn.rank_lt caller callerIface rank hwf callNode.name n
    intro h; subst n; exact (Nat.lt_irrefl _) hlt
  · exact graphCall_inputs_total_of_reachable_sem sem callOp caller callerIface callNode hfind
      body interfaceMap outputs rank hwf hsem hcallerNonCall
  · intro nd hnd p hp
    have hi := hwf nd hnd p hp
    cases hs : p.2 with
    | val v => trivial
    | iface i => trivial
    | node dep out =>
      simp only [hs] at hi ⊢
      exact Or.inr hi.1



theorem evalNode_total_demand (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (rank : Str → Nat) (hwf : WellRanked g iface rank)
    (region : Str → Str → Prop)
    (hclosed : ∀ n out, region n out → ∀ nd, findNode g n = some nd →
      ∀ p ∈ nd.ins, ∀ dep depOut, p.2 = .node dep depOut → region dep depOut)
    (hsem : ∀ n out, region n out → ∀ nd, findNode g n = some nd →
      ∀ fuel args, evalGraphInputs sem g iface fuel nd.ins = some args →
        ∃ v, sem nd.op args out = some v) :
    ∀ (k : Nat) (n : Str) (nd : GNode V), rank n ≤ k → findNode g n = some nd →
      ∀ out, region n out → ∃ v, evalNode sem g iface (k + 1) n out = some v := by
  intro k
  induction k with
  | zero =>
    intro n nd hk hf out hn
    obtain ⟨hmem, hname⟩ := findNode_some hf
    have hins : ∀ p ∈ nd.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode sem g iface 0 m o).map fun v => (p.1, v)) = some b := by
      intro p hp
      have := hwf nd hmem p hp
      cases hp2 : p.2 with
      | val w => exact ⟨_, rfl⟩
      | iface i =>
        simp only [hp2] at this
        obtain ⟨w, hw⟩ := this
        exact ⟨(p.1, w), by simp [hw]⟩
      | node m o =>
        simp only [hp2] at this
        rw [hname] at this
        omega
    obtain ⟨args, hargs⟩ := allSome_exists _ nd.ins hins
    have hactual : evalGraphInputs sem g iface _ nd.ins = some args := hargs
    obtain ⟨v, hv⟩ := hsem n out hn nd hf _ args hactual
    refine ⟨v, ?_⟩
    rw [evalNode, hf]
    change (match evalGraphInputs sem g iface _ nd.ins with
      | none => none | some args => sem nd.op args out) = some v
    change evalGraphInputs sem g iface _ nd.ins = some args at hargs
    rw [hargs]
    exact hv
  | succ k ih =>
    intro n nd hk hf out hn
    obtain ⟨hmem, hname⟩ := findNode_some hf
    have hins : ∀ p ∈ nd.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode sem g iface (k + 1) m o).map fun v => (p.1, v)) = some b := by
      intro p hp
      have := hwf nd hmem p hp
      cases hp2 : p.2 with
      | val w => exact ⟨_, rfl⟩
      | iface i =>
        simp only [hp2] at this
        obtain ⟨w, hw⟩ := this
        exact ⟨(p.1, w), by simp [hw]⟩
      | node m o =>
        simp only [hp2] at this
        obtain ⟨⟨md, hmd⟩, hlt⟩ := this
        rw [hname] at hlt
        obtain ⟨w, hw⟩ := ih m md (by omega) hmd o (hclosed n out hn nd hf p hp m o hp2)
        exact ⟨(p.1, w), by simp [hw]⟩
    obtain ⟨args, hargs⟩ := allSome_exists _ nd.ins hins
    have hactual : evalGraphInputs sem g iface _ nd.ins = some args := hargs
    obtain ⟨v, hv⟩ := hsem n out hn nd hf _ args hactual
    refine ⟨v, ?_⟩
    rw [evalNode, hf]
    change (match evalGraphInputs sem g iface _ nd.ins with
      | none => none | some args => sem nd.op args out) = some v
    change evalGraphInputs sem g iface _ nd.ins = some args at hargs
    rw [hargs]
    exact hv





/-- A node output demanded by a caller input, tracking each actual port. -/
inductive GraphDemand (g : List (GNode V)) (root : Str) : Str → Str → Prop
  | direct {nd p dep out} : findNode g root = some nd → p ∈ nd.ins →
      p.2 = .node dep out → GraphDemand g root dep out
  | step {n nodeOut nd p dep out} : GraphDemand g root n nodeOut →
      findNode g n = some nd → p ∈ nd.ins → p.2 = .node dep out →
      GraphDemand g root dep out

theorem GraphDemand.upstream (g : List (GNode V)) (root n out : Str)
    (h : GraphDemand g root n out) : GraphUpstream g root n := by
  induction h with
  | direct hfind hp hsrc => exact GraphUpstream.direct hfind hp hsrc
  | step _ hfind hp hsrc ih => exact GraphUpstream.step ih hfind hp hsrc

/-- Call inputs evaluate when each demanded output is defined on argument
lists actually obtained by evaluating that node's inputs. -/
theorem graphCall_inputs_total_of_demanded_sem
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (iface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (body : List (GNode V)) (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (rank : Str → Nat) (hwf : WellRanked caller iface rank)
    (hsem : ∀ n out, GraphDemand caller callNode.name n out → ∀ nd,
      findNode caller n = some nd → ∀ fuel args,
      evalGraphInputs (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
        caller iface fuel nd.ins = some args → ∃ v, sem nd.op args out = some v)
    (hnoncall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp) :
    ∃ args, ∃ fuel, evalGraphInputs
      (graphCallSemWithInputs sem callOp body iface interfaceMap outputs)
      caller iface fuel callNode.ins = some args := by
  let cs := graphCallSemWithInputs sem callOp body iface interfaceMap outputs
  have closed : ∀ n out, GraphDemand caller callNode.name n out → ∀ nd,
      findNode caller n = some nd → ∀ p ∈ nd.ins, ∀ dep depOut,
      p.2 = .node dep depOut → GraphDemand caller callNode.name dep depOut := by
    intro n out hn nd hnd p hp dep depOut hsrc
    exact GraphDemand.step hn hnd hp hsrc
  have total : ∀ n out, GraphDemand caller callNode.name n out → ∀ nd,
      findNode caller n = some nd → ∀ fuel args,
      evalGraphInputs cs caller iface fuel nd.ins = some args → ∃ v, cs nd.op args out = some v := by
    intro n out hn nd hnd fuel args ha
    have hu := hn.upstream caller callNode.name n out
    have hlt := hu.rank_lt caller iface rank hwf callNode.name n
    have hne : n ≠ callNode.name := by intro h; subst n; exact (Nat.lt_irrefl _) hlt
    have hnot := hnoncall n nd hne hnd
    simpa [cs, graphCallSemWithInputs, hnot] using hsem n out hn nd hnd fuel args ha
  have hmem := (findNode_some hfind).1
  have hinputs : ∀ p ∈ callNode.ins, ∃ b, (match p.2 with
        | .val v => some (p.1, v)
        | .iface i => (iface i).map fun v => (p.1, v)
        | .node m o => (evalNode cs caller iface (rank callNode.name + 1) m o).map fun v => (p.1, v)) = some b := by
    intro p hp
    have hi := hwf callNode hmem p hp
    cases hs : p.2 with
    | val v => exact ⟨(p.1, v), by simp⟩
    | iface i =>
      simp only [hs] at hi
      obtain ⟨v, hv⟩ := hi
      exact ⟨(p.1, v), by simp [hv]⟩
    | node dep out =>
      simp only [hs] at hi
      obtain ⟨⟨nd, hnd⟩, hlt⟩ := hi
      have hr : GraphDemand caller callNode.name dep out := GraphDemand.direct hfind hp hs
      obtain ⟨v, hv⟩ := evalNode_total_demand cs caller iface rank hwf
        (GraphDemand caller callNode.name) closed total (rank dep) dep nd (le_refl _) hnd out hr
      have hlift := evalNode_le cs caller iface (show rank dep + 1 ≤ rank callNode.name + 1 by omega)
        dep out v hv
      exact ⟨(p.1, v), by simp [hlift]⟩
  obtain ⟨args, ha⟩ := allSome_exists _ callNode.ins hinputs
  exact ⟨args, rank callNode.name + 1, ha⟩

/-- Port-aware flattening requires semantics to succeed only on demanded
ports and actually evaluated arguments. Other structural assumptions remain. -/
theorem DenotesGraphOutput_flattenCallPorts_equiv_of_demanded_sem
    (sem : Sem V) (callOp : Str) (caller : List (GNode V)) (callerIface : Str → Option V)
    (callNode : GNode V) (hfind : findNode caller callNode.name = some callNode)
    (hop : callNode.op = callOp) (body : List (GNode V))
    (interfaceMap : List (Str × Str)) (outputs : List (GOutput V))
    (f : Str → Str) (hinj : Function.Injective f)
    (hfresh : ∀ nd ∈ caller, nd.name ≠ callNode.name → ∀ n, nd.name ≠ f n)
    (missing : Str)
    (hcallerMissing : ∀ nd ∈ caller, nd.name ≠ callNode.name → nd.name ≠ missing)
    (hbodyMissing : ∀ nd ∈ body, f nd.name ≠ missing)
    (rank : Str → Nat) (hwf : WellRanked caller callerIface rank)
    (hsem : ∀ n out, GraphDemand caller callNode.name n out → ∀ nd,
      findNode caller n = some nd → ∀ fuel args,
      evalGraphInputs (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
        caller callerIface fuel nd.ins = some args → ∃ v, sem nd.op args out = some v)
    (hcallerNonCall : ∀ n nd, n ≠ callNode.name → findNode caller n = some nd → nd.op ≠ callOp)
    (callerOutputs : List (GOutput V)) (outputName : Str)
    (houtputDecl : ∀ output, findGraphOutput callerOutputs outputName = some output → ∀ n port,
      output.src = .node n port → n ≠ callNode.name → ∃ nd, findNode caller n = some nd)
    (value : V) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body callerIface interfaceMap outputs)
      caller callerIface callerOutputs outputName value ↔
    DenotesGraphOutput sem (flattenCallPorts callNode.name f interfaceMap callNode.ins outputs missing caller body)
      callerIface (rewriteCallPortOutputs callNode.name
        (graphCallOutputRoute outputs f (graphCallSourceMap interfaceMap callNode.ins) missing) callerOutputs)
      outputName value := by
  apply DenotesGraphOutput_flattenCallPorts_equiv_of_fresh_names sem callOp caller callerIface
    callNode hfind hop body interfaceMap outputs f hinj hfresh missing hcallerMissing hbodyMissing
    (GraphUpstream caller callNode.name) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcallerNonCall callerOutputs outputName houtputDecl value
  · intro input node port hlookup
    obtain ⟨l₁,l₂,heq,_⟩ := List.lookup_eq_some_iff.mp hlookup
    have hp : (input, Src.node node port) ∈ callNode.ins := by rw [heq]; simp
    exact GraphUpstream.direct hfind hp rfl
  · intro n hn
    exact hn.declared caller callerIface rank hwf callNode.name n
  · intro n hn heq
    have hlt := hn.rank_lt caller callerIface rank hwf callNode.name n
    subst n
    exact (Nat.lt_irrefl _) hlt
  · intro n hn nd hnd p hp dep out hsrc
    exact GraphUpstream.step hn hnd hp hsrc
  · intro n hn nd hnd
    apply hcallerNonCall n nd ?_ hnd
    have hlt := hn.rank_lt caller callerIface rank hwf callNode.name n
    intro h; subst n; exact (Nat.lt_irrefl _) hlt
  · exact graphCall_inputs_total_of_demanded_sem sem callOp caller callerIface callNode hfind
      body interfaceMap outputs rank hwf hsem hcallerNonCall
  · intro nd hnd p hp
    have hi := hwf nd hnd p hp
    cases hs : p.2 with
    | val v => trivial
    | iface i => trivial
    | node dep out =>
      simp only [hs] at hi ⊢
      exact Or.inr hi.1



end MtlxSpec
