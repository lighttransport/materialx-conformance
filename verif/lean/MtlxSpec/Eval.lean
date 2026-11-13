import MtlxSpec.Ops
import MtlxSpec.Noise
import MtlxSpec.Dump

/-!
# From documents to evaluable graphs

SPEC: MaterialX.Specification.md L611-625 (Inputs), L1019 (required inputs)

`buildGraph` turns the nodes of a scope into the abstract graph of `MtlxSpec.Graph`: every
node is resolved to its definition, and every declared input is bound to the instance's value
or connection, or else to the definition's default. `stdSem` interprets a resolved definition
with the standard-node semantics of `MtlxSpec.Ops`.
-/
namespace MtlxSpec

/-- The source of one declared input `p` of a node instance `e`. `none` when the instance
supplies an unparseable value, or supplies nothing and the definition has no default. -/
def inputSrc (e : Elem) (p : Port) : Option (Src Val) :=
  let ty := Ty.ofString (String.ofList p.ty)
  match (e.childrenOf "input").find? (·.name == p.name) with
  | some i =>
    match i.attr? "interfacename", i.attr? "nodename", i.attr? "value" with
    | some n, _, _ => some (.iface n)
    | none, some n, _ => some (.node n ((i.attr? "output").getD "out"))
    | none, none, some v => (parseValue ty v).map .val
    | none, none, none => (p.value.bind (parseValue ty)).map .val
  | none => (p.value.bind (parseValue ty)).map .val

/-- Graph of the node instances among `elems`; `outer` is their enclosing scope. A node whose
definition cannot be resolved, or with an unbound required input, is left out (references to it
then have no value). -/
def buildGraph (lib : List NodeDef) (elems : List Elem) (outer : List Elem) : List (GNode Val) :=
  (elems.filter isNodeElem).filterMap fun e =>
    match resolveRef lib (NodeInst.ofElem e outer) with
    | none => none
    | some nd =>
      (allSome (fun p => (inputSrc e p).map fun s => (p.name, s))
        (activeInputs lib lib.length nd)).map fun ins => ⟨e.name, nd.name, ins⟩

/-- Resolve a node input with a per-shading-point geometry-property environment.
Authored connections and values are resolved first. For an unbound input, a
`defaultgeomprop` requests the named geometric value; ordinary literal defaults
are used only when no geometry-property default is declared.
SPEC: MaterialX.Specification.md L480-482, L997-1001, L1019
CLAIM: "the name of an intrinsic geometric property that provides the default value for this input" (L1001) -/
def inputSrcWithGeom (e : Elem) (p : Port) (geom : Str → Option Val) : Option (Src Val) :=
  let ty := Ty.ofString (String.ofList p.ty)
  let authored := (e.childrenOf "input").find? (·.name == p.name)
  match authored with
  | some i =>
    match i.attr? "interfacename", i.attr? "nodename", i.attr? "value" with
    | some n, _, _ => some (.iface n)
    | none, some n, _ => some (.node n ((i.attr? "output").getD "out"))
    | none, none, some v => (parseValue ty v).map .val
    | none, none, none =>
      match p.defaultGeomProp with
      | some name => (geom name).filter (·.hasType ty) |>.map .val
      | none => (p.value.bind (parseValue ty)).map .val
  | none =>
    match p.defaultGeomProp with
    | some name => (geom name).filter (·.hasType ty) |>.map .val
    | none => (p.value.bind (parseValue ty)).map .val

/-- A resolved geometry default has the declared input type.
SPEC: MaterialX.Specification.md L997-1001
CLAIM: "the name of an intrinsic geometric property that provides the default value for this input" (L1001) -/
theorem inputSrcWithGeom_default_typed (e : Elem) (p : Port) (geom : Str → Option Val)
    (name : Str)
    (hauthored : (e.childrenOf "input").find? (·.name == p.name) = none)
    (hdefault : p.defaultGeomProp = some name) (v : Val)
    (hsource : inputSrcWithGeom e p geom = some (.val v)) :
    v.hasType (Ty.ofString (String.ofList p.ty)) = true := by
  unfold inputSrcWithGeom at hsource
  simp only [hauthored, hdefault] at hsource
  cases hgeom : geom name with
  | none => simp [hgeom] at hsource
  | some value =>
    cases htyped : value.hasType (Ty.ofString (String.ofList p.ty)) with
    | false => simp_all
    | true => simp_all

/-- Build a graph while binding `defaultgeomprop` inputs from the supplied
per-point geometry environment. Missing or ill-typed geometry values leave the
node unbuilt, matching the partial semantics of other unresolved inputs. -/
def buildGraphWithGeom (lib : List NodeDef) (elems outer : List Elem)
    (geom : Str → Option Val) : List (GNode Val) :=
  (elems.filter isNodeElem).filterMap fun e =>
    match resolveRef lib (NodeInst.ofElem e outer) with
    | none => none
    | some nd =>
      (allSome (fun p => (inputSrcWithGeom e p geom).map fun s => (p.name, s))
        (activeInputs lib lib.length nd)).map fun ins => ⟨e.name, nd.name, ins⟩

/-- Standard-node semantics keyed by definition name. -/
def stdSem (lib : List NodeDef) : Sem Val := fun op args out =>
  match lib.find? (·.name == op) with
  | none => none
  | some nd =>
    (stdNode nd.node (nd.outType lib) args out).or (noiseNode nd.node (nd.outType lib) args)

/-- Evaluate output `out` of node `name` inside the nodegraph element `g` of `root`. -/
def evalInGraph (lib : List NodeDef) (root g : Elem) (name out : Str) : Option Val :=
  let graph := buildGraph lib g.children [g, root]
  evalNode (stdSem lib) graph (fun _ => none) (graph.length + 1) name out

/-- Evaluate a nodegraph with its `defaultgeomprop` values bound at one shading
point. -/
def evalInGraphWithGeom (lib : List NodeDef) (root g : Elem) (name out : Str)
    (geom : Str → Option Val) : Option Val :=
  let graph := buildGraphWithGeom lib g.children [g, root] geom
  evalNode (stdSem lib) graph (fun _ => none) (graph.length + 1) name out

end MtlxSpec
