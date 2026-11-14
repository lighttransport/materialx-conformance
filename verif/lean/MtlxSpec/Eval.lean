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

/-- A document geometry-property declaration, including its alias, underlying standard property,
and optional coordinate space and index.
SPEC: MaterialX.Specification.md L498-512 -/
structure GeomPropDef where
  name : Str
  geomprop : Option Str
  ty : Str
  space : Option Str
  index : Option Str
  deriving DecidableEq, Repr

/-- Parse a geometry-property declaration without discarding absent versus authored metadata.
SPEC: MaterialX.Specification.md L498-512 -/
def GeomPropDef.ofElem (e : Elem) : GeomPropDef :=
  ⟨e.attrD "name", e.attr? "geomprop", e.attrD "type", e.attr? "space", e.attr? "index"⟩

/-- A rational 3D vector. -/
structure Vec3Q where
  x : ℚ
  y : ℚ
  z : ℚ
  deriving DecidableEq, Repr

/-- A row-major rational 3×3 matrix. -/
structure Mat3Q where
  m00 : ℚ
  m01 : ℚ
  m02 : ℚ
  m10 : ℚ
  m11 : ℚ
  m12 : ℚ
  m20 : ℚ
  m21 : ℚ
  m22 : ℚ
  deriving DecidableEq, Repr

/-- Affine transform for a 3D coordinate space. -/
structure Affine3Q where
  linear : Mat3Q
  translation : Vec3Q
  deriving DecidableEq, Repr

/-- Model, object, world and view transforms supplied by a renderer. -/
structure SpaceTransformsQ where
  modelToWorld : Affine3Q
  worldToModel : Affine3Q
  objectToWorld : Affine3Q
  worldToObject : Affine3Q
  viewToWorld : Affine3Q
  worldToView : Affine3Q
  deriving DecidableEq, Repr

inductive GeomVectorKind where
  | point | direction | normal
  deriving DecidableEq, Repr

/-- Apply a row-major 3×3 matrix to a rational vector. -/
def applyLinear3Q (m : Mat3Q) (v : Vec3Q) : Vec3Q :=
  ⟨m.m00 * v.x + m.m01 * v.y + m.m02 * v.z,
   m.m10 * v.x + m.m11 * v.y + m.m12 * v.z,
   m.m20 * v.x + m.m21 * v.y + m.m22 * v.z⟩

/-- Apply an affine transform to a point or direction; only points receive translation.
SPEC: MaterialX.StandardNodes.md L1305-1327 -/
def applyAffine3Q (m : Affine3Q) (kind : GeomVectorKind) (v : Vec3Q) : Vec3Q :=
  let linear := applyLinear3Q m.linear v
  match kind with
  | .point => ⟨linear.x + m.translation.x, linear.y + m.translation.y, linear.z + m.translation.z⟩
  | .direction | .normal => linear

/-- Apply the transpose of a row-major matrix, the normal-vector transform for an inverse matrix.
SPEC: MaterialX.StandardNodes.md L1329-1339 -/
def applyCovector3Q (m : Mat3Q) (v : Vec3Q) : Vec3Q :=
  ⟨m.m00 * v.x + m.m10 * v.y + m.m20 * v.z,
   m.m01 * v.x + m.m11 * v.y + m.m21 * v.z,
   m.m02 * v.x + m.m12 * v.y + m.m22 * v.z⟩

/-- Check that both compositions of an affine transform pair preserve the origin and the
three coordinate basis points. For affine maps, these four points determine the full transform.
This turns the caller-supplied forward/inverse relationship into a decidable premise.
SPEC: MaterialX.StandardNodes.md L1305-1339 -/
def affinePairConsistentQ (forward inverse : Affine3Q) : Bool :=
  let probes : List Vec3Q := [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]
  probes.all (fun p => applyAffine3Q inverse .point (applyAffine3Q forward .point p) == p) &&
    probes.all (fun p => applyAffine3Q forward .point (applyAffine3Q inverse .point p) == p)

/-- All model/world, object/world and view/world transform pairs must be mutual inverses. -/
def spaceTransformsConsistentQ (spaces : SpaceTransformsQ) : Bool :=
  affinePairConsistentQ spaces.modelToWorld spaces.worldToModel &&
  affinePairConsistentQ spaces.objectToWorld spaces.worldToObject &&
  affinePairConsistentQ spaces.viewToWorld spaces.worldToView

/-- Convert points, directions and the unnormalized covector component of normals between renderer
object/world/view spaces. Normalization remains a separate step.
SPEC: MaterialX.Specification.md L527-533; MaterialX.StandardNodes.md L1305-1339 -/
def transformSpace3Q (spaces : SpaceTransformsQ) (kind : GeomVectorKind)
    (fromSpace toSpace : Str) (value : Vec3Q) : Vec3Q :=
  let world :=
    if fromSpace == "object" then
      match kind with
      | .normal => applyCovector3Q spaces.worldToObject.linear value
      | _ => applyAffine3Q spaces.objectToWorld kind value
    else if fromSpace == "view" then
      match kind with
      | .normal => applyCovector3Q spaces.worldToView.linear value
      | _ => applyAffine3Q spaces.viewToWorld kind value
    else if fromSpace == "model" then
      match kind with
      | .normal => applyCovector3Q spaces.worldToModel.linear value
      | _ => applyAffine3Q spaces.modelToWorld kind value
    else value
  let result := if toSpace == "object" then
    match kind with
    | .normal => applyCovector3Q spaces.objectToWorld.linear world
    | _ => applyAffine3Q spaces.worldToObject kind world
  else if toSpace == "view" then
    match kind with
    | .normal => applyCovector3Q spaces.viewToWorld.linear world
    | _ => applyAffine3Q spaces.worldToView kind world
  else if toSpace == "model" then
    match kind with
    | .normal => applyCovector3Q spaces.modelToWorld.linear world
    | _ => applyAffine3Q spaces.worldToModel kind world
  else world
  result

/-- Normalize a rational 3D vector when its magnitude is rational. Zero remains zero; vectors with
irrational magnitude are outside this exact evaluator.
SPEC: MaterialX.StandardNodes.md L1329-1339 -/
def normalizeVec3QExact (v : Vec3Q) : Option Vec3Q := do
  let magnitude ← sqrtQExact (v.x * v.x + v.y * v.y + v.z * v.z)
  if magnitude == 0 then some ⟨0, 0, 0⟩
  else some ⟨v.x / magnitude, v.y / magnitude, v.z / magnitude⟩

/-- Complete a space transform by normalizing normals after the inverse-transpose operation.
The exact-rational model is partial when that normalized result has an irrational magnitude.
SPEC: MaterialX.StandardNodes.md L1329-1339 -/
def transformSpace3QExact (spaces : SpaceTransformsQ) (kind : GeomVectorKind)
    (fromSpace toSpace : Str) (value : Vec3Q) : Option Vec3Q :=
  let transformed := transformSpace3Q spaces kind fromSpace toSpace value
  match kind with
  | .normal => normalizeVec3QExact transformed
  | _ => some transformed

/-- Checked coordinate conversion rejects renderer contexts with inconsistent affine pairs.
Normal normalization may still be partial when the exact rational magnitude is irrational.
SPEC: MaterialX.Specification.md L527-533; MaterialX.StandardNodes.md L1305-1339 -/
def transformSpace3QChecked (spaces : SpaceTransformsQ) (kind : GeomVectorKind)
    (fromSpace toSpace : Str) (value : Vec3Q) : Option Vec3Q := do
  if !spaceTransformsConsistentQ spaces then none else
    transformSpace3QExact spaces kind fromSpace toSpace value

/-- The full request made by an unbound `defaultgeomprop` input. `space` and `index` come from
the matching document declaration, so a renderer callback can select the correct geometry set.
SPEC: MaterialX.Specification.md L498-512, L997-1001
CLAIM: "the name of an intrinsic geometric property that provides the default value for this input" (L1001) -/
structure GeomRequest where
  name : Str
  geomprop : Option Str
  ty : Ty
  space : Option Str
  index : Option Str
  deriving DecidableEq, Repr

/-- Resolve a declared geometry property by its name. The first matching declaration
is used, following the list lookup behavior of the document model.
SPEC: MaterialX.Specification.md L498-514 -/
def findGeomPropDef (defs : List GeomPropDef) (name : Str) : Option GeomPropDef :=
  defs.find? (·.name == name)

/-- Resolve a geometry-backed input using the declaration's full metadata. Authored bindings retain
precedence; an absent or type-incompatible declaration leaves the input unresolved.
SPEC: MaterialX.Specification.md L498-514, L997-1001, L1019
CLAIM: "the name of an intrinsic geometric property that provides the default value for this input" (L1001) -/
def inputSrcWithGeomDefs (e : Elem) (p : Port) (defs : List GeomPropDef)
    (sample : GeomRequest → Option Val) : Option (Src Val) :=
  let ty := Ty.ofString (String.ofList p.ty)
  let authored := (e.childrenOf "input").find? (·.name == p.name)
  match authored with
  | some i =>
    match i.attr? "interfacename", i.attr? "nodename", i.attr? "value" with
    | some n, _, _ => some (.iface n)
    | none, some n, _ => some (.node n ((i.attr? "output").getD "out"))
    | none, none, some v => (parseValue ty v).map .val
    | none, none, none => geomDefault
  | none => geomDefault
where
  geomDefault : Option (Src Val) :=
    match p.defaultGeomProp with
    | none => (p.value.bind (parseValue (Ty.ofString (String.ofList p.ty)))).map .val
    | some name =>
      match findGeomPropDef defs name with
      | none => none
      | some gd =>
        let request : GeomRequest := ⟨name, gd.geomprop, Ty.ofString (String.ofList p.ty), gd.space, gd.index⟩
        if Ty.ofString (String.ofList gd.ty) == request.ty then
          (sample request).filter (·.hasType request.ty) |>.map .val
        else none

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

/-- Build a graph while resolving geometry defaults through document declarations and a typed
per-point sampler. -/
def buildGraphWithGeomDefs (lib : List NodeDef) (elems outer : List Elem)
    (defs : List GeomPropDef) (sample : GeomRequest → Option Val) : List (GNode Val) :=
  (elems.filter isNodeElem).filterMap fun e =>
    match resolveRef lib (NodeInst.ofElem e outer) with
    | none => none
    | some nd =>
      (allSome (fun p => (inputSrcWithGeomDefs e p defs sample).map fun s => (p.name, s))
        (activeInputs lib lib.length nd)).map fun ins => ⟨e.name, nd.name, ins⟩

/-- Standard-node semantics keyed by definition name, as the partial operations
are implemented (undefined on malformed arguments, unmodelled categories, and
unknown definitions). -/
def stdSemPartial (lib : List NodeDef) : Sem Val := fun op args out =>
  match lib.find? (·.name == op) with
  | none => none
  | some nd =>
    (stdNode nd.node (nd.outType lib) args out).or (noiseNode nd.node (nd.outType lib) args)

/-- Declared type of output port `out` of definition `op` (same lookup as the
resolved graph signatures). -/
def stdOutputType (lib : List NodeDef) (op out : Str) : Option Ty := do
  let nd ← lib.find? (·.name == op)
  let port ← lookupPort (activeOutputs lib lib.length nd) out
  pure (Ty.ofString (String.ofList port.ty))

/-- The model's standard-node semantics. On a declared output it is total and
output-sound: a result of the declared type is kept, and an undefined or
wrongly typed result becomes the declared type's default value
(`Ty.defaultVal`). Outputs a definition does not declare are left to
`stdSemPartial`. Results that are defined and correctly typed are unchanged
(`stdSem_of_partial`). -/
def stdSem (lib : List NodeDef) : Sem Val := fun op args out =>
  match stdOutputType lib op out with
  | none => stdSemPartial lib op args out
  | some ty =>
    match stdSemPartial lib op args out with
    | some v => if v.hasType ty = true then some v else ty.defaultVal
    | none => ty.defaultVal

/-- Soundness of the total semantics from the declared output type alone. -/
theorem stdSem_sound_of (lib : List NodeDef) (op : Str) (args : List (Str × Val)) (out : Str)
    (value : Val) (ty : Ty) (hty : stdOutputType lib op out = some ty)
    (h : stdSem lib op args out = some value) : value.hasType ty = true := by
  unfold stdSem at h
  rw [hty] at h
  simp only at h
  cases hs : stdSemPartial lib op args out with
  | none => rw [hs] at h; exact Ty.defaultVal_typed ty value h
  | some v =>
    rw [hs] at h
    by_cases hv : v.hasType ty = true
    · simp [hv] at h; subst h; exact hv
    · simp [hv] at h; exact Ty.defaultVal_typed ty value h

/-- A defined, correctly typed (or undeclared-output) partial result is unchanged. -/
theorem stdSem_of_partial (lib : List NodeDef) (op : Str) (args : List (Str × Val)) (out : Str)
    (v : Val) (h : stdSemPartial lib op args out = some v)
    (htyped : ∀ ty, stdOutputType lib op out = some ty → v.hasType ty = true) :
    stdSem lib op args out = some v := by
  unfold stdSem
  cases hty : stdOutputType lib op out with
  | none => simpa using h
  | some ty => simp [h, htyped ty hty]

/-- The total semantics has a result whenever the partial one does, or the
output is declared, provided declared types have defaults. -/
theorem stdSem_defined (lib : List NodeDef) (op : Str) (args : List (Str × Val)) (out : Str)
    (hd : ∀ ty, stdOutputType lib op out = some ty → ∃ d, ty.defaultVal = some d)
    (hp : stdSemPartial lib op args out ≠ none ∨ stdOutputType lib op out ≠ none) :
    ∃ v, stdSem lib op args out = some v := by
  unfold stdSem
  cases hty : stdOutputType lib op out with
  | none =>
    cases hs : stdSemPartial lib op args out with
    | none => rcases hp with h | h <;> simp_all
    | some v => exact ⟨v, rfl⟩
  | some ty =>
    obtain ⟨d, hdef⟩ := hd ty hty
    cases hs : stdSemPartial lib op args out with
    | none => exact ⟨d, by simp [hdef]⟩
    | some v =>
      by_cases hv : v.hasType ty = true
      · exact ⟨v, by simp [hv]⟩
      · exact ⟨d, by simp [hv, hdef]⟩

/-- Evaluate output `out` of node `name` inside the nodegraph element `g` of `root`. -/
def evalInGraph (lib : List NodeDef) (root g : Elem) (name out : Str) : Option Val :=
  let graph := buildGraph lib g.children [g, root]
  evalNode (stdSemPartial lib) graph (fun _ => none) (graph.length + 1) name out

/-- Evaluate a nodegraph with its `defaultgeomprop` values bound at one shading
point. -/
def evalInGraphWithGeom (lib : List NodeDef) (root g : Elem) (name out : Str)
    (geom : Str → Option Val) : Option Val :=
  let graph := buildGraphWithGeom lib g.children [g, root] geom
  evalNode (stdSemPartial lib) graph (fun _ => none) (graph.length + 1) name out

/-- Evaluate a nodegraph with declared geometry-property metadata available to its sampler. -/
def evalInGraphWithGeomDefs (lib : List NodeDef) (root g : Elem) (name out : Str)
    (defs : List GeomPropDef) (sample : GeomRequest → Option Val) : Option Val :=
  let graph := buildGraphWithGeomDefs lib g.children [g, root] defs sample
  evalNode (stdSemPartial lib) graph (fun _ => none) (graph.length + 1) name out

end MtlxSpec
