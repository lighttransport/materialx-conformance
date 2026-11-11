import MtlxSpec.Xml

/-!
# Document structure: scopedAttr attributes, file prefixes, versions and XIncludes

SPEC: MaterialX.Specification.md L303-332 (MTLX File Format Definition), L366-381 (colorspace
scoping), L420-462 (Namespaces), L537-566 (File Prefixes)
-/
namespace MtlxSpec

/-- The value of a hierarchical attribute at an element, given its scope chain: the element
itself first, then each enclosing element out to the root.
SPEC: MaterialX.Specification.md L368
CLAIM: "treated as if they are in the color space of the nearest enclosing scope which does define a `colorspace` attribute" (L368) -/
def scopedAttr (key : Str) (chain : List Elem) : Option Str :=
  chain.findSome? (·.attr? key)

theorem scoped_local (key v : String) (e : Elem) (rest : List Elem) (h : e.attr? key = some v) :
    scopedAttr key (e :: rest) = some v := by
  simp [scopedAttr, List.findSome?, h]

theorem scoped_inherit (key : String) (e : Elem) (rest : List Elem) (h : e.attr? key = none) :
    scopedAttr key (e :: rest) = scopedAttr key rest := by
  simp [scopedAttr, List.findSome?, h]

/-- SPEC: MaterialX.Specification.md L381
CLAIM: "MaterialX reserves the color space name \"data\" to mean no color space conversion should be applied" (L381)
`none` is the documented alias (L362). -/
def isDataColorSpace (cs : Str) : Bool := cs == "data" || cs == "none"

/-- The color space a color-typed value or image at this scope must be converted from, if any.
SPEC: MaterialX.Specification.md L331, L368 -/
def activeColorSpace (chain : List Elem) : Option Str :=
  match scopedAttr "colorspace" chain with
  | some cs => if isDataColorSpace cs then none else some cs
  | none => none

/-- Interface-token substitutions visible at an element whose enclosing scope is `outer`
(innermost first): `[name]` ↦ value for every `<token>` child of every enclosing element, a
nearer declaration taking precedence.
SPEC: MaterialX.Specification.md L578
CLAIM: "The value of a specified token declared in the containing nodegraph's <nodedef> interface" (L578)
SPEC-ISSUE: LEAN-008 — the reference also substitutes tokens declared on the node itself and on
any enclosing element, which the specification does not describe. -/
def tokensOf (e : Elem) : List (Str × Str) :=
  (e.childrenOf "token").filterMap fun t =>
    (t.attr? "value").map fun v => ('[' :: t.name ++ [']'], v)

/-- Tokens contributed by one enclosing element: its own, then — for a functional nodegraph —
those of the nodedef it implements, looked up among the children of the document root. -/
def scopeTokens (root : Option Elem) (e : Elem) : List (Str × Str) :=
  tokensOf e ++
    (if e.tag == ("nodegraph" : Str) then
      match e.attr? "nodedef", root with
      | some n, some r =>
        match r.children.find? (fun c => c.tag == ("nodedef" : Str) && c.name == n) with
        | some nd => tokensOf nd
        | none => []
      | _, _ => []
    else [])

def tokenSubsts (outer : List Elem) : List (Str × Str) :=
  (outer.map (scopeTokens outer.getLast?)).flatten

/-- One left-to-right pass replacing each occurrence of a substitution key. -/
def substTokens (subs : List (Str × Str)) : Nat → Str → Str
  | 0, s => s
  | _, [] => []
  | fuel + 1, c :: cs =>
    match subs.find? (fun p => p.1.isPrefixOf (c :: cs)) with
    | some (k, v) => v ++ substTokens subs fuel ((c :: cs).drop k.length)
    | none => c :: substTokens subs fuel cs

/-- SPEC: MaterialX.Specification.md L539
CLAIM: "`fileprefix` values are only prepended to input with a `type` attribute that explicitly states its data type as “filename”" (L539)
`chain` starts at the input element. The nearest enclosing `fileprefix` replaces outer ones;
interface tokens are substituted after the prefix is applied. -/
def resolvedFilename (chain : List Elem) : Option Str :=
  match chain with
  | [] => none
  | inp :: outer =>
    if inp.attrD "type" == "filename" then
      (inp.attr? "value").map fun v =>
        let full := (scopedAttr "fileprefix" chain).getD [] ++ v
        substTokens (tokenSubsts outer) (full.length + 1) full
    else none

/-- The two equivalent snippets of L543-561: every image input resolves to the same file name. -/
theorem fileprefix_example :
    let in1a := Elem.mk "input" [("name", "file"), ("type", "filename"),
      ("value", "textures/color/color1.tif")] []
    let in2a := Elem.mk "input" [("name", "file"), ("type", "filename"),
      ("value", "textures/color2/color2.tif")] []
    let ga := Elem.mk "nodegraph" [("name", "nodegraph1")] []
    let in1b := Elem.mk "input" [("name", "file"), ("type", "filename"), ("value", "color1.tif")] []
    let in2b := Elem.mk "input" [("name", "file"), ("type", "filename"),
      ("fileprefix", "textures/"), ("value", "color2/color2.tif")] []
    let gb := Elem.mk "nodegraph" [("name", "nodegraph1"), ("fileprefix", "textures/color/")] []
    let img := Elem.mk "image" [("name", "in"), ("type", "color3")] []
    resolvedFilename [in1a, img, ga] = resolvedFilename [in1b, img, gb] ∧
    resolvedFilename [in2a, img, ga] = resolvedFilename [in2b, img, gb] := by
  constructor <;> decide +kernel

/-- SPEC: MaterialX.Specification.md L330
CLAIM: "specified as a major and minor number separated by a dot" (L330) -/
def parseVersion (s : Str) : Option (Nat × Nat) :=
  match splitOn '.' s with
  | [a, b] => do
    let x ← parseNat a
    let y ← parseNat b
    pure (x, y)
  | _ => none

/-! ## XInclude -/

/-- Root-level attributes distributed onto imported children.
SPEC: MaterialX.Specification.md L326
CLAIM: "Hierarchical root-level attributes such as `colorspace` and `namespace` are distributed to the included children" (L326)
The reference `Document::importLibrary` distributes exactly these four. -/
def distributedKeys : List Str := ["fileprefix", "geomprefix", "colorspace", "namespace"]

def distributeKey (lib : Elem) (c : Elem) (k : Str) : Elem :=
  match c.attr? k, lib.attr? k with
  | none, some v => c.setAttr k v
  | _, _ => c

def distribute (lib : Elem) (c : Elem) : Elem := distributedKeys.foldl (distributeKey lib) c

/-- SPEC: MaterialX.Specification.md L424 — an imported child of a namespaced library is known
by its qualified name. -/
def qualifyName (c : Elem) : Elem :=
  match c.attr? "namespace" with
  | some ns => if ns.isEmpty then c else
      Elem.mk c.tag (c.attrs.map fun (k, v) => if k == "name" then (k, ns ++ ':' :: v) else (k, v))
        c.children
  | none => c

/-- Append `c` unless a sibling with that name is already present.
SPEC: MaterialX.Specification.md L128
CLAIM: "no two elements within the same scope (i.e. elements with the same parent) may share a name" (L128)
SPEC-ISSUE: LEAN-006 — the reference silently keeps the first of two same-named siblings. -/
def addUnique (acc : List Elem) (c : Elem) : List Elem :=
  if acc.any (·.name == c.name) then acc else acc ++ [c]

def importLibrary (acc : List Elem) (lib : Elem) : List Elem :=
  lib.children.foldl (fun acc c => addUnique acc (qualifyName (distribute lib c))) acc

def isInclude (e : Elem) : Bool := e.tag == "xi:include"

/-- Expand XIncludes the way the reference reader does: every include of the root is imported
first (in order), then the document's own children are added, the first element of any given
name winning. `load` maps an `href` to the parsed library root; `stack` holds the hrefs being
expanded.
SPEC: MaterialX.Specification.md L326
CLAIM: "the children of which are added to the root element of the including document" (L326)
SPEC-ISSUE: LEAN-007 — placement and precedence of included children are not specified; the
reference hoists them before local content, so an included element shadows a local one. -/
def expand (load : Str → Option Elem) : Nat → List Str → Elem → Except String Elem
  | 0, _, _ => .error "maximum XInclude depth exceeded"
  | fuel + 1, stack, root => do
    let incs := root.children.filter isInclude
    let imported ← incs.foldlM (fun acc inc => do
      let href := inc.attrD "href"
      if stack.contains href then throw "XInclude cycle detected"
      match load href with
      | none => throw "missing include"
      | some lib =>
        let lib ← expand load fuel (href :: stack) lib
        pure (importLibrary acc lib)) []
    let own := (root.children.filter (fun c => !isInclude c)).foldl addUnique imported
    pure (root.withChildren own)

/-- The literal alternative: included children are spliced where the `xi:include` stood. -/
def expandInPlace (load : Str → Option Elem) : Nat → List Str → Elem → Except String Elem
  | 0, _, _ => .error "maximum XInclude depth exceeded"
  | fuel + 1, stack, root => do
    let kids ← root.children.foldlM (fun acc c => do
      if isInclude c then
        let href := c.attrD "href"
        if stack.contains href then throw "XInclude cycle detected"
        match load href with
        | none => throw "missing include"
        | some lib =>
          let lib ← expandInPlace load fuel (href :: stack) lib
          pure (importLibrary acc lib)
      else pure (addUnique acc c)) []
    pure (root.withChildren kids)

def childNames (r : Except String Elem) : List Str :=
  match r with
  | .ok e => e.children.map (·.name)
  | .error _ => []

def childTags (r : Except String Elem) : List Str :=
  match r with
  | .ok e => e.children.map (·.tag)
  | .error _ => []

def isError (r : Except String Elem) : Bool :=
  match r with
  | .ok _ => false
  | .error _ => true

/-! ### Witnesses -/

private def libA : Elem := .mk "materialx" [("version", "1.39"), ("colorspace", "lin_rec709")]
  [.mk "constant" [("name", "c1"), ("type", "float")] [],
   .mk "image" [("name", "shared"), ("type", "color3"), ("colorspace", "srgb_texture")] []]

private def mainDoc : Elem := .mk "materialx" [("version", "1.39")]
  [.mk "add" [("name", "shared"), ("type", "float")] [],
   .mk "xi:include" [("href", "a.mtlx")] [],
   .mk "add" [("name", "local"), ("type", "float")] []]

private def loadA (h : Str) : Option Elem := if h == "a.mtlx" then some libA else none

/-- LEAN-007 witness: with reference semantics the included `shared` (an image) shadows the
local `shared` (an add) that precedes the include; spliced in place, the local one wins. -/
theorem include_precedence_differs :
    childNames (expand loadA 4 [] mainDoc) = ["c1", "shared", "local"] ∧
    childTags (expand loadA 4 [] mainDoc) = ["constant", "image", "add"] ∧
    childNames (expandInPlace loadA 4 [] mainDoc) = ["shared", "c1", "local"] ∧
    childTags (expandInPlace loadA 4 [] mainDoc) = ["add", "constant", "add"] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A document that includes itself is rejected. -/
theorem include_cycle_rejected :
    isError (expand (fun _ => some (.mk "materialx" [] [.mk "xi:include" [("href", "self.mtlx")] []]))
      8 [] (.mk "materialx" [] [.mk "xi:include" [("href", "self.mtlx")] []])) = true := by
  decide +kernel

/-- Distribution gives an imported child the library's root colorspace only when the child does
not declare one (L366). -/
theorem distribute_colorspace :
    (libA.children.map fun c => (distribute libA c).attr? "colorspace") =
      [some ("lin_rec709" : Str), some ("srgb_texture" : Str)] := by
  decide +kernel

theorem distributeKey_keeps_local (lib c : Elem) (k v : Str) (h : c.attr? k = some v) :
    distributeKey lib c k = c := by
  simp [distributeKey, h]

/-- `addUnique` never produces two elements of the same name from a duplicate-free list. -/
theorem addUnique_nodup (acc : List Elem) (c : Elem) (h : (acc.map (·.name)).Nodup) :
    ((addUnique acc c).map (·.name)).Nodup := by
  unfold addUnique
  split
  · exact h
  · rename_i hn
    rw [List.map_append, List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    rintro rfl
    obtain ⟨e, he, hne⟩ := List.mem_map.mp ha
    exact hn (List.any_eq_true.mpr ⟨e, he, by simp [hne]⟩)

theorem foldl_addUnique_nodup (cs acc : List Elem) (h : (acc.map (·.name)).Nodup) :
    ((cs.foldl addUnique acc).map (·.name)).Nodup := by
  induction cs generalizing acc with
  | nil => exact h
  | cons c cs ih => exact ih _ (addUnique_nodup acc c h)

/-- Imported children never duplicate a name. -/
theorem importLibrary_nodup (acc : List Elem) (lib : Elem) (h : (acc.map (·.name)).Nodup) :
    ((importLibrary acc lib).map (·.name)).Nodup := by
  unfold importLibrary
  generalize lib.children = cs
  induction cs generalizing acc with
  | nil => exact h
  | cons c cs ih => exact ih _ (addUnique_nodup acc _ h)

end MtlxSpec
