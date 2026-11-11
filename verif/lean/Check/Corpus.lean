import MtlxSpec.Dump

/-!
`mtlxspec-check-corpus [--lib FILE]... [--stats] FILE`

Reads `FILE` (expanding XIncludes relative to it), imports each `--lib` document for definition
lookup only, and prints the canonical resolved-document dump of FILE's own elements. With
`--stats` it prints a conformance summary instead: names, value strings and signature
resolution checked against the strict reading of the specification.
-/
open MtlxSpec

def readElem (path : System.FilePath) : IO Elem := do
  let text ← IO.FS.readFile path
  match parseXml text with
  | .ok e => pure e
  | .error msg => throw (IO.userError s!"{path}: {msg}")

/-- Read every document transitively XIncluded from `root`, keyed by href. -/
partial def gatherIncludes (dir : System.FilePath) (root : Elem)
    (acc : List (Str × Elem)) : IO (List (Str × Elem)) := do
  let mut acc := acc
  for c in root.children do
    if isInclude c then
      let href := c.attrD "href"
      if (acc.lookup href).isNone then
        let e ← readElem (dir / String.ofList href)
        acc := (href, e) :: acc
        acc ← gatherIncludes dir e acc
  pure acc

def loadExpanded (path : System.FilePath) : IO Elem := do
  let root ← readElem path
  let dir := path.parent.getD "."
  let incs ← gatherIncludes dir root []
  match expand (fun h => incs.lookup h) 64 [] root with
  | .ok e => pure e
  | .error msg => throw (IO.userError s!"{path}: {msg}")

partial def allElems (e : Elem) : List Elem := e :: (e.children.map allElems).flatten

def stats (lib : List NodeDef) (root : Elem) : String := Id.run do
  let elems := (root.children.map allElems).flatten
  let named := elems.filter fun e => (e.attr? "name").isSome
  let badNames := named.filter fun e => !validNameChars e.name
  let valued := elems.filter fun e => (e.attr? "value").isSome && (e.attr? "type").isSome
  let badValues := valued.filter fun e =>
    let ty := Ty.ofString (String.ofList (e.attrD "type"))
    ty.isBuiltin && (parseValue ty (e.attrD "value")).isNone
  let insts := ((root.childrenOf "nodegraph").map fun g =>
      (g.children.filter isNodeElem).map fun n => (n, NodeInst.ofElem n [g, root])).flatten
    ++ (root.children.filter isNodeElem).map fun n => (n, NodeInst.ofElem n [root])
  let nodes := insts.map (·.1)
  let unresolved := (insts.filter fun p => (resolveRef lib p.2).isNone).map (·.1)
  let ambiguous := (insts.filter fun p =>
    (resolveRef lib p.2).isSome && (resolveStrict lib p.2).isNone).map (·.1)
  let mut out := s!"elements {elems.length}\nnamed {named.length}\nbad_names {badNames.length}\n"
  for e in badNames do
    out := out ++ s!"  bad_name {String.ofList e.tag} {String.ofList e.name}\n"
  out := out ++ s!"values {valued.length}\nbad_values {badValues.length}\n"
  for e in badValues do
    out := out ++ s!"  bad_value {String.ofList e.name} {String.ofList (e.attrD "type")} "
      ++ s!"[{String.ofList (e.attrD "value")}]\n"
  out := out ++ s!"nodes {nodes.length}\nunresolved {unresolved.length}\n"
  for n in unresolved do
    out := out ++ s!"  unresolved {String.ofList n.tag} {String.ofList n.name} "
      ++ s!"{String.ofList (n.attrD "type")}\n"
  out := out ++ s!"ambiguous {ambiguous.length}\n"
  for n in ambiguous do
    out := out ++ s!"  ambiguous {String.ofList n.tag} {String.ofList n.name} "
      ++ s!"{String.ofList (n.attrD "type")}\n"
  return out

def main (args : List String) : IO UInt32 := do
  let mut libs : List String := []
  let mut file : Option String := none
  let mut wantStats := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--lib" :: f :: tl => libs := libs ++ [f]; rest := tl
    | "--stats" :: tl => wantStats := true; rest := tl
    | f :: tl => file := some f; rest := tl
    | [] => pure ()
  let some path := file
    | IO.eprintln "usage: mtlxspec-check-corpus [--lib FILE]... [--stats] FILE"; return 2
  try
    let root ← loadExpanded path
    -- The document's own definitions come first, then each library in order
    -- (the order `Document::importLibrary` produces in the reference).
    let mut lib : List NodeDef := nodeDefsOf root
    for l in libs do
      let e ← loadExpanded l
      lib := lib ++ nodeDefsOf e
    if wantStats then IO.print (stats lib root)
    else IO.print (String.ofList (dumpDoc lib root root.children))
    return 0
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1
