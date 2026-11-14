import MtlxSpec.StdSound
import MtlxSpec.Dump
import MtlxSpec.Eval
import MtlxSpec.GraphRadical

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

/-! ## Nodegraph definitions against the node formulas

Many standard nodes are defined in the data library by a nodegraph over other nodes. For each
such definition whose node category `stdNode` models directly, both are evaluated on the same
inputs: the nodegraph through the graph semantics, and the formula. -/

def sampleFor (ty : Str) (k variant : Nat) : Option Str :=
  let fs : List String := ["0.75", "0.375", "0.625", "0.125", "0.875", "0.25", "0.5", "1.5", "2.25", "1.25"]
  let big : List String := ["12", "3.5", "10", "0.25", "-2", "7.75", "9", "-0.5", "11.5", "1"]
  let f (i : Nat) : String := (if variant == 0 then fs else big).getD ((k * 3 + i) % 10) "0.5"
  let vec (n : Nat) : String := ",".intercalate ((List.range n).map f)
  let r : Option String :=
    if ty == ("float" : Str) then some (f 0)
    else if ty == ("integer" : Str) then some (toString ((k % 3) + 1 + variant * 9))
    else if ty == ("boolean" : Str) then some (if (k + variant) % 2 == 0 then "true" else "false")
    else if ty == ("color3" : Str) || ty == ("vector3" : Str) then some (vec 3)
    else if ty == ("color4" : Str) || ty == ("vector4" : Str) then some (vec 4)
    else if ty == ("vector2" : Str) then some (vec 2)
    else if ty == ("matrix33" : Str) then some "2,0,1, 1,3,2, 1,1,1"
    else if ty == ("matrix44" : Str) then some "2,0,1,0, 1,3,2,0, 1,1,1,0, 4,5,6,1"
    else none
  r.map String.toList

/-- `constant` is the identity on `value`; everything else is `stdSem`. -/
def semC (lib : List NodeDef) : Sem Val := fun op args out =>
  match lib.find? (·.name == op) with
  | some nd => if nd.node == ("constant" : Str) then args.lookup ("value" : Str) else stdSemPartial lib op args out
  | none => none

inductive NgResult
  | agree | differ (detail : String) | formulaUndefined | graphUndefined

def checkNodeGraph (lib : List NodeDef) (root g : Elem) (variant : Nat) : Option NgResult := do
  let ndName ← g.attr? "nodedef"
  let nd ← lib.find? (·.name == ndName)
  let ins := activeInputs lib lib.length nd
  let args ← allSome (fun (kp : Nat × Port) =>
    (if variant == 3 then
      if kp.2.name == ("gamma" : Str) then some ("2" : Str)
      else if kp.2.name == ("in" : Str) then
        if g.name == ("NG_range_float" : Str) then some ("0.25" : Str)
        else if g.name == ("NG_colorcorrect_color3" : Str) then some ("0.25,0.0625,1" : Str)
        else some ("0.25,0.0625,1,0.375" : Str)
      else kp.2.value
    else if variant == 2 && (g.name == ("NG_range_float" : Str) ||
          g.name == ("NG_colorcorrect_color3" : Str) || g.name == ("NG_colorcorrect_color4" : Str)) &&
          kp.2.name == ("gamma" : Str) then
      some ("0.5" : Str)
    else if variant == 2 && (g.name == ("NG_colorcorrect_color3" : Str) ||
          g.name == ("NG_colorcorrect_color4" : Str)) && kp.2.name == ("exposure" : Str) then
      some ("1" : Str)
    else if variant == 2 && g.name == ("NG_crosshatch_color3" : Str) && kp.2.name == ("texcoord" : Str) then
      some ("0.25,0.25" : Str)
    else if variant == 2 && g.name == ("NG_crosshatch_color3" : Str) && kp.2.name == ("thickness" : Str) then
      some ("-0.1" : Str)
    else sampleFor kp.2.ty kp.1 (if variant == 2 then 0 else variant)).bind fun text =>
      (parseValue (Ty.ofString (String.ofList kp.2.ty)) text).map fun v => (kp.2.name, v))
    ((List.range ins.length).zip ins)
  let outElem ← (g.childrenOf "output").head?
  let outName := outElem.name
  let direct := stdNode nd.node (nd.outType lib) args outName
  let graph := buildGraph lib g.children [g, root]
  let viaGraph := evalNode (semC lib) graph (fun i => args.lookup i) (graph.length + 2)
    (outElem.attrD "nodename") ((outElem.attr? "output").getD "out")
  -- Keep ordinary rational evaluation first.  When it cannot represent an
  -- intermediate root, try the exact radical semantics on the same resolved
  -- graph and interface inputs; only an exact final value can be compared.
  let viaGraph := match viaGraph with
    | some v => some v
    | none =>
      match evalNode (radicalSem lib (semC lib)) (liftGraph graph)
          (fun i => (args.lookup i).map RadicalVal.exact) (graph.length + 2)
          (outElem.attrD "nodename") ((outElem.attr? "output").getD "out") with
      | some (.exact v) => some v
      | _ => none
  match direct, viaGraph with
  | none, _ => pure .formulaUndefined
  | some _, none => pure .graphUndefined
  | some a, some b =>
    if a == b then pure .agree
    else pure (.differ s!"formula {repr a} graph {repr b}")

def checkNodeGraphs (defsPath ngPath : String) : IO UInt32 := do
  let defs ← loadExpanded defsPath
  let ng ← loadExpanded ngPath
  let lib := nodeDefsOf defs
  let mut agree := 0
  let mut differ := 0
  let mut noFormula := 0
  let mut noGraph := 0
  let mut skipped := 0
  for g in ng.childrenOf "nodegraph" do
    let variants := if [("NG_range_float" : Str), "NG_colorcorrect_color3",
        "NG_colorcorrect_color4"].contains g.name then [0, 1, 2, 3]
      else if g.name == ("NG_crosshatch_color3" : Str) then [0, 1, 2] else [0, 1]
    for variant in variants do
      match checkNodeGraph lib ng g variant with
      | none => skipped := skipped + 1
      | some .agree =>
        agree := agree + 1
        if (variant == 2 || variant == 3) && [("NG_range_float" : Str), "NG_colorcorrect_color3",
            "NG_colorcorrect_color4"].contains g.name then
          IO.println s!"  required-agree {String.ofList g.name} (sample {variant})"
      | some .formulaUndefined => noFormula := noFormula + 1
      | some .graphUndefined =>
        noGraph := noGraph + 1
        IO.println s!"  graph-undefined {String.ofList g.name} (sample {variant})"
      | some (.differ d) =>
        differ := differ + 1
        IO.println s!"  differ {String.ofList g.name} (sample {variant}): {d}"
  IO.println s!"nodegraph check: {agree} agree, {differ} differ, {noGraph} graph undefined, {noFormula} not modelled, {skipped} skipped"
  return 0

def main (args : List String) : IO UInt32 := do
  let mut libs : List String := []
  let mut file : Option String := none
  let mut wantStats := false
  let mut wantSep := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--lib" :: f :: tl => libs := libs ++ [f]; rest := tl
    | "--stats" :: tl => wantStats := true; rest := tl
    | "--check-sep-float" :: tl => wantSep := true; rest := tl
    | "--check-nodegraphs" :: d :: n :: _ => return ← checkNodeGraphs d n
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
    if wantSep then
      let ok := checkSepFloat lib
      IO.println s!"sep-float: nodedefs={lib.length} ok={ok}"
      return (if ok then 0 else 1)
    if wantStats then IO.print (stats lib root)
    else IO.print (String.ofList (dumpDoc lib root root.children))
    return 0
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1
