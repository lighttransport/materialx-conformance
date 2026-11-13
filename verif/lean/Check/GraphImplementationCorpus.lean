import MtlxSpec.GraphImplementation
open MtlxSpec

/-! Exercise the direct graph flattening adapter on vendored standard graphs.
This checks structural acceptance, not semantic contracts or output equality. -/
def mkCall (lib : List NodeDef) (nd : NodeDef) : Option (GNode Val) := do
  let ins ← allSome (fun (kp : Nat × Port) => do
    let s ← kp.2.value
    let v ← parseValue (Ty.ofString (String.ofList kp.2.ty)) s
    pure (kp.2.name, Src.val v)) ((List.range (activeInputs lib lib.length nd).length).zip (activeInputs lib lib.length nd))
  pure ⟨"call", nd.name, ins⟩

def readElem (path : System.FilePath) : IO Elem := do
  let text ← IO.FS.readFile path
  match parseXml text with
  | .ok e => pure e
  | .error msg => throw (IO.userError s!"{path}: {msg}")

def main (args : List String) : IO UInt32 := do
  match args with
  | [defs, graphs] =>
    let d ← readElem defs
    let root ← readElem graphs
    let lib := nodeDefsOf d
    let mut selected := 0
    let mut built := 0
    let mut checked := 0
    let mut accepted : List Str := []
    for graph in root.childrenOf "nodegraph" do
      if let some ndName := graph.attr? "nodedef" then
        if let some nd := lib.find? (·.name == ndName) then
          if (selectDirectNodeGraph root ndName).isSome then
            selected := selected + 1
            if (buildDirectGraphBody lib root graph nd).isSome then
              built := built + 1
              if let some call := mkCall lib nd then
                let ds := nodeDefOutputDeclarations lib nd
                let outs := ds.map fun p => GOutput.mk p.1 (.node call.name p.1)
                if (tryFlattenDirectImplementation lib root (fun _ => none) [call] call.name outs ds).isSome then
                  checked := checked + 1
                  accepted := graph.name :: accepted
    IO.println s!"direct nodegraphs: selected={selected} built={built} checked={checked}"
    let required : List Str := ["NG_place2d_vector2", "NG_mincomponent_color3", "NG_ramp_gradient"]
    let missing := required.filter fun name => !accepted.contains name
    if selected < 208 || built < 207 || checked < 146 || !missing.isEmpty then
      IO.eprintln s!"direct nodegraph coverage regression; missing: {missing.map String.ofList}"
      return 1
    return 0
  | _ =>
    IO.eprintln "usage: mtlxspec-check-direct-graphs DEFS GRAPH_LIBRARY"
    return 2
