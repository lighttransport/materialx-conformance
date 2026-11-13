import MtlxSpec.GraphImplementation
open MtlxSpec

/-! Exercise the direct graph flattening adapter on vendored standard graphs.
This checks structural acceptance and sampled evaluator equality; it does not prove semantic contracts. -/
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
    let mut agree := 0
    let mut differ := 0
    let mut bothNone := 0
    let mut oneNone := 0
    let mut evalNames : List Str := []
    for graph in root.childrenOf "nodegraph" do
      if let some ndName := graph.attr? "nodedef" then
        if let some nd := lib.find? (·.name == ndName) then
          if (selectDirectNodeGraph root ndName).isSome then
            selected := selected + 1
            if let some body := buildDirectGraphBody lib root graph nd then
              built := built + 1
              if let some call := mkCall lib nd then
                let ds := nodeDefOutputDeclarations lib nd
                let outs := ds.map fun p => GOutput.mk p.1 (.node call.name p.1)
                if let some (flat, flatOuts) := tryFlattenDirectImplementation lib root (fun _ => none) [call] call.name outs ds then
                  checked := checked + 1
                  accepted := graph.name :: accepted
                  if let some vals := evalGraphInputs (stdSem lib) [call] (fun _ => none) 1 call.ins then
                    for out in outs do
                      let before := evalGraphOutput (stdSem lib) body.nodes (graphCallIface (fun _ => none) body.interfaceMap vals) body.outputs (body.nodes.length + 2) out.name
                      let after := evalGraphOutput (stdSem lib) flat (fun _ => none) flatOuts (flat.length + 2) out.name
                      match before, after with
                      | some a, some b =>
                        if a = b then
                          agree := agree + 1
                          evalNames := graph.name :: evalNames
                        else
                          differ := differ + 1
                          IO.println s!"DIFFER {String.ofList graph.name} {repr a} {repr b}"
                      | none, none => bothNone := bothNone + 1
                      | _, _ =>
                        oneNone := oneNone + 1
                        IO.println s!"ONE-NONE {String.ofList graph.name} {repr before} {repr after}"
    IO.println s!"direct nodegraphs: selected={selected} built={built} checked={checked}"
    IO.println s!"flattened output values: agree={agree} differ={differ} both_undefined={bothNone} one_undefined={oneNone}"
    let required : List Str := ["NG_place2d_vector2", "NG_mincomponent_color3", "NG_ramp_gradient"]
    let missing := required.filter fun name => !accepted.contains name
    let requiredEval : List Str := ["NG_ramp_gradient", "NG_mincomponent_color3", "NG_smoothstep_vector2"]
    let missingEval := requiredEval.filter fun name => !evalNames.contains name
    if selected < 208 || built < 207 || checked < 146 || !missing.isEmpty ||
        agree < 136 || differ != 0 || oneNone != 0 || !missingEval.isEmpty then
      IO.eprintln s!"direct nodegraph regression; missing structural: {missing.map String.ofList}; missing value: {missingEval.map String.ofList}"
      return 1
    return 0
  | _ =>
    IO.eprintln "usage: mtlxspec-check-direct-graphs DEFS GRAPH_LIBRARY"
    return 2
