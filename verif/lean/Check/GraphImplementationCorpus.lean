import MtlxSpec.GraphImplementation
import MtlxSpec.GraphLinkedImplementation
import MtlxSpec.GraphRadical
open MtlxSpec

/-! Exercise the direct graph flattening adapter on vendored standard graphs.
This checks structural acceptance and sampled evaluator equality; it does not prove semantic contracts. -/
def flattenSampleFor (ty : Str) (k variant : Nat) : Option Str :=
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

def mkCall (lib : List NodeDef) (nd : NodeDef) (variant : Nat) : Option (GNode Val) := do
  let ins ← allSome (fun (kp : Nat × Port) => do
    let s ← if variant == 0 then kp.2.value else (flattenSampleFor kp.2.ty kp.1 (variant - 1)).or kp.2.value
    let v ← parseValue (Ty.ofString (String.ofList kp.2.ty)) s
    pure (kp.2.name, Src.val v)) ((List.range (activeInputs lib lib.length nd).length).zip (activeInputs lib lib.length nd))
  pure ⟨"call", nd.name, ins⟩

/-- Route the first float literal through a separate add node of equal value. -/
def connectFirstFloat (inputs : List (Str × Src Val)) : Option (List (Str × Src Val) × ℚ) :=
  match inputs with
  | [] => none
  | (key, .val (.num value)) :: rest => some ((key, .node "upstream" "out") :: rest, value)
  | input :: rest => (connectFirstFloat rest).map fun (tail, value) => (input :: tail, value)

def readElem (path : System.FilePath) : IO Elem := do
  let text ← IO.FS.readFile path
  match parseXml text with
  | .ok e => pure e
  | .error msg => throw (IO.userError s!"{path}: {msg}")

def main (args : List String) : IO UInt32 := do
  match args with
  | [defs, graphs, linked] =>
    let d ← readElem defs
    let root ← readElem graphs
    let linkedRoot ← readElem linked
    for defName in (["ND_standard_surface_surfaceshader", "ND_standard_surface_surfaceshader_100"] : List Str) do
      match selectUniqueImplementationGraph linkedRoot defName with
      | some (impl, graph) =>
        if impl.tag != ("implementation" : Str) || graph.name != ("NG_standard_surface_surfaceshader_100" : Str) then
          IO.eprintln s!"unexpected linked implementation for {String.ofList defName}"
          return 1
      | none =>
        IO.eprintln s!"missing linked implementation for {String.ofList defName}"
        return 1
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
    let mut sampleAgree := 0
    let mut sampleBothNone := 0
    let mut sampleNames : List (Str × Nat) := []
    let mut downstreamChecked := 0
    let mut downstreamAgree := 0
    let mut downstreamUndefined := 0
    let mut downstreamMismatch := 0
    let mut downstreamNames : List Str := []
    let mut connectedChecked := 0
    let mut connectedAgree := 0
    let mut connectedUndefined := 0
    let mut connectedMismatch := 0
    let mut connectedNames : List Str := []
    let mut symbolicAgree := 0
    let mut symbolicMismatch := 0
    let mut symbolicNames : List (Str × Nat) := []
    for graph in root.childrenOf "nodegraph" do
      if let some ndName := graph.attr? "nodedef" then
        if let some nd := lib.find? (·.name == ndName) then
          if (selectDirectNodeGraph root ndName).isSome then
            selected := selected + 1
            if let some body := buildDirectGraphBody lib root graph nd then
              built := built + 1
              for variant in [0, 1, 2] do
                if let some call := mkCall lib nd variant then
                  let ds := nodeDefOutputDeclarations lib nd
                  let outs := ds.map fun p => GOutput.mk p.1 (.node call.name p.1)
                  if variant == 1 then
                    if let some (connectedInputs, value) := connectFirstFloat call.ins then
                      let upstream : GNode Val := ⟨"upstream", "ND_add_float", [("in1", .val (.num value)), ("in2", .val (.num 0))]⟩
                      let connectedCall : GNode Val := ⟨call.name, call.op, connectedInputs⟩
                      let caller := [connectedCall, upstream]
                      if let some port := ds.find? (fun entry => entry.2 == .float) then
                        let sink : GNode Val := ⟨"sink", "ND_add_float", [("in1", .node call.name port.1), ("in2", .val (.num 3))]⟩
                        let downstreamCaller := [sink, connectedCall, upstream]
                        let downstreamOuts : List (GOutput Val) := [⟨"result", .node "sink" "out"⟩]
                        let downstreamTypes : List (Str × Ty) := [("result", .float)]
                        if let some (flat, flatOuts) := tryFlattenDirectImplementation lib root (fun _ => none) downstreamCaller call.name downstreamOuts downstreamTypes then
                          downstreamChecked := downstreamChecked + 1
                          if let some vals := evalGraphInputs (stdSemPartial lib) downstreamCaller (fun _ => none) 2 connectedCall.ins then
                            let bodyValue := evalGraphOutput (stdSemPartial lib) body.nodes (graphCallIface (fun _ => none) body.interfaceMap vals) body.outputs (body.nodes.length + 2) port.1
                            let before := bodyValue.bind fun v => stdSemPartial lib "ND_add_float" [("in1", v), ("in2", .num 3)] "out"
                            let after := evalGraphOutput (stdSemPartial lib) flat (fun _ => none) flatOuts (flat.length + 2) "result"
                            match before, after with
                            | some a, some b =>
                              if a = b then
                                downstreamAgree := downstreamAgree + 1
                                downstreamNames := graph.name :: downstreamNames
                              else downstreamMismatch := downstreamMismatch + 1
                            | none, none => downstreamUndefined := downstreamUndefined + 1
                            | _, _ => downstreamMismatch := downstreamMismatch + 1
                          else downstreamMismatch := downstreamMismatch + 1
                      if let some (flat, flatOuts) := tryFlattenDirectImplementation lib root (fun _ => none) caller call.name outs ds then
                        connectedChecked := connectedChecked + 1
                        if let some vals := evalGraphInputs (stdSemPartial lib) caller (fun _ => none) 2 connectedCall.ins then
                          for out in outs do
                            let before := evalGraphOutput (stdSemPartial lib) body.nodes (graphCallIface (fun _ => none) body.interfaceMap vals) body.outputs (body.nodes.length + 2) out.name
                            let after := evalGraphOutput (stdSemPartial lib) flat (fun _ => none) flatOuts (flat.length + 2) out.name
                            match before, after with
                            | some a, some b =>
                              if a = b then
                                connectedAgree := connectedAgree + 1
                                connectedNames := graph.name :: connectedNames
                              else
                                connectedMismatch := connectedMismatch + 1
                                IO.println s!"CONNECTED-DIFFER {String.ofList graph.name}"
                            | none, none => connectedUndefined := connectedUndefined + 1
                            | _, _ => connectedMismatch := connectedMismatch + 1
                        else
                          connectedMismatch := connectedMismatch + 1
                          IO.println s!"CONNECTED-INPUT-UNDEFINED {String.ofList graph.name}"
                  if let some (flat, flatOuts) := tryFlattenDirectImplementation lib root (fun _ => none) [call] call.name outs ds then
                    if variant == 0 then
                      checked := checked + 1
                      accepted := graph.name :: accepted
                    if let some vals := evalGraphInputs (stdSemPartial lib) [call] (fun _ => none) 1 call.ins then
                      for out in outs do
                        let before := evalGraphOutput (stdSemPartial lib) body.nodes (graphCallIface (fun _ => none) body.interfaceMap vals) body.outputs (body.nodes.length + 2) out.name
                        let after := evalGraphOutput (stdSemPartial lib) flat (fun _ => none) flatOuts (flat.length + 2) out.name
                        match before, after with
                        | some a, some b =>
                          if a = b then
                            if variant == 0 then
                              agree := agree + 1
                              evalNames := graph.name :: evalNames
                            else
                              sampleAgree := sampleAgree + 1
                              sampleNames := (graph.name, variant) :: sampleNames
                          else
                            differ := differ + 1
                            IO.println s!"DIFFER {String.ofList graph.name} {repr a} {repr b}"
                        | none, none =>
                          let liftedIface := fun name => (graphCallIface (fun _ => none) body.interfaceMap vals name).map RadicalVal.exact
                          let liftedOutputs := body.outputs.map fun output => GOutput.mk output.name (liftSrc output.src)
                          let liftedFlatOutputs := flatOuts.map fun output => GOutput.mk output.name (liftSrc output.src)
                          let rsem := radicalSem lib (stdSemPartial lib)
                          let beforeRoot := evalGraphOutput rsem (liftGraph body.nodes) liftedIface liftedOutputs (body.nodes.length + 2) out.name
                          let afterRoot := evalGraphOutput rsem (liftGraph flat) (fun _ => none) liftedFlatOutputs (flat.length + 2) out.name
                          match beforeRoot, afterRoot with
                          | some a, some b =>
                            if a = b then
                              symbolicAgree := symbolicAgree + 1
                              symbolicNames := (graph.name, variant) :: symbolicNames
                            else
                              symbolicMismatch := symbolicMismatch + 1
                              IO.println s!"SYMBOLIC-DIFFER {String.ofList graph.name} {repr a} {repr b}"
                          | none, none =>
                            if variant == 0 then bothNone := bothNone + 1
                            else sampleBothNone := sampleBothNone + 1
                          | _, _ =>
                            symbolicMismatch := symbolicMismatch + 1
                            IO.println s!"SYMBOLIC-ONE-NONE {String.ofList graph.name} {repr beforeRoot} {repr afterRoot}"
                        | _, _ =>
                          oneNone := oneNone + 1
                          IO.println s!"ONE-NONE {String.ofList graph.name} {repr before} {repr after}"
    IO.println s!"direct nodegraphs: selected={selected} built={built} checked={checked}"
    IO.println s!"flattened output values: agree={agree} differ={differ} both_undefined={bothNone} one_undefined={oneNone}"
    IO.println s!"synthetic samples: agree={sampleAgree} both_undefined={sampleBothNone}"
    IO.println s!"symbolic fallback: agree={symbolicAgree} mismatch={symbolicMismatch} names={symbolicNames.length}"
    IO.println s!"connected: checked={connectedChecked} agree={connectedAgree} undefined={connectedUndefined} mismatch={connectedMismatch} "
    IO.println s!"downstream: checked={downstreamChecked} agree={downstreamAgree} undefined={downstreamUndefined} mismatch={downstreamMismatch} "
    let requiredDownstream : List Str := ["NG_ramp4_float", "NG_line_float", "NG_switch_float"]
    let missingDownstream := requiredDownstream.filter fun name => !downstreamNames.contains name
    let requiredConnected : List Str := ["NG_ramp4_float", "NG_line_float", "NG_switch_float"]
    let missingConnected := requiredConnected.filter fun name => !connectedNames.contains name
    let requiredSymbolic : List (Str × Nat) := [("NG_distance_vector2", 1), ("NG_distance_vector2", 2),
      ("NG_distance_vector3", 1), ("NG_distance_vector3", 2),
      ("NG_distance_vector4", 1), ("NG_distance_vector4", 2), ("NG_line_float", 2)]
    let missingSymbolic := requiredSymbolic.filter fun p => !symbolicNames.contains p
    let requiredSample : List (Str × Nat) := [("NG_ramp_gradient", 1), ("NG_ramp_gradient", 2),
      ("NG_mincomponent_color3", 1), ("NG_mincomponent_color3", 2),
      ("NG_smoothstep_vector2", 1), ("NG_smoothstep_vector2", 2)]
    let missingSample := requiredSample.filter fun p => !sampleNames.contains p
    let required : List Str := ["NG_place2d_vector2", "NG_mincomponent_color3", "NG_ramp_gradient"]
    let missing := required.filter fun name => !accepted.contains name
    let requiredEval : List Str := ["NG_ramp_gradient", "NG_mincomponent_color3", "NG_smoothstep_vector2",
      "NG_distance_vector2", "NG_distance_vector3", "NG_distance_vector4"]
    let missingEval := requiredEval.filter fun name => !evalNames.contains name
    if selected < 208 || built < 207 || checked < 146 || !missing.isEmpty ||
        agree < 139 || sampleAgree < 319 || symbolicAgree < 7 || symbolicMismatch != 0 ||
        connectedChecked < 108 || connectedAgree < 71 || connectedMismatch != 0 || !missingConnected.isEmpty ||
        downstreamChecked < 19 || downstreamAgree < 11 || downstreamMismatch != 0 || !missingDownstream.isEmpty ||
        differ != 0 || oneNone != 0 || !missingEval.isEmpty || !missingSample.isEmpty || !missingSymbolic.isEmpty then
      IO.eprintln s!"direct nodegraph regression; missing structural: {missing.map String.ofList}; missing value: {missingEval.map String.ofList}; missing synthetic: {missingSample}; missing symbolic: {missingSymbolic}; missing connected: {missingConnected.map String.ofList}; missing downstream: {missingDownstream.map String.ofList}"
      return 1
    return 0
  | _ =>
    IO.eprintln "usage: mtlxspec-check-direct-graphs DEFS GRAPH_LIBRARY LINKED_LIBRARY"
    return 2
