import MtlxSpec.RationalRangeWitnessExport
import MtlxSpec.AlbedoUniformCell
import MtlxSpec.AlbedoRangeProgram

open MtlxSpec.Certified MtlxSpec.Binary32

private def params (k : Fin 3) : Enclosure :=
  if k.val < 2 then ⟨0x3f000000,0x3f000010⟩ else ⟨0x3fc00000,0x3fc00008⟩

private def ratCode (q : Rat) : String := s!"(({q.num} : Rat) / {q.den})"
private def intervalCode (r : IntegralBounds) : String := s!"⟨{ratCode r.lower}, {ratCode r.upper}⟩"

private def nodeCode (nodes : List Expr) (index : Nat) (expr : Expr) : IO String := do
  let child := fun e => do
    let i := nodes.idxOf e
    if i ≥ index then throw (IO.userError "invalid candidate DAG order")
    pure s!"witnessExpr{i}"
  match expr with
  | .var n => pure s!".var {n}"
  | .lit x => pure s!".lit {x.toNat}"
  | .neg a => pure s!".neg {← child a}"
  | .add a b => pure s!".add {← child a} {← child b}"
  | .sub a b => pure s!".sub {← child a} {← child b}"
  | .mul a b => pure s!".mul {← child a} {← child b}"
  | .inv a => pure s!".inv {← child a}"
  | .divide a b => pure s!".divide {← child a} {← child b}"
  | .sqrt a => pure s!".sqrt {← child a}"
  | .ifLE0 c a b => pure s!".ifLE0 {← child c} {← child a} {← child b}"

def main (args : List String) : IO Unit := do
  let (path,joint,indexed) ← match args with
    | [path] => pure (path,false,false)
    | [path,"joint"] => pure (path,true,false)
    | [path,"indexed"] => pure (path,false,true)
    | [path,"joint","indexed"] => pure (path,true,true)
    | _ => throw (IO.userError "expected output Lean path, optionally joint and/or indexed")
  let some trig := certifyIdealAzimuthTrig (1/6) (1/6+1/65536) | throw (IO.userError "phase")
  let some v := rationalRealBand ((1/4+1/4+1/65536)/2) ((1/65536)/2) | throw (IO.userError "height")
  let geometryBox := albedoCellBox params trig v
  let (box,expr,targetCode) ← if joint then do
      let some half := certifyAlbedoHalf geometryBox | throw (IO.userError "half")
      pure (albedoStageBox geometryBox half,albedoPreparedJointExpr,"albedoPreparedJointExpr")
    else pure (geometryBox,albedoHalfExpr 0,"albedoHalfExpr 0")
  let nodes := (expr.jetMemoOrder []).reverse
  let data := exportIdealRationalWitness box expr
  let some result := checkRationalRangeWitness (rationalWitnessBox box) data expr |
    throw (IO.userError "candidate rational witness rejected")
  if indexed then
    let target := if joint then albedoJointProgramIndex else albedoHalfProgramIndex 0
    let mut code : IndexedRangeWitness := []
    for (e,r) in data do
      let some id := (List.range albedoRangeProgramSize).find? (fun i => albedoRangeProgram.expressions i = e) |
        throw (IO.userError "expression not in checked program")
      code := code++[(id,r)]
    let some indexedResult := checkIndexedRangeWitness albedoRangeProgram (rationalWitnessBox box) code target |
      throw (IO.userError "indexed candidate rejected")
    unless indexedResult=result do throw (IO.userError "indexed result drift")
    let mut lines := ["import MtlxSpec.AlbedoRangeProgram", "open MtlxSpec.Certified",
      "set_option autoImplicit false", "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
      "private def witnessBox (n : Nat) : IntegralBounds :=", "  match n with"]
    for n in List.range 6 do lines := lines++[s!"  | {n} => {intervalCode (rationalWitnessBox box n)}"]
    lines := lines++["  | _ => ⟨0,0⟩", "private def witnessData : IndexedRangeWitness := ["]
    for (i,r) in code do lines := lines++[s!"  ({i},{intervalCode r}),"]
    lines := lines++["]",s!"private def witnessResult : IntegralBounds := {intervalCode result}",
      s!"example : albedoRangeProgram.expressions {target} = ({targetCode}) := by rfl",
      s!"example : checkIndexedRangeWitness albedoRangeProgram witnessBox witnessData {target} = some witnessResult := by",
      "  decide +kernel"]
    IO.FS.writeFile path (String.intercalate "\n" lines++"\n")
    IO.println s!"exported {code.length} indexed nodes; kernel proof still required"
    return
  let mut lines := ["import MtlxSpec.RationalRangeWitness", "import MtlxSpec.AlbedoUniformResponse",
    "open MtlxSpec.Certified", "set_option maxRecDepth 200000", "set_option maxHeartbeats 0"]
  lines := lines ++ ["private def witnessBox (n : Nat) : IntegralBounds :=", "  match n with"]
  for n in List.range 6 do
    lines := lines ++ [s!"  | {n} => {intervalCode (rationalWitnessBox box n)}"]
  lines := lines ++ ["  | _ => ⟨0,0⟩"]
  for (node,i) in nodes.zipIdx do
    lines := lines ++ [s!"private def witnessExpr{i} : Expr := {← nodeCode nodes i node}"]
  lines := lines ++ ["private def witnessData : List (Expr × IntegralBounds) := ["]
  for (e,r) in data do
    lines := lines ++ [s!"  (witnessExpr{nodes.idxOf e}, {intervalCode r}),"]
  lines := lines ++ ["]", s!"private def witnessResult : IntegralBounds := {intervalCode result}",
    s!"example : witnessExpr{nodes.idxOf expr} = ({targetCode}) := by rfl",
    s!"example : checkRationalRangeWitness witnessBox witnessData ({targetCode}) = some witnessResult := by",
    "  decide +kernel"]
  IO.FS.writeFile path (String.intercalate "\n" lines ++ "\n")
  let some original := idealRangeMemo box expr | throw (IO.userError "reference range rejected")
  let mut baseline := ["import MtlxSpec.AlbedoUniformResponse", "open MtlxSpec.Certified MtlxSpec.Binary32",
    "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
    "private def box (n : Nat) : Enclosure :=", "  match n with"]
  for n in List.range 6 do
    baseline := baseline ++ [s!"  | {n} => ⟨{(box n).lower.toNat},{(box n).upper.toNat}⟩"]
  baseline := baseline ++ ["  | _ => ⟨0,0⟩",
    s!"example : idealRangeMemo box ({targetCode}) = some ⟨{original.lower.toNat},{original.upper.toNat}⟩ := by",
    "  decide +kernel"]
  IO.FS.writeFile (path++".baseline.lean") (String.intercalate "\n" baseline ++ "\n")
  IO.println s!"exported {data.length} checked rational candidate nodes; kernel proof still required"
