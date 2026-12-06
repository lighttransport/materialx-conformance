import MtlxSpec.IsotropicMaskLoss
import MtlxSpec.IndexedRangeWitness
import Gen.ExprCode

open MtlxSpec.Certified Gen.ExprCode

private def targets : List Expr := [albedoHalfExpr 0,albedoHalfExpr 1,albedoHalfExpr 2,
  anisotropicFresnelExpr.substitute albedoPreparedScalarExpr,
  (anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr,
  (anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr,
  (isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr,
  isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr,albedoPreparedJointExpr]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected generated program Lean output path")
  let nodes := (targets.foldl (fun seen expr => expr.jetMemoOrder seen) []).reverse
  let mut lines := #["import MtlxSpec.IsotropicMaskLoss","import MtlxSpec.IndexedRangeWitness",
    "namespace MtlxSpec.Certified","set_option autoImplicit false","set_option maxRecDepth 200000",
    "set_option maxHeartbeats 0"]
  for (node,k) in nodes.zipIdx do
    lines := lines.push s!"private def node{k} : Expr := {← nodeCode nodes k node}"
  lines := lines.push "private def programExpressions : Nat → Expr"
  for (_,k) in nodes.zipIdx do lines := lines.push s!"  | {k} => node{k}"
  lines := lines.push "  | _ => exprZero"
  for (node,k) in nodes.zipIdx do
    lines := lines.push (s!"private def programNode{k} : RangeProgramNode programExpressions {k} := "++"{")
    lines := lines.push s!"  op := {← opCode nodes k node}"
    match node with
    | .ifLE0 c a b =>
      if a=exprZero ∧ b=c then
        let child := nodes.idxOf c
        lines := lines.push "  agrees := by"
        lines := lines.push "    intro input"
        lines := lines.push s!"    change (Expr.ifLE0 node{child} exprZero node{child}).real input = max 0 (node{child}.real input)"
        lines := lines.push s!"    exact Expr.nonneg_real node{child} input"
      else lines := lines.push "  agrees := by intro input; rfl"
    | _ => lines := lines.push "  agrees := by intro input; rfl"
    lines := lines.push "}"
  lines := lines.push "private def programNodes : (i : Nat) → Option (RangeProgramNode programExpressions i)"
  for (_,k) in nodes.zipIdx do lines := lines.push s!"  | {k} => some programNode{k}"
  lines := lines.push "  | _ => none"
  lines := lines.push "def albedoRangeProgram : RangeProgram := ⟨programExpressions,programNodes⟩"
  lines := lines.push s!"def albedoRangeProgramSize : Nat := {nodes.length}"
  let ids := targets.map (nodes.idxOf ·)
  let some h0 := ids[0]? | throw (IO.userError "missing half target")
  let some h1 := ids[1]? | throw (IO.userError "missing half target")
  let some h2 := ids[2]? | throw (IO.userError "missing half target")
  lines := lines.push s!"def albedoHalfProgramIndex (k : Fin 3) : Nat := ![{h0},{h1},{h2}] k"
  lines := lines.push "theorem albedoHalfProgram_target (k : Fin 3) :"
  lines := lines.push "    albedoRangeProgram.expressions (albedoHalfProgramIndex k) = albedoHalfExpr k := by"
  lines := lines.push "  fin_cases k <;> rfl"
  let f := ids[3]!
  lines := lines.push s!"def albedoFresnelProgramIndex : Nat := {f}"
  lines := lines.push "theorem albedoFresnelProgram_target : albedoRangeProgram.expressions albedoFresnelProgramIndex ="
  lines := lines.push "    anisotropicFresnelExpr.substitute albedoPreparedScalarExpr := by rfl"
  for (name,plain,loss,base) in [("Reflection",4,6,7),("Transmission",5,7,10)] do
    lines := lines.push s!"def albedo{name}ProgramIndex (isotropic : Bool) : Nat := if isotropic then {ids[loss]!} else {ids[plain]!}"
    let target := if base=7 then "(isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr"
      else "isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr"
    lines := lines.push s!"theorem albedo{name}Program_target (isotropic : Bool) :"
    lines := lines.push s!"    albedoRangeProgram.expressions (albedo{name}ProgramIndex isotropic) ="
    lines := lines.push s!"      (if isotropic then {target} else (anisotropicMaskExpr {base}).substitute albedoPreparedScalarExpr) := by"
    lines := lines.push "  cases isotropic <;> rfl"
  lines := lines.push s!"def albedoJointProgramIndex : Nat := {ids[8]!}"
  lines := lines.push "theorem albedoJointProgram_target : albedoRangeProgram.expressions albedoJointProgramIndex = albedoPreparedJointExpr := by rfl"
  lines := lines.push "end MtlxSpec.Certified"
  IO.FS.writeFile path (String.intercalate "\n" lines.toList++"\n")
  IO.println s!"emitted {nodes.length} indexed nodes; all semantic identities and target links still require kernel checking"
