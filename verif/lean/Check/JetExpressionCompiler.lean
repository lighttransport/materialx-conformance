import MtlxSpec.JetExpressionCompiler
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let some band := rationalRealBand (1/2) (1/32) | throw (IO.userError "band")
  for eta in ([0x3f000000,0x3fc00000] : List Bits) do
    let values : Array Bits := #[0x3e800000,0x3f400000,eta,0,0,0,oneBits,0x3f000000,0,oneBits,0x3f400000,0,oneBits]
    let env := fun i => if i=3 then SecondJetBox.identity band else SecondJetBox.constant (values[i%13]!)
    for (op,e) in ([(0,anisotropicFresnelExpr),(1,anisotropicJointResponseExpr)] : List (Nat × Expr)) do
      let some out := certifyExpressionJets env e | throw (IO.userError s!"response rejected {eta} {op}")
      let b := out.box
      IO.println s!"J {eta} {op} {b.value.lower} {b.value.upper} {b.first.lower} {b.first.upper} {b.second.lower} {b.second.upper}"
  let some crossing := rationalRealBand 0 1 | throw (IO.userError "crossing")
  let env := fun _ => SecondJetBox.identity crossing
  for e in ([.inv (.var 0),.sqrt (.var 0),.ifLE0 (.var 0) exprZero exprOne,.lit 0x7f800000] : List Expr) do
    unless (certifyExpressionJets env e).isNone do throw (IO.userError "unsafe expression accepted")
  unless (certifyExpressionJets env (.ifLE0 exprZero exprOne exprZero)).isSome do throw (IO.userError "constant zero branch rejected")
  IO.println "PASS: prepared Fresnel/joint response cases=4, domain rejections=4, zero branch=1"
