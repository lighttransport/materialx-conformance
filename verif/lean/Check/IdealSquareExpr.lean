import MtlxSpec.IdealSquareExpr
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  for (q,r) in ([(-2,1),(0,1),(2,1),(0,0)] : List (Rat × Rat)) do
    let some input := rationalRealBand q r | throw (IO.userError "input band")
    let some square := idealSquareRange input | throw (IO.userError "square rejected")
    let expr : Expr := .sqrt (.mul (.var 0) (.var 0))
    let some root := expr.idealRange (fun _ => input) | throw (IO.userError "square-root rejected")
    unless 0≤value square.lower do throw (IO.userError "negative ideal square lower")
    IO.println s!"S {input.lower} {input.upper} {square.lower} {square.upper} {root.lower} {root.upper}"
  IO.println "PASS: square-aware expression boxes=4"
