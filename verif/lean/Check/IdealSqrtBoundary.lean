import MtlxSpec.VndfAdaptive
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  for (q,r) in ([(-2,1),(0,1),(2,1),(0,0)] : List (Rat × Rat)) do
    let some input := rationalRealBand q r | throw (IO.userError "radicand band")
    let some root := idealSqrtRange input | throw (IO.userError "ideal sqrt boundary rejected")
    let clamp : Expr := .ifLE0 (.var 0) exprZero (.var 0)
    let some positive := clamp.idealRange (fun _ => input) | throw (IO.userError "ideal clamp boundary rejected")
    IO.println s!"S {input.lower} {input.upper} {root.lower} {root.upper} {positive.lower} {positive.upper}"
  let ax : Bits := 0x3e800000
  let ay : Bits := 0x3f400000
  let mut count := 0
  for view in ([⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩] : List BitVec3) do
    let some stretched := certifyStretchedView ax ay view | throw (IO.userError "view rejected")
    for i in List.range 8 do
      for (c,d) in ([(0,1/8),(7/8,1)] : List (Rat × Rat)) do
        let a : Rat := i/8
        let b : Rat := (i+1)/8
        let some cap := certifyIdealCapCell stretched.z a b c d | throw (IO.userError "cap boundary rejected")
        IO.println s!"C {ax} {ay} {view.x} {view.y} {view.z} {a.num} {a.den} {b.num} {b.den} {c.num} {c.den} {d.num} {d.den} {cap.x.lower} {cap.x.upper} {cap.y.lower} {cap.y.upper} {cap.height.lower} {cap.height.upper} {cap.radius.lower} {cap.radius.upper}"
        count := count+1
  IO.println s!"PASS: ideal sqrt/clamp boundary boxes=4, cap boundary cells={count}"
