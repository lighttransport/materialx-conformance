import MtlxSpec.IdealCapCell
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut count := 0
  for s in ([1/10,1/2,1] : List Rat) do
    let some sz := rationalRealBand s (1/100000000) | throw (IO.userError "Z band rejected")
    for i in List.range 9 do
      for v in ([1/4,3/4] : List Rat) do
        let a : Rat := max 0 (i/8-1/16777216)
        let b : Rat := min 1 (i/8+1/16777216)
        let c := v-1/16777216
        let d := v+1/16777216
        let some out := certifyIdealCapCell sz a b c d | throw (IO.userError "cap cell rejected")
        unless enclosureWidthQ out.x ≤ 1/65536 && enclosureWidthQ out.y ≤ 1/65536 && enclosureWidthQ out.height ≤ 1/65536 do
          throw (IO.userError "ideal cap cell too wide")
        IO.println s!"E {s.num} {s.den} {a.num} {a.den} {b.num} {b.den} {c.num} {c.den} {d.num} {d.den} {out.height.lower} {out.height.upper} {out.radius.lower} {out.radius.upper} {out.x.lower} {out.x.upper} {out.y.lower} {out.y.upper}"
        count := count+1
  for (c,d) in ([(-1,0),(0,2),(1,0)] : List (Rat × Rat)) do
    unless (certifyIdealCapCell ⟨0,0⟩ 0 1 c d).isNone do throw (IO.userError "invalid height accepted")
  IO.println s!"PASS: ideal cap cells={count}, invalid height intervals rejected=3"
