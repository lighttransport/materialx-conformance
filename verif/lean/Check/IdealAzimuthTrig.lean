import MtlxSpec.IdealAzimuthTrig
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut count := 0
  for i in List.range 9 do
    for d in ([0,1/16777216,16/16777216] : List Rat) do
      let q : Rat := i/8
      let a := max 0 (q-d)
      let b := min 1 (q+d)
      let some c := certifyIdealAzimuthTrig a b | throw (IO.userError "azimuth rejected")
      unless enclosureWidthQ c.sine ≤ 1/65536 && enclosureWidthQ c.cosine ≤ 1/65536 do
        throw (IO.userError "azimuth enclosure too wide")
      IO.println s!"E {a.num} {a.den} {b.num} {b.den} {c.sine.lower} {c.sine.upper} {c.cosine.lower} {c.cosine.upper}"
      count := count+1
  for (a,b) in ([(-1,0),(0,2),(1,0)] : List (Rat × Rat)) do
    unless (certifyIdealAzimuthTrig a b).isNone do throw (IO.userError "invalid azimuth accepted")
  IO.println s!"PASS: full-turn azimuth bands={count}, invalid rejected=3"
