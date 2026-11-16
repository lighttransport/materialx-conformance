import MtlxSpec.IdealSmallTrig
open MtlxSpec.Certified MtlxSpec.Binary32

def emit (q delta : Rat) (quarter : Nat) : IO Unit := do
  let some c := certifyIdealSmallTrig q delta | throw (IO.userError "ideal trig enclosure rejected")
  unless enclosureWidthQ c.sine≤1/65536 && enclosureWidthQ c.cosine≤1/65536 do
    throw (IO.userError "ideal trig enclosure unexpectedly wide")
  IO.println s!"E {q.num} {q.den} {delta.num} {delta.den} {c.sine.lower} {c.sine.upper} {c.cosine.lower} {c.cosine.upper} {quarter}"

def main : IO Unit := do
  for q in ([-4/5,-idealQuarterPiQ,-2/5,0,2/5,idealQuarterPiQ,4/5] : List Rat) do
    for delta in ([(0:Rat),1/10^12,1/10^6] : List Rat) do
      emit q delta 0
  emit idealQuarterPiQ idealQuarterPiRadius 1
  let some quarter := certifyIdealSmallTrig idealQuarterPiQ idealQuarterPiRadius |
    throw (IO.userError "quarter-pi enclosure missing")
  unless enclosureWidthQ quarter.sine≤1/4194304 && enclosureWidthQ quarter.cosine≤1/4194304 do
    throw (IO.userError "quarter-pi enclosure lost useful precision")
  for (q,d) in ([(1,0),(-1,0),(0,-1),(0,(2:Rat)^129)] : List (Rat × Rat)) do
    unless (certifyIdealSmallTrig q d).isNone do throw (IO.userError "invalid/overflow ideal trig band accepted")
  IO.println s!"PASS: ideal trig bands=22, invalid/overflow rejected=4, quarter sine width={enclosureWidthQ quarter.sine}, cosine width={enclosureWidthQ quarter.cosine}"
