import MtlxSpec.RealInputCertificate
open MtlxSpec.Certified MtlxSpec.Binary32

-- roundUnitReal_rat proves these computable rational expectations are exactly
-- the concrete real map, including midpoint ties. No real decision is executed.
private def emit (q : Rat) : IO Unit := do
  if q<0 ∨ 1<q then throw (IO.userError "input escaped unit interval")
  IO.println s!"{q.num} {q.den} {(roundRat q false).bits.toNat}"

def main : IO UInt32 := do
  for e in List.range 128 do
    for f in [0,1,4194303,8388606,8388607] do
      let m := e*8388608+f
      if m≤1065353216 then
        let a := magnitudeRat m
        emit a
        if m<1065353216 then
          let b := magnitudeRat (m+1)
          let mid := (a+b)/2
          let delta := (b-a)/1048576
          for q in [b,mid,mid-delta,mid+delta,a+(b-a)/4,a+3*(b-a)/4] do emit q
  let mut seed : UInt64 := 0x5eed1234beef
  for _ in List.range 4096 do
    seed := seed*6364136223846793005+1442695040888963407
    emit ((seed.toNat%1099511627776:Nat)/1099511627776:Rat)
  return 0
