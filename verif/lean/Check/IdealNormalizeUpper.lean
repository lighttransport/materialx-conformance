import MtlxSpec.IdealNormalizeUpper
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut count := 0
  for x in ([-1,0,1/4,1] : List Rat) do
    for y in ([-1/2,1/2] : List Rat) do
      for z in ([1/2,2] : List Rat) do
        let some xb := rationalRealBand x (1/5) | throw (IO.userError "X band")
        let some yb := rationalRealBand y (1/10) | throw (IO.userError "Y band")
        let some zb := rationalRealBand z (1/10) | throw (IO.userError "Z band")
        let some out := positiveNormalizedUpper xb yb zb | throw (IO.userError "positive bound rejected")
        unless value out.upper<1 do throw (IO.userError "positive ratio upper lost dependency")
        IO.println s!"N {xb.lower} {xb.upper} {yb.lower} {yb.upper} {zb.lower} {zb.upper} {out.upper}"
        count := count+1
  let some neg := rationalRealBand (-1) (1/10) | throw (IO.userError "negative band")
  unless (positiveNormalizedUpper neg neg neg).isNone do throw (IO.userError "negative Z accepted")
  IO.println s!"PASS: dependent normalization boxes={count}, negative-Z rejection=1"
