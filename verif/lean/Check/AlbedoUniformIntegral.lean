import MtlxSpec.AlbedoUniformPartition
import MtlxSpec.PartitionSerialization

open MtlxSpec.Certified MtlxSpec.Binary32

private def parseBits (s : String) : Option Bits := do
  let n ← s.toNat?
  if n ≤ 4294967295 then some (UInt32.ofNat n) else none

private def parseBox (lo hi : String) : Option Enclosure := do
  let l ← parseBits lo
  let h ← parseBits hi
  let e : Enclosure := ⟨l,h⟩
  if e.WellFormed then some e else none

/-- UVP1 transports topology only. Physical ranges are recomputed in Lean over
all three parameter intervals and every UV point in every partition leaf. -/
def main (args : List String) : IO Unit := do
  let boundsOnly := args.head? == some "--bounds"
  let args := if boundsOnly then args.drop 1 ++ ["1","1"] else args
  let [path,ml,mh,al,ah,el,eh,un,ud] := args |
    throw (IO.userError "expected: UVP1-path muLoBits muHiBits alphaLoBits alphaHiBits etaLoBits etaHiBits upperNum upperDen (decimal integers)")
  let some mu := parseBox ml mh | throw (IO.userError "invalid mu enclosure")
  let some alpha := parseBox al ah | throw (IO.userError "invalid alpha enclosure")
  let some eta := parseBox el eh | throw (IO.userError "invalid eta enclosure")
  let some n := un.toInt? | throw (IO.userError "invalid upper numerator")
  let some d := ud.toNat? | throw (IO.userError "invalid upper denominator")
  if d=0 then throw (IO.userError "zero upper denominator")
  let upper : Rat := (n:Rat)/(d:Rat)
  let text ← IO.FS.readFile path
  let tokens := (((text.replace "\n" " ").replace "\r" " ").replace "\t" " ").splitOn " " |>.filter (fun s => !s.isEmpty)
  let "UVP1"::tokens := tokens | throw (IO.userError "missing UVP1 header")
  let some (tree,[]) := parsePartitionTokens tokens.length tokens |
    throw (IO.userError "invalid or trailing partition tokens")
  let params : AlbedoParameterBox := ![mu,alpha,eta]
  if boundsOnly then
    let some out := checkUvIntegralPartition (safeUniformAlbedoLeaf params) tree 0 1 0 1 |
      throw (IO.userError "uniform physical integral enclosure rejected")
    IO.println s!"B {out.integral.lower.num} {out.integral.lower.den} {out.integral.upper.num} {out.integral.upper.den}"
    IO.println "uniform ideal cap integral enclosure; installed-table oracle and native rounding remain separate obligations"
    return
  unless checkSafeUniformAlbedoIntegral params tree upper do
    throw (IO.userError "uniform physical integral bound rejected")
  IO.println s!"uniform ideal cap integral accepted: upper={upper.num}/{upper.den}"
  IO.println "installed-table oracle, native lobe rounding and renderer conservation remain separate obligations"
