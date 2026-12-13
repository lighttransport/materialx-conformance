import MtlxSpec.Extension.LightBsdfBinary32Surface

/-! Emit decoded binary32 input words and four expected result words for strict C replay. -/
open MtlxSpec.Binary32 MtlxSpec.LightBsdf

def main : IO Unit := do
  let floor : UInt32 := 0x3c800000
  let rampEnd : UInt32 := 0x3d000000
  let half : UInt32 := 0x3f000000
  let one : UInt32 := 0x3f800000
  for a in [floor-1, floor, floor+1, half, one, one+1] do
    for f in [0, 0x3d23d70a, half, one] do
      for m in [0, 1, floor-1, floor, floor+1, rampEnd-1, rampEnd, rampEnd+1, half, one] do
        let white := whiteUpper32 (value a) (value m)
        let general := albedoUpper32 (value a) (value f) (value m)
        let cw := correctedWhiteUpper32 (value a) (value m)
        let cg := correctedAlbedoUpper32 (value a) (value f) (value m)
        let words := [a, f, m] ++ [white, general, cw, cg].map fun q => (roundRat q).bits
        IO.println (String.intercalate " " (words.map toString))
