import MtlxSpec.TransmissionIdealTransfer
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let views : List BitVec3 := [⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩]
  let halves : List BitVec3 := [⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
    ⟨0xbf19999a,0,0x3f4ccccd⟩,⟨0,0x3f800000,0⟩,⟨0x3f4ccccd,0,0x3f19999a⟩]
  let mut accepted := 0
  let mut rejected := 0
  let mut maxError : Rat := 0
  for view in views do
    for half in halves do
      for eta in ([0x3f000000,oneBits,0x3fa00000,0x3fc00000,0x40000000] : List Bits) do
        match certifyTransmissionRoundoff half view eta with
        | none => rejected := rejected+1
        | some c =>
          let cosine := snellCosineF32 half view
          let raw := transmittedRawF32 half view eta cosine
          let r := transmittedF32 half view eta cosine
          unless value raw.lengthF32>0 && 0≤c.error do throw (IO.userError "invalid transmission certificate")
          unless normalizedTransmissionExpr.f32 (outgoingEnv half view eta cosine)==r do
            throw (IO.userError "normalization schedule mismatch")
          let n := value r.x^2+value r.y^2+value r.z^2
          unless |n-1|≤1/32768 do throw (IO.userError "transmission norm diagnostic failed")
          IO.println s!"T {half.x} {half.y} {half.z} {view.x} {view.y} {view.z} {eta} {cosine} {r.x} {r.y} {r.z} {c.error.num} {c.error.den} {(enclosureWidthQ c.snell.incidence).num} {(enclosureWidthQ c.snell.incidence).den} {c.length.lower}"
          maxError := max maxError c.error
          accepted := accepted+1
  for (half,eta) in ([
      (⟨0x7fc00000,0,0⟩,0x3fc00000),
      (⟨0x3f800000,0,0⟩,0x40000000)] : List (BitVec3 × Bits)) do
    unless (certifyTransmissionRoundoff half ⟨0,0,0x3f800000⟩ eta).isNone do
      throw (IO.userError "invalid/TIR transmission accepted")
  let normal : BitVec3 := ⟨0,0,oneBits⟩
  let some matched := certifyTransmissionRoundoff normal normal oneBits |
    throw (IO.userError "matched-index normal incidence rejected")
  let direction := transmittedF32 normal normal oneBits (snellCosineF32 normal normal)
  unless value direction.x == 0 && value direction.y == 0 && value direction.z == -1 &&
      0 ≤ matched.error && matched.error ≤ 1/32768 do
    throw (IO.userError "matched-index normal incidence did not certify the antipodal direction")
  unless accepted≥25 && rejected≥20 do throw (IO.userError "insufficient transmission coverage")
  IO.println s!"PASS: transmission roundoff accepted={accepted}, rejected={rejected}, invalid/TIR=2, max certificate={maxError}"
