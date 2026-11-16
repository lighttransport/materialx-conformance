import MtlxSpec.NormalHybridScale
open MtlxSpec.Certified MtlxSpec.Binary32

private def emit (factor power : Bits) : IO Unit := do
  if exponent factor<255 ∧ 0≤value factor then
    IO.println s!"S {factor.toNat} {power.toNat} 1 {(scaleUnitF32 factor power).toNat}"
  else IO.println s!"S {factor.toNat} {power.toNat} 0 {quietNaN.toNat}"

def main : IO UInt32 := do
  let upper : Bits := 0x3f52eef7
  match jointFactor upper powerScaleReserve with
  | none => throw (IO.userError "known policy factor rejected")
  | some factor =>
    IO.println s!"R {powerScaleReserve.toNat} {upper.toNat} {factor.lower.toNat} {factor.upper.toNat}"
    for p in ([0,1,0x00800000,0x3f000000,0x3f7fffff,0x3f800000,0x7f800000,0x7fc00000] : List Bits) do
      emit factor.lower p
  let boundaries : List Bits := [0,1,2,0x007fffff,0x00800000,0x01000000,0x27000000,
    0x33800000,0x34000000,0x3a800000,0x3f000000,0x3f7fffff,0x3f800000,0x3f800001,
    0x40000000,0x57800000,0x7e800000,0x7f000000,0x7f7ffffe,0x7f7fffff,0x7f800000,
    0x7f800001,0x7fc00000,0x80000000,0x80000001,0xbf000000,0xff800000,0xffc00000]
  for f in boundaries do
    for p in boundaries do emit f p
  let mut seed : UInt32 := 0x5eed5ca1
  for i in List.range 4096 do
    seed := 1664525*seed+1013904223
    let factor := if i%4=0 then seed else UInt32.ofNat (seed.toNat%2147483648)
    seed := 1664525*seed+1013904223
    emit factor seed
  return 0
