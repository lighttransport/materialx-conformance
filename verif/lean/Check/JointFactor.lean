import MtlxSpec.JointFactor
open MtlxSpec.Certified MtlxSpec.Binary32

private def emit (upper reserve : Bits) : IO Unit := do
  match jointFactor upper reserve with
  | none => IO.println s!"{upper.toNat} {reserve.toNat} 0 {quietNaN.toNat} {quietNaN.toNat}"
  | some out => IO.println s!"{upper.toNat} {reserve.toNat} 1 {out.lower.toNat} {out.upper.toNat}"

def main : IO UInt32 := do
  let boundaries : List Bits := [0,1,2,0x007fffff,0x00800000,0x01000000,0x27000000,
    0x3a800000,0x3c23d70a,0x3f000000,0x3f52eef7,0x3f7ffffe,0x3f7fffff,0x3f800000,
    0x3f800001,0x40000000,0x7e800000,0x7f000000,0x7f7ffffe,0x7f7fffff,0x7f800000,
    0x7fc00000,0x80000000,0x80000001,0xbf000000,0xff800000,0xffc00000]
  for upper in boundaries do
    for reserve in boundaries do emit upper reserve
  let mut seed : UInt32 := 0x5eedfac7
  for _ in List.range 2048 do
    seed := 1664525*seed+1013904223
    let upper := UInt32.ofNat (1+seed.toNat%2139095039)
    seed := 1664525*seed+1013904223
    let reserve := UInt32.ofNat (seed.toNat%1065353216)
    emit upper reserve
  return 0
