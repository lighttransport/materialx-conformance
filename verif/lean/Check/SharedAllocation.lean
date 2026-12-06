import MtlxSpec.SharedAllocation
open MtlxSpec.Certified MtlxSpec.Binary32
private def row (p r t : Bits) : IO Unit := do
  match allocateSharedPower p r t with
  | none => IO.println s!"A {p.toNat} {r.toNat} {t.toNat} 0 0 0 0"
  | some out => IO.println s!"A {p.toNat} {r.toNat} {t.toNat} 1 {out.factor.toNat} {out.reflection.toNat} {out.transmission.toNat}"
def main : IO Unit := do
  for p in ([0,1,0x33800000,0x3f000000,0x3f800000,0x7f7fffff,0x7f800000,0x80000000,0xbf000000] : List Bits) do
    for r in ([0,1,0x00800000,0x3dcccccd,0x3f000000,0x3f800000,0x7f7fffff] : List Bits) do
      for t in ([0,1,0x3dcccccd,0x3f000000,0x3f800000,0x7f7fffff] : List Bits) do row p r t
  let mut seed : Bits := 0xa110ca7e
  for _ in List.range 256 do
    seed := 1664525*seed+1013904223
    let p := UInt32.ofNat (1+seed.toNat%0x3f800000)
    seed := 1664525*seed+1013904223
    let r := UInt32.ofNat (seed.toNat%0x40800000)
    seed := 1664525*seed+1013904223
    row p r (UInt32.ofNat (seed.toNat%0x40800000))
