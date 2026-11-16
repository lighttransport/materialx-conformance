import MtlxSpec.IndexMatchedPacket
open MtlxSpec.Certified MtlxSpec.Binary32
private def row (factor : Bits) (normal view : BitVec3) : IO Unit := do
  let result := indexMatchedPacket factor normal view
  let preamble := s!"{factor.toNat} {normal.x.toNat} {normal.y.toNat} {normal.z.toNat} {view.x.toNat} {view.y.toNat} {view.z.toNat}"
  match result with
  | none => IO.println s!"{preamble} 0 0 0 0 0 0 0 0 0 0 0"
  | some p => IO.println s!"{preamble} 1 {p.scatter.direction.x.toNat} {p.scatter.direction.y.toNat} {p.scatter.direction.z.toNat} {p.scatter.weight.toNat} {p.scatter.kind} {p.density.toNat} {p.cosine.toNat} {p.coefficient.toNat} {p.power.toNat} {if p.atomic then 1 else 0}"
def main : IO UInt32 := do
  let vectors : List BitVec3 := [⟨0,0,oneBits⟩,⟨0x80000000,0,0xbf800000⟩,
    ⟨oneBits,0x80000000,0⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
    ⟨1,0x80000001,oneBits⟩,⟨0,0,0⟩,⟨0,0,0x40000000⟩,
    ⟨0x7fc00000,0,oneBits⟩,⟨0x7f800000,0,0⟩]
  for n in vectors do
    for v in vectors do
      for f in [0,0x80000000,1,0x007fffff,0x3f000000,oneBits,0x3f9b0000,
        0x7f7fffff,0xbf000000,0x7f800000,0xff800000,0x7fc00001] do row f n v
  return 0
