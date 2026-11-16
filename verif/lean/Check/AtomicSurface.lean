import MtlxSpec.CollapsedSurfacePacket
open MtlxSpec.Certified MtlxSpec.Binary32
private def bit (b : Bool) : Nat := if b then 1 else 0
private def emit (tag : String) (fields : List Nat) : IO Unit :=
  IO.println (tag++" "++String.intercalate " " (fields.map toString))
private def kernelFields (k : Option BranchKernel) : List Nat :=
  match k with
  | none => [0,0,0,0]
  | some x => [1,x.threshold,x.reflectionWeight.toNat,x.transmissionWeight.toNat]
private def surfaceFields (p : Option WorldSurfacePacket) : List Nat :=
  match p with
  | none => List.replicate 11 0
  | some x => [1,x.scatter.direction.x.toNat,x.scatter.direction.y.toNat,x.scatter.direction.z.toNat,
      x.scatter.weight.toNat,x.scatter.kind,x.density.toNat,x.cosine.toNat,x.coefficient.toNat,x.power.toNat,bit x.atomic]
private def genericRow (r t eta word : Bits) (mode : Bool) : IO Unit := do
  let p := makeAtomicBranchPacket r t eta word mode
  let result := match p with
    | none => [0,0,0,0,0]
    | some x => [1,bit x.reflected,x.mass.toNat,x.pair.bsdf.toNat,x.pair.power.toNat]
  emit "G" ([r.toNat,t.toNat,eta.toNat,word.toNat,bit mode]++kernelFields (finiteBranchKernel r t)++result)
private def physicalRow (factor alpha eta : Bits) (normal : BitVec3) (word : Bits) (mode : Bool) : IO Unit := do
  let azimuth : Bits := 0x9382be15
  let radial : Bits := 0xffffffab
  let allocation := collapsedAllocation factor alpha eta
  let af := match allocation with
    | none => [0,0,0,0]
    | some x => [1,x.factor.toNat,x.reflection.toNat,x.transmission.toNat]
  let kernel := allocation.bind fun a => finiteBranchKernel a.reflection a.transmission
  let cosine := ggxNdfCosF32 alpha (pcgUniform24Bits radial)
  let scatter := if alpha=0 then none else checkedWorldScatter factor alpha eta normal azimuth cosine word
  let old := if alpha=0 then none else pairedWorldSurface factor alpha eta normal azimuth cosine word mode
  let previous := match scatter with | none => [0,0] | some x => [1,x.weight.toNat]
  let result := quantizedWorldSurface factor alpha eta normal azimuth cosine word mode
  emit "C" ([factor.toNat,alpha.toNat,eta.toNat,normal.x.toNat,normal.y.toNat,normal.z.toNat,
    azimuth.toNat,radial.toNat,word.toNat,bit mode]++af++kernelFields kernel++previous++
    [bit old.isSome]++surfaceFields result)
def main : IO UInt32 := do
  for (r,t) in ([(0,0),(0,oneBits),(oneBits,0),(0x3d23d70a,0x3f75c28f),
      (1,oneBits),(oneBits,1),(0x3f000000,0x3f000000)] : List (Bits×Bits)) do
    for eta in [0x3f000000,oneBits,0x40000000] do
      for word in [0,255,0x7fffffff,0xffffffff] do
        for mode in [false,true] do genericRow r t eta word mode
  for (r,t,eta) in ([(0x7fc00000,oneBits,oneBits),(0xbf000000,oneBits,oneBits),
      (oneBits,0,0),(0,oneBits,0x7f800000)] : List (Bits×Bits×Bits)) do
    genericRow r t eta 0 false
  let normals : List BitVec3 := [⟨0,0,oneBits⟩,⟨0x3f19999a,0,0x3f4ccccd⟩]
  for alpha in [0,1,0x1a000000,0x393504f3] do
    for eta in [0x3f000000,0x40000000,0x3f800001,oneBits] do
      for normal in normals do
        for word in [0,0xffffffff] do
          for mode in [false,true] do physicalRow 0x3f9b0000 alpha eta normal word mode
  for alpha in [0x393504f4,0x3f000000] do
    for eta in [0x3f000000,0x3f800001] do
      for word in [0,0xffffffff] do
        for mode in [false,true] do physicalRow oneBits alpha eta ⟨0,0,oneBits⟩ word mode
  for factor in [0,0x80000000,0xbf000000,0x7fc00000] do
    for mode in [false,true] do physicalRow factor 1 0x3f000000 ⟨0,0,oneBits⟩ 0xffffffff mode
  for normal in ([⟨0x80000000,0,0xbf800000⟩,⟨0,0,0⟩,⟨0x7fc00000,0,oneBits⟩] : List BitVec3) do
    for mode in [false,true] do physicalRow oneBits 1 0x3f000000 normal 0 mode
  return 0
