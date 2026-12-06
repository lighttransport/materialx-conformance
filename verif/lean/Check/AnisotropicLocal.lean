import MtlxSpec.AnisotropicLocalGeometry
open MtlxSpec.Certified MtlxSpec.Binary32
private def emit (xs : List Nat) : IO Unit := IO.println (String.intercalate " " (xs.map toString))
private def vec (v : BitVec3) : List Nat := [v.x.toNat,v.y.toNat,v.z.toNat]
private def row (ax ay eta : Bits) (view half : BitVec3) : IO Unit := do
  let out := prepareAnisotropicLocal ax ay eta view half
  let fields := match out with
    | none => [0]
    | some p => [1]++vec p.reflection.direction++vec p.transmission.direction++
      ((List.finRange 13).map (fun i => (p.scalars i).toNat))++
      [p.power.kernel.threshold,p.power.kernel.reflectionWeight.toNat,p.power.kernel.transmissionWeight.toNat]++
      ([0,0x80000000,0xffffffff] : List UInt32).flatMap (fun w =>
        let s := sampleAnisotropicLocal p w;vec s.1++[s.2.toNat])
  emit ([ax.toNat,ay.toNat,eta.toNat]++vec view++vec half++fields)
def main : IO Unit := do
  for (ax,ay) in ([(0x3e800000,0x3f400000),(oneBits,oneBits)] : List (Bits×Bits)) do
    for eta in ([0x3f000000,0x40000000,0x3f800001,oneBits] : List Bits) do
      for view in ([⟨0,0,oneBits⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
        ⟨0,0x3f19999a,0x3f4ccccd⟩,⟨0x3f7d70a4,0,0x3e107523⟩] : List BitVec3) do
        for half in ([⟨0,0,oneBits⟩,⟨0x3e800000,0,0x3f77def6⟩] : List BitVec3) do
          row ax ay eta view half
  row 0x3e800000 0x3f400000 0x3f000000 ⟨0,0,0⟩ ⟨0,0,oneBits⟩
  row 0 0x3f400000 0x3f000000 ⟨0,0,oneBits⟩ ⟨0,0,oneBits⟩
