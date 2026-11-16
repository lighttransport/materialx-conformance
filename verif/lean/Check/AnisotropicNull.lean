import MtlxSpec.AnisotropicLocalNull
open MtlxSpec.Certified MtlxSpec.Binary32
private def emit (xs : List Nat) : IO Unit := IO.println (String.intercalate " " (xs.map toString))
private def vec (v : BitVec3) : List Nat := [v.x.toNat,v.y.toNat,v.z.toNat]
private def row (ax ay eta : Bits) (view half : BitVec3) : IO Unit := do
  let prior := prepareAnisotropicLocalRouted ax ay eta view half
  let n := prepareAnisotropicLocalNull ax ay eta view half
  let prepared := prepareAnisotropicLocalEvent ax ay eta view half
  let pf := match prepared with | none => 0 | some (.scatter _) => 1 | some (.null _) => 2
  let nf := match n with
    | none => [0]
    | some n => [1,n.reflectionNorm.lower.toNat,n.reflectionNorm.upper.toNat,n.reflectionZ.lower.toNat,
        n.reflectionZ.upper.toNat,n.discriminant.lower.toNat,n.discriminant.upper.toNat]++
      vec (reflectedF32 half view)++[(clampUnitF32 (half.dotF32 view)).toNat]
  let events := match prepared with
    | none => []
    | some p => ([0,0x80000000,0xffffffff] : List UInt32).flatMap (fun w =>
      match sampleAnisotropicLocalEvent p w with
      | .terminated => [1,0,0,0,0]
      | .scatter d weight => [0]++vec d++[weight.toNat])
  emit ([ax.toNat,ay.toNat,eta.toNat]++vec view++vec half++[if prior.isSome then 1 else 0,pf]++nf++events++[if (outgoingInputs localPositiveNormal view half eta).isSome then 1 else 0])
private def rows : IO Unit := do
  for (ax,ay) in ([(0x3e800000,0x3f400000),(oneBits,oneBits)] : List (Bits×Bits)) do
    for eta in ([0x3f000000,0x3fa00000,0x40000000] : List Bits) do
      for view in ([⟨0,0,oneBits⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0xbf19999a,0,0x3f4ccccd⟩] : List BitVec3) do
        for half in ([⟨0x3f4ccccd,0,0x3f19999a⟩,⟨0,0x3f4ccccd,0x3f19999a⟩,
          ⟨0x3f3504f3,0,0x3f3504f3⟩,⟨0,0,oneBits⟩] : List BitVec3) do
          row ax ay eta view half
  for offset in List.range 9 do
    row 0x3e800000 0x3f400000 0x40400000 ⟨0x3f19999a,0,0x3f4ccccd⟩ ⟨0x3f64f92e,0,UInt32.ofNat (0x3ee4f92a+offset)⟩
  for offset in List.range 9 do
    row 0x3e800000 0x3f400000 0x3fa00000 ⟨0,0,oneBits⟩ ⟨0x3f4ccccd,0,UInt32.ofNat (0x3f199996+offset)⟩
  for eta in ([oneBits,0,0x7f800000,1,0x7f7fffff] : List Bits) do
    row 0x3e800000 0x3f400000 eta ⟨0,0,oneBits⟩ ⟨0x3f4ccccd,0,0x3f19999a⟩
  row 0 0x3f400000 0x40000000 ⟨0,0,oneBits⟩ ⟨0x3f4ccccd,0,0x3f19999a⟩
  row 0x3e800000 0x3f400000 0x40000000 ⟨0,0,0⟩ ⟨0x3f4ccccd,0,0x3f19999a⟩
def main : IO Unit := rows
