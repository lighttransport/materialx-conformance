import MtlxSpec.AnisotropicLocalMatched
open MtlxSpec.Certified MtlxSpec.Binary32
private def emit (xs : List Nat) : IO Unit := IO.println (String.intercalate " " (xs.map toString))
private def vec (v : BitVec3) : List Nat := [v.x.toNat,v.y.toNat,v.z.toNat]
private def priorKind (p : AnisotropicLocalPrepared) (w : UInt32) : Nat :=
  match p with
  | .null _ => 0
  | .scatter (.prior (.regular p)) => if w.toNat/256<p.power.kernel.threshold then 0 else 1
  | .scatter (.prior (.tir _)) => 0
  | .scatter (.horizon _) => 1
private def eventRow (p : AnisotropicLocalIndexedPrepared) (w : UInt32) : List Nat :=
  match sampleAnisotropicLocalIndexed p w with
  | .atom d => [0,1,oneBits.toNat,2]++vec d++[oneBits.toNat]
  | .prior (.terminated) => [1,0,0,0,0,0,0,0]
  | .prior (.scatter d weight) =>
    let k := match p with | .prior p => priorKind p w | .matched _ => 0
    [0,0,0,k]++vec d++[weight.toNat]
private def row (ax ay eta : Bits) (view half : BitVec3) : IO Unit := do
  let old := prepareAnisotropicLocalEvent ax ay eta view half
  let prior := match old with | none => 0 | some (.scatter _) => 1 | some (.null _) => 2
  let indexed := prepareAnisotropicLocalIndexed ax ay eta view half
  let selected := match indexed with | none => 0 | some (.prior _) => 1 | some (.matched _) => 2
  let events := match indexed with
    | none => []
    | some p => ([0,0x80000000,0xffffffff] : List UInt32).flatMap (eventRow p)
  emit ([ax.toNat,ay.toNat,eta.toNat]++vec view++vec half++[prior,selected]++events)
def main : IO Unit := do
  for (ax,ay) in ([(0,0),(0x3e800000,0x3f400000),(0x7fc00000,0x7f800000),(0xbf800000,1)] : List (Bits×Bits)) do
    for view in ([⟨0,0,oneBits⟩,⟨0,0,0xbf800000⟩,⟨oneBits,0,0⟩,⟨oneBits,0x80000000,0x80000000⟩,
      ⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0,0xbf19999a,0x3f4ccccd⟩,⟨oneBits,0,0x33800000⟩] : List BitVec3) do
      for half in ([⟨0,0,oneBits⟩,⟨0x7fc00000,0x7f800000,0xff800000⟩] : List BitVec3) do
        row ax ay oneBits view half
  for view in ([⟨0,0,0⟩,⟨0x7fc00000,0,oneBits⟩,⟨0,0,0x7f800000⟩,⟨0x7f7fffff,0,oneBits⟩,⟨0,0,0x3f900000⟩] : List BitVec3) do
    row 0 0 oneBits view ⟨0x7fc00000,0,0⟩
  for eta in ([0x3f000000,0x40000000,0x3f7fffff,0x3f800001] : List Bits) do
    for view in ([⟨0,0,oneBits⟩,⟨0x3f19999a,0,0x3f4ccccd⟩] : List BitVec3) do
      for half in ([⟨0,0,oneBits⟩,⟨0x3f4ccccd,0,0x3f19999a⟩] : List BitVec3) do
        row 0x3e800000 0x3f400000 eta view half
  for eta in ([0x3f7fffff,0x3f800001] : List Bits) do
    row 0 0 eta ⟨0,0,oneBits⟩ ⟨0x7fc00000,0,0⟩
