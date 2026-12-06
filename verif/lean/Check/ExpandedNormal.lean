import MtlxSpec.NormalExpandedPartition
open MtlxSpec.Certified MtlxSpec.Binary32

private def row (alpha eta : Bits) (d i halo : Nat) : IO Unit := do
  let a := dyadicBits i d
  let b := dyadicBits (i+1) d
  let lo := UInt32.ofNat (a.toNat-halo)
  let hi := UInt32.ofNat (min oneBits.toNat (b.toNat+halo))
  let c : ExpandedNormalCell := ⟨b,lo,hi⟩
  if ¬c.Valid a then throw (IO.userError "invalid generated expanded cell")
  let out := expandedFixedCell alpha eta a c
  let fallback := if (normalJointDensityExpr.programRange (normalCellBox alpha eta lo hi)).isNone then 1 else 0
  IO.println s!"{alpha.toNat} {eta.toNat} {d} {i} {lo.toNat} {hi.toNat} {out.lower} {out.upper} {fallback}"

def main : IO UInt32 := do
  for alpha in ([0x3e800000,0x3f000000,0x3f800000] : List Bits) do
    for eta in ([0x3f000000,0x3fc00000,0x40000000] : List Bits) do
      for d in [3,8,15,23] do
        for i in [0,1,2^(d-1),2^d-2,2^d-1] do
          for halo in [0,1,8,512] do row alpha eta d i halo
  return 0
