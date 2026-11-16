import MtlxSpec.MaterialMidpointCell
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  for view in ([⟨0,0,oneBits⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
    for n in ([256,1024] : List Nat) do
      let a : Rat := 1/8
      let b := a+1/(n:Rat)
      let j0 : Nat := 4194304
      let j1 : Nat := j0+16777216/n-1
      let some out := certifyMaterialMidpointCell 0x3e800000 0x3f400000 0x3f000000 view a b j0 j1 |
        throw (IO.userError s!"actual material midpoint cell rejected {view.x} {n}")
      let bounds := materialMidpointCellBounds out a b j0 j1
      IO.println s!"M {view.x} {view.y} {view.z} {n} {bounds.lower.num} {bounds.lower.den} {bounds.upper.num} {bounds.upper.den}"
  for (ax,ay,j0) in ([(oneBits,oneBits,7350000),(oneBits,oneBits,7420000),
      (0x3e800000,0x3f400000,11900000),(0x3e800000,0x3f400000,12000000)] : List (Bits × Bits × Nat)) do
    let view : BitVec3 := ⟨0,0,oneBits⟩
    let a : Rat := 1/8
    let b : Rat := a+1/4096
    let j1 := j0+4095
    let some out := certifyMaterialMidpointCell ax ay 0x3fc00000 view a b j0 j1 |
      throw (IO.userError "critical midpoint rejected")
    let some previous := selectNormalizedHalfResponseJets ax ay 0x3fc00000 view a b j0 j1 |
      throw (IO.userError "previous critical response rejected")
    let previousBounds := midpointRectangleBounds out.center.response.response.joint a b (jetHeightQ j0) (jetHeightQ j1)
      (enclosureAbsBoundQ previous.response.azimuth.box.second) (enclosureAbsBoundQ previous.response.height.box.second)
    let selectedBounds := materialMidpointCellBounds out a b j0 j1
    unless previousBounds.lower≤selectedBounds.lower ∧ selectedBounds.upper≤previousBounds.upper do
      throw (IO.userError "raw schedule widened previous critical integral enclosure")
    let some reference := certifyHalfExpressionJets ax ay view a b j0 j1
        (inlineHalfResponseExpr ax ay 0x3fc00000 view) |
      throw (IO.userError "critical reference jet rejected")
    let bounds := materialMidpointCellBounds out a b j0 j1
    let old := midpointRectangleBounds out.center.response.response.joint a b (jetHeightQ j0) (jetHeightQ j1)
      (enclosureAbsBoundQ reference.azimuth.box.second) (enclosureAbsBoundQ reference.height.box.second)
    unless old.lower<bounds.lower ∧ bounds.upper<old.upper do
      throw (IO.userError "critical integral enclosure did not strictly narrow")
    IO.println s!"C {ax} {ay} {j0} {bounds.lower.num} {bounds.lower.den} {bounds.upper.num} {bounds.upper.den} {old.lower.num} {old.lower.den} {old.upper.num} {old.upper.den}"
  for (a,b,j0,j1) in ([(1/8,1/8,4194304,4259839),(1/4,1/8,4194304,4259839),
      (1/8,1/4,4194304,4194304),(1/8,1/4,0,1)] : List (Rat × Rat × Nat × Nat)) do
    unless (certifyMaterialMidpointCell oneBits oneBits 0x3f000000 ⟨0,0,oneBits⟩ a b j0 j1).isNone do
      throw (IO.userError "zero/reversed/pole rectangle accepted")
  IO.println "PASS: actual material midpoint cells=10 (4 near-critical strict improvements), zero/reversed/pole rejections=4"
