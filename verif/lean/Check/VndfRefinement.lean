import MtlxSpec.VndfHalfBox
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let cases : List (Bits × Bits × Bits × BitVec3) := [
    (0x3f800000,0x3f800000,0x3f000000,⟨0,0,0x3f800000⟩),
    (0x3f800000,0x3f800000,0x3fc00000,⟨0x3f19999a,0,0x3f4ccccd⟩),
    (0x3e800000,0x3f400000,0x3fc00000,⟨0,0,0x3f800000⟩),
    (0x3e800000,0x3f400000,0x3fc00000,⟨0x3f19999a,0,0x3f4ccccd⟩)]
  for ((ax,ay,eta,view),caseId) in cases.zipIdx do
    let i0 := 2097152
    let j0 := 4194304
    let half := verifiedVndfHalfF32 ax ay view (uniform24Bits i0) (uniform24Bits j0)
    let values := halfCellFiniteScalars ax ay eta view half
    let packed := Array.ofFn values
    let point : AnisotropicResponseBox := fun i => ⟨packed[i.val]!,packed[i.val]!⟩
    let some p := certifyAnisotropicResponseCell point | throw (IO.userError "singleton prepared response rejected")
    for width in [16,4,0] do
      let some c := certifyVndfResponseCell ax ay eta view i0 (i0+width) j0 (j0+width) |
        throw (IO.userError "refinement cell rejected")
      let F := c.half.direction.error
      let G := vndfCellVariationQ c.half.direction i0 (i0+width) j0 (j0+width)
      let R := vndfCellTubeRadiusQ c.half.direction i0 (i0+width) j0 (j0+width)
      let W := enclosureWidthQ c.response.response.joint
      let P := enclosureWidthQ p.joint
      IO.println s!"D {caseId} {width} {F.num} {F.den} {G.num} {G.den} {R.num} {R.den} {W.num} {W.den} {P.num} {P.den}"
