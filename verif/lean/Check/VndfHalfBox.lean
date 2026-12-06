import MtlxSpec.VndfHalfBox
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut accepted := 0
  let mut rejected := 0
  let mut oblique := 0
  let mut checks := 0
  let mut maxWidth : Rat := 0
  for (ax,ay) in ([(0x3f800000,0x3f800000),(0x3e800000,0x3f400000)] : List (Bits × Bits)) do
    for view in ([⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩] : List BitVec3) do
      for i0 in [2097152,10485760] do
        for eta in ([0x3f000000,0x3fc00000] : List Bits) do
          let i1 := i0+16
          let j0 := 4194304
          let j1 := j0+16
          match certifyVndfResponseCell ax ay eta view i0 i1 j0 j1 with
          | none => rejected := rejected+1
          | some c =>
            accepted := accepted+1
            if view.x != 0 then oblique := oblique+1
            maxWidth := max maxWidth (enclosureWidthQ c.response.response.joint)
            for (i,j) in ([(i0,j0),(i1,j1),((i0+i1)/2,(j0+j1)/2),(i0,j1),(i1,j0)] : List (Nat × Nat)) do
              let half := verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)
              for k in List.range 3 do
                let b := c.half.box ⟨k%3,by omega⟩
                unless value b.lower≤value (vecComponent half k) && value (vecComponent half k)≤value b.upper do
                  throw (IO.userError "finite VNDF sample escaped automatic half box")
              let values := halfCellFiniteScalars ax ay eta view half
              let packed := Array.ofFn values
              let env := fun n => packed[n%13]!
              let joint := value (anisotropicJointResponseExpr.f32 env)
              unless value c.response.response.joint.lower≤joint && joint≤value c.response.response.joint.upper do
                throw (IO.userError "finite VNDF response escaped automatic cell")
              checks := checks+1
            let b := c.half.box
            IO.println s!"A {ax} {ay} {eta} {view.x} {view.y} {view.z} {i0} {i1} {j0} {j1} {(b 0).lower} {(b 0).upper} {(b 1).lower} {(b 1).upper} {(b 2).lower} {(b 2).upper} {c.response.response.joint.lower} {c.response.response.joint.upper}"
  for (i0,i1,j0,j1) in ([(10,1,4194304,4194320),(0,16777216,4194304,4194320),
      (2097152,2097168,0,16),(2097152,2097168,16777152,16777215)] : List (Nat × Nat × Nat × Nat)) do
    unless (certifyVndfResponseCell 0x3f800000 0x3f800000 0x3f000000 ⟨0,0,0x3f800000⟩ i0 i1 j0 j1).isNone do
      throw (IO.userError "invalid/pole/tail VNDF response cell accepted")
  unless accepted≥8 && oblique≥2 && checks==5*accepted do throw (IO.userError "insufficient automatic VNDF response coverage")
  IO.println s!"PASS: automatic VNDF response accepted={accepted}, rejected={rejected}, oblique={oblique}, rounded checks={checks}, invalid/pole/tail=4, max joint width={maxWidth}"
