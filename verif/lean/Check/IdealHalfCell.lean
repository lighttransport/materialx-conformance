import MtlxSpec.IdealHalfCell
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut accepted := 0
  let mut rejected := 0
  let mut oblique := 0
  let mut pointNarrow := 0
  let mut maxHalf : Rat := 0
  let mut maxJoint : Rat := 0
  for (ax,ay) in ([(0x3f800000,0x3f800000),(0x3e800000,0x3f400000)] : List (Bits × Bits)) do
    for view in ([⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩] : List BitVec3) do
      for i0 in [2097152,10485760] do
        for eta in ([0x3f000000,0x3fc00000] : List Bits) do
          for span in [0,16] do
            let i1 := i0+span
            let j0 := 4194304
            let j1 := j0+span
            match certifyIdealVndfResponseCell ax ay eta view (i0/16777216) (i1/16777216) (j0/16777216) (j1/16777216) with
            | none => rejected := rejected+1
            | some out =>
              accepted := accepted+1
              if view.x != 0 then oblique := oblique+1
              let b := idealHalfCellBox out.half.half
              for k in List.range 3 do
                maxHalf := max maxHalf (enclosureWidthQ (b ⟨k%3,by omega⟩))
              let jw := enclosureWidthQ out.response.response.joint
              maxJoint := max maxJoint jw
              if span==0 && jw≤1/5000 then pointNarrow := pointNarrow+1
              IO.println s!"A {ax} {ay} {eta} {view.x} {view.y} {view.z} {i0} {i1} {j0} {j1} {(b 0).lower} {(b 0).upper} {(b 1).lower} {(b 1).upper} {(b 2).lower} {(b 2).upper} {out.response.response.joint.lower} {out.response.response.joint.upper}"
  unless accepted≥24 && oblique≥8 do throw (IO.userError "insufficient ideal response cells")
  unless maxHalf≤1/65536 do throw (IO.userError "ideal half box too wide")
  unless maxJoint≤1/5000 do throw (IO.userError "ideal joint response width exceeds 2e-4")
  for (a,b,c,d) in ([(1,0,1/4,1/4),(0,2,1/4,1/4),(0,0,-1,0)] : List (Rat × Rat × Rat × Rat)) do
    unless (certifyIdealVndfHalfCell 0x3f800000 0x3f800000 ⟨0,0,0x3f800000⟩ a b c d).isNone do
      throw (IO.userError "invalid ideal half cell accepted")
  IO.println s!"PASS: ideal response cells={accepted}, rejected={rejected}, oblique={oblique}, point joint width<=2e-4 count={pointNarrow}, max half width={maxHalf}, max joint width={maxJoint}, invalid=3"
