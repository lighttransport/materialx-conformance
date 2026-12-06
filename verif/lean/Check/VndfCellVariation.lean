import MtlxSpec.VndfCellVariation
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut cells := 0
  let mut checks := 0
  let mut maxTube : Rat := 0
  for (ax,ay) in ([(0x3f800000,0x3f800000),(0x3e800000,0x3f400000)] : List (Bits × Bits)) do
    for view in ([⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩] : List BitVec3) do
      for i0 in [2097152,6291456,10485760,14680064] do
        let i1 := i0+16
        let j0 := 8388608
        let j1 := j0+16
        let some c := certifyDirectionCell2D ax ay view i0 i1 j0 j1 | throw (IO.userError "variation cell rejected")
        let du : Rat := ((i1-i0:Nat):Rat)/16777216
        let dv : Rat := ((j1-j0:Nat):Rat)/16777216
        let G := 6*capCellVariationQ du dv c.cap.radialMargin/(1-(j1:Rat)/16777216)
        let tube := 2*c.error+G
        let anchor := verifiedVndfHalfF32 ax ay view (uniform24Bits i0) (uniform24Bits j0)
        for i in [i0,(i0+i1)/2,i1] do
          for j in [j0,(j0+j1)/2,j1] do
            let actual := verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)
            for k in List.range 3 do
              unless |value (vecComponent actual k)-value (vecComponent anchor k)|≤tube do
                throw (IO.userError "finite cell variation escaped anchor tube")
            checks := checks+1
        IO.println s!"W {ax} {ay} {view.x} {view.y} {view.z} {i0} {i1} {j0} {j1} {c.cap.radialMargin.num} {c.cap.radialMargin.den} {G.num} {G.den} {c.error.num} {c.error.den}"
        maxTube := max maxTube tube
        cells := cells+1
  unless cells==16 && checks==144 do throw (IO.userError "insufficient cell variation coverage")
  IO.println s!"PASS: VNDF variation cells={cells}, finite sample checks={checks}, max tube={maxTube}"
