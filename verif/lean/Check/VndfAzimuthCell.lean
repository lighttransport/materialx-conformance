import MtlxSpec.VndfDirectionCell2D
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let view : BitVec3 := ⟨0x3f19999a,0,0x3f4ccccd⟩
  let ax : Bits := 0x3f800000
  let some v := certifyStretchedView ax ax view | throw (IO.userError "view certificate missing")
  let j0 := 8388608
  let j1 := 16777152
  let some c := certifyCapCell (value v.z.lower) (value v.z.upper) j0 j1 |
    throw (IO.userError "height certificate missing")
  let Er := capCellRadialErrorQ c.radialMargin
  let mut positive := 0
  let mut improved := 0
  let mut checks := 0
  let mut bestRatio : Rat := 1
  let mut useful := 0
  let mut bestError : Rat := 1000000
  for cell in List.range 16 do
    let i0 := cell*1048576
    let i1 := (cell+1)*1048576-1
    let L := azimuthRawXMarginQ ax (value v.x.lower) Er i0 i1
    let oldError := capCellDirectionErrorQ ax ax c.radialMargin j1
    let newError := directionCellError2DQ ax ax (value v.x.lower) c.radialMargin i0 i1 j1
    unless newError>0 && newError≤oldError do throw (IO.userError "2D bound widened or nonpositive")
    bestRatio := min bestRatio (newError/oldError)
    bestError := min bestError newError
    if newError≤1/5000 then useful := useful+1
    if L>0 then positive := positive+1
    if L>capCellLengthQ j1 then improved := improved+1
    for i in [i0,(i0+i1)/2,i1] do
      for j in [j0,(j0+j1)/2,j1] do
        let raw := rawViewCapF32 ax ax (stretchedViewF32 ax ax view)
          (capPointF32 (stretchedViewF32 ax ax view).z (uniform24Bits i) (uniform24Bits j))
        unless L≤value raw.x do throw (IO.userError "raw X below cell margin")
        let q := value raw.x^2+value raw.y^2+value raw.z^2
        if L>0 && L^2>q then throw (IO.userError "raw length below cell margin")
        checks := checks+1
  unless positive≥4 && improved≥4 && checks==144 do
    throw (IO.userError "insufficient positive two-dimensional margins")
  IO.println s!"PASS: azimuth cells=16, positive={positive}, stronger-than-Z={improved}, rounded raw checks={checks}"

  for (i0,i1) in ([(0,1048575),(8388608,9437183)] : List (Nat × Nat)) do
    let some out := certifyDirectionCell2D ax ax view i0 i1 j0 j1 |
      throw (IO.userError "2D producer rejected valid rectangle")
    unless out.error==directionCellError2DQ ax ax (value out.stretched.x.lower) out.cap.radialMargin i0 i1 j1 do
      throw (IO.userError "2D producer output mismatch")
  for (i0,i1) in ([(10,1),(0,16777216)] : List (Nat × Nat)) do
    unless (certifyDirectionCell2D ax ax view i0 i1 j0 j1).isNone do
      throw (IO.userError "2D producer accepted invalid azimuth range")
  IO.println s!"2D direction producer: valid=2 invalid-rejected=2, best new/old error ratio={bestRatio}, best error={bestError}, below 1/5000={useful}/16"
