import MtlxSpec.VndfNormalizeAccuracy
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let axes : List (Bits × Bits) := [(0x3f800000,0x3f800000),(0x3e800000,0x3f400000),
    (0x38d1b717,0x38d1b717),(0x322bcc77,0x322bcc77)]
  let views : List BitVec3 := [⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
    ⟨0x3eb851ec,0x3ef5c28f,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩]
  let mut accepted := 0
  let mut oblique := 0
  let mut rejected := 0
  let mut capChecks := 0
  let mut rawChecks := 0
  let mut positiveLengths := 0
  let mut halfChecks := 0
  for (ax,ay) in axes do
    for view in views do
      match certifyStretchedView ax ay view with
      | none => rejected := rejected+1
      | some _ =>
        accepted := accepted+1
        if view.x != 0 then oblique := oblique+1
        let raw := stretchedViewRawExpr.f32 (stretchedViewInput ax ay view)
        unless guardedNormalizeF32 raw == stretchedViewF32 ax ay view do
          throw (IO.userError "guarded normalization schedule mismatch")
        for (i,j) in ([(0,0),(8388608,0),(0,1),(8388608,8388608),(16777215,16777215),(1,16777214)] : List (Nat × Nat)) do
          let cap := capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j)
          unless exponent cap.x<255 && exponent cap.y<255 && exponent cap.z<255 do
            throw (IO.userError "composed cap produced nonfinite coordinate")
          capChecks := capChecks+1
          let raw := rawViewCapF32 ax ay (stretchedViewF32 ax ay view) cap
          unless exponent raw.x<255 && exponent raw.y<255 && exponent raw.z<255 do
            throw (IO.userError "raw stretch-back produced nonfinite coordinate")
          rawChecks := rawChecks+1
          if exponent raw.lengthF32<255 && value raw.lengthF32>0 then
            positiveLengths := positiveLengths+1
          let half := verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)
          unless exponent half.x<255 && exponent half.y<255 && exponent half.z<255 do
            throw (IO.userError "final normalization produced nonfinite coordinate")
          let n2 := value half.x*value half.x+value half.y*value half.y+value half.z*value half.z
          unless -(1:Rat)/32768<=n2-1 && n2-1<=1/32768 do
            throw (IO.userError "final half-vector norm exceeds diagnostic band")
          halfChecks := halfChecks+1
  for view in [⟨0,0,0⟩,⟨0,0,0xbf800000⟩,⟨0x7fc00000,0,0x3f800000⟩] do
    unless (certifyStretchedView 0x3f800000 0x3f800000 view).isNone do
      throw (IO.userError "invalid view accepted")
  for ax in [0,0xbf800000,0x7f800000,0x7fc00000] do
    unless (certifyStretchedView ax 0x3f800000 ⟨0,0,0x3f800000⟩).isNone do
      throw (IO.userError "invalid roughness accepted")
  IO.println s!"stretched-view: accepted={accepted} oblique={oblique} unresolved={rejected} invalid-rejected=7 cap-checks={capChecks} raw-checks={rawChecks} positive-lengths={positiveLengths} half-checks={halfChecks}"
  unless accepted >= 8 && oblique >= 4 do
    throw (IO.userError "insufficient nontrivial certificate acceptance")
