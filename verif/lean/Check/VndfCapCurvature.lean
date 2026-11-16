import MtlxSpec.VndfCapCurvature
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut count := 0
  for s in ([(0:Rat),1/10,1/2,1] : List Rat) do
    for cell in [1,8,16,32,48,62] do
      let j0 := cell*262144
      let j1 := (cell+1)*262144-1
      let some cert := certifyCapCell s s j0 j1 | throw (IO.userError "cap margin rejected")
      unless checkCapCell s s j0 j1 cert.heightBound cert.radialMargin do
        throw (IO.userError "returned cap margin invalid")
      let bound := capCurvatureBoundQ cert.radialMargin
      unless 0<bound do throw (IO.userError "nonpositive curvature bound")
      IO.println s!"C {s.num} {s.den} {j0} {j1} {cert.radialMargin.num} {cert.radialMargin.den} {bound.num} {bound.den}"
      count := count+1
  unless (certifyCapCell 1 1 0 1).isNone do throw (IO.userError "pole margin unexpectedly certified")
  IO.println s!"PASS: actual cap curvature bands={count}, pole margin rejected=1"
