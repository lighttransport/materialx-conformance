import MtlxSpec.VndfAdaptive
open MtlxSpec.Certified MtlxSpec.Binary32

def linearLeaf (a b c d : Rat) : Option IntegralBounds := some ⟨(a+c)/2,(b+d)/2⟩

def main : IO Unit := do
  for den in [1,2,4,8] do
    let target : Rat := 1/den
    let tree := adaptiveUvTree linearLeaf target 8 0 1 0 1
    let some out := checkUvPartition linearLeaf tree 0 1 0 1 |
      throw (IO.userError "adaptive linear tree rejected")
    unless tree.leafCount==den*den && out.integral.lower≤1/2 && (1:Rat)/2≤out.integral.upper do
      throw (IO.userError "adaptive linear stopping/coverage failed")
    IO.println s!"P {den} {tree.leafCount} {out.integral.lower.num} {out.integral.lower.den} {out.integral.upper.num} {out.integral.upper.den}"
  for (fuel,view,id) in ([(0,⟨0,0,0x3f800000⟩,0),(4,⟨0,0,0x3f800000⟩,1),
      (6,⟨0,0,0x3f800000⟩,2),(4,⟨0x3f19999a,0,0x3f4ccccd⟩,3)] : List (Nat × BitVec3 × Nat)) do
    let some out := certifyAdaptiveIdealVndf 0x3e800000 0x3f400000 0x3f000000 view (1/5000) fuel 0 1 0 1 |
      throw (IO.userError "adaptive whole-square result missing")
    unless 0≤out.bounds.integral.lower && out.bounds.integral.lower≤out.bounds.integral.upper && out.bounds.integral.upper≤1 do
      throw (IO.userError "adaptive integral outside unit budget")
    if fuel==0 && out.targetMet then throw (IO.userError "depth limit falsely accepted target")
    IO.println s!"A {id} {fuel} {out.tree.leafCount} {out.bounds.integral.lower.num} {out.bounds.integral.lower.den} {out.bounds.integral.upper.num} {out.bounds.integral.upper.den} {out.targetMet}"
  let a : Rat := 1/8
  let b := a+16/16777216
  let c : Rat := 1/4
  let d := c+16/16777216
  let some small := certifyAdaptiveIdealVndf 0x3f800000 0x3f800000 0x3f000000
      ⟨0,0,0x3f800000⟩ (1/5000) 4 a b c d |
      throw (IO.userError "narrow adaptive cell missing")
  unless small.tree.leafCount==1 && small.targetMet do throw (IO.userError "narrow stopping failed")
  IO.println "PASS: adaptive polynomial cases=4, full-square cases=4, local narrow stop=1"
