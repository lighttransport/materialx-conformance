import MtlxSpec.CheckedReflectionRoundoff
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let views : List BitVec3 := [⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩]
  let halves : List BitVec3 := [⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
    ⟨0xbf19999a,0,0x3f4ccccd⟩,⟨0,0x3f800000,0⟩,⟨0x3f800000,0,0⟩,⟨0x80000000,0,0x3f800000⟩]
  let mut count := 0
  let mut maxError : Rat := 0
  for view in views do
    for half in halves do
      let some c := certifyReflectionRoundoff half view | throw (IO.userError "finite reflection rejected")
      let r := reflectedF32 half view
      let d := value view.x*value half.x+value view.y*value half.y+value view.z*value half.z
      for k in List.range 3 do
        let ideal := 2*d*value (vecComponent half k)-value (vecComponent view k)
        unless |value (vecComponent r k)-ideal|≤c.error do
          throw (IO.userError "rounded reflection exceeds certified error")
      unless 0≤c.error && c.error≤1/65536 do throw (IO.userError "unusable reflection error")
      maxError := max maxError c.error
      count := count+1
  for half in ([⟨0x7fc00000,0,0⟩,⟨0x7f800000,0,0⟩,
      ⟨0x7f7fffff,0x7f7fffff,0x7f7fffff⟩] : List BitVec3) do
    unless (certifyReflectionRoundoff half ⟨0x3f800000,0x3f800000,0x3f800000⟩).isNone do
      throw (IO.userError "nonfinite/overflowing reflection accepted")
  IO.println s!"PASS: reflection roundoff accepted={count}, rejected=3, max certified error={maxError}"
