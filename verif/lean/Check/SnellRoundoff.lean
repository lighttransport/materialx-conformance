import MtlxSpec.CheckedSnellRoundoff
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let views : List BitVec3 := [⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩]
  let halves : List BitVec3 := [⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
    ⟨0xbf19999a,0,0x3f4ccccd⟩,⟨0,0x3f800000,0⟩,⟨0x3f4ccccd,0,0x3f19999a⟩]
  let mut accepted := 0
  let mut transmission := 0
  let mut tir := 0
  let mut uncertain := 0
  let mut maxDot : Rat := 0
  let mut maxDisc : Rat := 0
  for view in views do
    for half in halves do
      for eta in ([0x3f000000,0x3fa00000,0x3fc00000,0x40000000] : List Bits) do
        let some c := certifySnellRoundoff half view eta | throw (IO.userError "regular finite Snell input rejected")
        let d := value half.x*value view.x+value half.y*value view.y+value half.z*value view.z
        let cosine := value (snellCosineF32 half view)
        let g := 1-value eta^2*(1-cosine^2)
        let actual := value (snellDiscriminantF32 half view eta)
        let de := enclosureWidthQ c.incidence
        let ge := enclosureWidthQ c.discriminant
        unless |value (half.dotF32 view)-d|≤de && |actual-g|≤ge do
          throw (IO.userError "checked Snell roundoff violated")
        match classifySnellRoundoff c with
        | some true =>
          unless g>0 && actual>0 do throw (IO.userError "invalid transmission classification")
          transmission := transmission+1
        | some false =>
          unless g≤0 && actual≤0 do throw (IO.userError "invalid TIR classification")
          tir := tir+1
        | none => uncertain := uncertain+1
        maxDot := max maxDot de
        maxDisc := max maxDisc ge
        accepted := accepted+1
  for (half,eta) in ([
      (⟨0x7fc00000,0,0⟩,0x3fc00000),(⟨0,0,0x3f800000⟩,0x3f800000),
      (⟨0,0,0x3f800000⟩,0),(⟨0,0,0x3f800000⟩,0x7f800000),
      (⟨0x7f7fffff,0x7f7fffff,0x7f7fffff⟩,0x3fc00000)] : List (BitVec3 × Bits)) do
    unless (certifySnellRoundoff half ⟨0x3f800000,0x3f800000,0x3f800000⟩ eta).isNone do
      throw (IO.userError "invalid/delta/overflow Snell input accepted")
  let ambiguous : SnellRoundoffCertificate := ⟨⟨0,0⟩,⟨0x80000001,1⟩⟩
  unless (classifySnellRoundoff ambiguous).isNone do throw (IO.userError "ambiguous sign classified")
  unless accepted==60 && transmission>10 && tir>10 && uncertain>0 do throw (IO.userError "insufficient branch coverage")
  IO.println s!"PASS: Snell roundoff accepted={accepted}, transmission={transmission}, TIR={tir}, uncertain={uncertain}, invalid-rejected=5; max dot={maxDot}, discriminant={maxDisc}"
