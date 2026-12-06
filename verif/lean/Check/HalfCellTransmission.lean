import MtlxSpec.HalfCellTransmission
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut accepted := 0
  let mut rejected := 0
  let mut checks := 0
  let mut maxWidth : Rat := 0
  for view in ([⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
    for half in ([⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0xbf19999a,0,0x3f4ccccd⟩] : List BitVec3) do
      for eta in ([0x3f000000,0x3f400000,0x3fa00000,0x3fc00000] : List Bits) do
        for radius in ([(1:Rat)/1048576,1/10000] : List Rat) do
          let some x := scalarTubeBox half.x radius | throw (IO.userError "half X tube missing")
          let some y := scalarTubeBox half.y radius | throw (IO.userError "half Y tube missing")
          let some z := scalarTubeBox half.z radius | throw (IO.userError "half Z tube missing")
          let box : HalfCellBox := ![x,y,z]
          match certifyHalfTransmissionCell box view eta with
          | none => rejected := rejected+1
          | some c =>
            accepted := accepted+1
            maxWidth := max maxWidth (enclosureWidthQ c.z)
            for ix in List.range 3 do
              for iy in List.range 3 do
                for iz in List.range 3 do
                  let choose := fun (b : Enclosure) (center : Bits) (mode : Nat) => if mode==0 then b.lower else if mode==1 then center else b.upper
                  let h : BitVec3 := ⟨choose x half.x ix,choose y half.y iy,choose z half.z iz⟩
                  let cosine := snellCosineF32 h view
                  let raw := transmittedRawF32 h view eta cosine
                  let r := transmittedF32 h view eta cosine
                  unless value raw.lengthF32>0 do throw (IO.userError "nonpositive rounded raw length")
                  unless value c.x.lower≤value r.x && value r.x≤value c.x.upper &&
                      value c.y.lower≤value r.y && value r.y≤value c.y.upper &&
                      value c.z.lower≤value r.z && value r.z≤value c.z.upper do
                    throw (IO.userError "rounded transmission escaped whole-half cell")
                  checks := checks+1
            IO.println s!"U {x.lower} {x.upper} {y.lower} {y.upper} {z.lower} {z.upper} {view.x} {view.y} {view.z} {eta} {c.x.lower} {c.x.upper} {c.y.lower} {c.y.upper} {c.z.lower} {c.z.upper}"
  let point : HalfCellBox := ![⟨0,0⟩,⟨0,0⟩,⟨0x3f800000,0x3f800000⟩]
  unless (certifyHalfTransmissionCell point ⟨0x3f19999a,0,0x3f4ccccd⟩ 0x3f800000).isNone do throw (IO.userError "delta eta accepted")
  unless (certifyHalfTransmissionCell point ⟨0x3f7eb77f,0,0x3dcccccd⟩ 0x40000000).isNone do throw (IO.userError "TIR cell accepted")
  let some z := scalarTubeBox 0x3f19999a (1/100) | throw (IO.userError "critical tube missing")
  let critical : HalfCellBox := ![⟨0x3f4ccccd,0x3f4ccccd⟩,⟨0,0⟩,z]
  unless (certifyHalfTransmissionCell critical ⟨0,0,0x3f800000⟩ 0x3fa00000).isNone do throw (IO.userError "critical-angle crossing accepted")
  unless accepted≥12 && rejected≥10 do throw (IO.userError "insufficient transmission half-box coverage")
  IO.println s!"PASS: whole-half transmission cells accepted={accepted}, rejected={rejected}, rounded checks={checks}, delta/TIR/critical rejected=3, max Z width={maxWidth}"
