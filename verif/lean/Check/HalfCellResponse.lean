import MtlxSpec.HalfCellResponse
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut accepted := 0
  let mut checks := 0
  let mut maxWidth : Rat := 0
  let view : BitVec3 := ⟨0x3f19999a,0,0x3f4ccccd⟩
  for (ax,ay) in ([(0x3f800000,0x3f800000),(0x3e800000,0x3f400000)] : List (Bits × Bits)) do
    for half in ([⟨0,0,0x3f800000⟩,⟨0x3f666666,0,0x3edf2cf6⟩] : List BitVec3) do
      for eta in ([0x3f000000,0x3f400000,0x3fa00000,0x3fc00000] : List Bits) do
        for radius in ([(1:Rat)/1048576,1/10000] : List Rat) do
          let some x := scalarTubeBox half.x radius | throw (IO.userError "X tube missing")
          let some y := scalarTubeBox half.y radius | throw (IO.userError "Y tube missing")
          let some z := scalarTubeBox half.z radius | throw (IO.userError "Z tube missing")
          let box : HalfCellBox := ![x,y,z]
          let some c := certifyHalfResponseCell box view ax ay eta | throw (IO.userError "regular geometric response box rejected")
          let width := enclosureWidthQ c.response.joint
          unless width<1/10 do throw (IO.userError "unusable assembled response width")
          maxWidth := max maxWidth width
          for mode in List.range 9 do
            let choose := fun (b : Enclosure) (center : Bits) (k : Nat) =>
              if mode==8 then center else if mode/(2^k)%2==0 then b.lower else b.upper
            let h : BitVec3 := ⟨choose x half.x 0,choose y half.y 1,choose z half.z 2⟩
            let values := halfCellFiniteScalars ax ay eta view h
            let packed := Array.ofFn values
            let env := fun i => packed[i%13]!
            let r := value (anisotropicReflectionPowerExpr.f32 env)
            let t := value (anisotropicTransmissionPowerExpr.f32 env)
            let j := value (anisotropicJointResponseExpr.f32 env)
            unless value c.response.reflection.lower≤r && r≤value c.response.reflection.upper &&
                value c.response.transmission.lower≤t && t≤value c.response.transmission.upper &&
                value c.response.joint.lower≤j && j≤value c.response.joint.upper do
              throw (IO.userError "finite geometry-to-response escaped cell")
            checks := checks+1
          IO.println s!"P {x.lower} {x.upper} {y.lower} {y.upper} {z.lower} {z.upper} {view.x} {view.y} {view.z} {ax} {ay} {eta} {c.response.reflection.lower} {c.response.reflection.upper} {c.response.transmission.lower} {c.response.transmission.upper} {c.response.joint.lower} {c.response.joint.upper}"
          accepted := accepted+1
  let half : BitVec3 := ⟨0x3f666666,0,0x3edf2cf6⟩
  let some x := scalarTubeBox half.x (1/100) | throw (IO.userError "wide X missing")
  let some y := scalarTubeBox half.y (1/100) | throw (IO.userError "wide Y missing")
  let some z := scalarTubeBox half.z (1/100) | throw (IO.userError "wide Z missing")
  let broad : HalfCellBox := ![x,y,z]
  unless (certifyHalfTransmissionCell broad view 0x3f000000).isSome do throw (IO.userError "geometry prerequisite unexpectedly rejected")
  unless (certifyHalfResponseCell broad view 0x3f800000 0x3f800000 0x3f000000).isNone do
    throw (IO.userError "reflection-horizon crossing response accepted")
  unless (certifyHalfResponseCell broad view 0x3f800000 0x3f800000 0x3f800000).isNone do
    throw (IO.userError "delta response accepted")
  unless accepted==32 && checks==288 do throw (IO.userError "assembled response coverage mismatch")
  IO.println s!"PASS: geometric response cells={accepted}, finite response checks={checks}, horizon/delta rejected=2, max joint width={maxWidth}"
