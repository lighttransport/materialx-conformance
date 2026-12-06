import MtlxSpec.PreparedResponseTubes
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut accepted := 0
  let mut checks := 0
  let mut maxWidth : Rat := 0
  for (ax,ay) in ([(0x3e800000,0x3f400000),(0x3f19999a,0x3f666666)] : List (Bits × Bits)) do
    for eta in ([0x3f000000,0x3fc00000,0x40000000] : List Bits) do
      for cosine in ([0x3f000000,0x3f666666] : List Bits) do
        let center : Fin 13 → Bits := ![ax,ay,eta,cosine,0x3f19999a,0,0x3f4ccccd,
          0x3e99999a,0x3e4ccccd,0x3f666666,0xbdcccccd,0x3e4ccccd,0x3f733333]
        let box : AnisotropicResponseBox := fun i => ⟨nextDown (center i),nextUp (center i)⟩
        let some c := certifyAnisotropicResponseCell box | throw (IO.userError "regular response box rejected")
        let width := enclosureWidthQ c.joint
        unless 0≤width && width<1/100 do throw (IO.userError "response box is unusably wide")
        maxWidth := max maxWidth width
        for mode in List.range 3 do
          let values : AnisotropicPowerScalars := fun i => if mode==0 then (box i).lower else if mode==1 then center i else (box i).upper
          let env := anisotropicPowerEnv values
          let r := value (anisotropicReflectionPowerExpr.f32 env)
          let t := value (anisotropicTransmissionPowerExpr.f32 env)
          let j := value (anisotropicJointResponseExpr.f32 env)
          unless value c.reflection.lower≤r && r≤value c.reflection.upper &&
              value c.transmission.lower≤t && t≤value c.transmission.upper &&
              value c.joint.lower≤j && j≤value c.joint.upper do
            throw (IO.userError "rounded response escaped cell")
          checks := checks+1
        let inputs := (List.range 13).flatMap fun i => [(box ⟨i%13,by omega⟩).lower,(box ⟨i%13,by omega⟩).upper]
        IO.println ("C " ++ String.intercalate " " ((inputs++[c.reflection.lower,c.reflection.upper,c.transmission.lower,c.transmission.upper,c.joint.lower,c.joint.upper]).map toString))
        accepted := accepted+1
  let center : Fin 13 → Bits := ![0x3e800000,0x3f400000,0x3f000000,0x3f666666,
    0x3f19999a,0,0x3f4ccccd,0x3e99999a,0x3e4ccccd,0x3f666666,0xbdcccccd,0x3e4ccccd,0x3f733333]
  let point : AnisotropicResponseBox := fun i => ⟨center i,center i⟩
  for bad in List.range 5 do
    let box : AnisotropicResponseBox := fun i =>
      if bad==0 && i==9 then ⟨0xbdcccccd,0x3dcccccd⟩
      else if bad==1 && i==2 then ⟨0x3f666666,0x3f8ccccd⟩
      else if bad==2 && i==0 then ⟨0,0⟩
      else if bad==3 && i==6 then ⟨0,0⟩
      else if bad==4 && i==2 then ⟨0x3fa00000,0x3fa00000⟩
      else if bad==4 && i==3 then ⟨0x3f170a3d,0x3f1c28f6⟩ else point i
    unless (certifyAnisotropicResponseCell box).isNone do throw (IO.userError "invalid/branch-crossing box accepted")
  unless accepted==12 && checks==36 do throw (IO.userError "response coverage mismatch")
  IO.println s!"PASS: anisotropic response cells={accepted}, rounded samples={checks}, rejected=5, max joint width={maxWidth}"

  let mut tubeChecks := 0
  for center in ([0,0x80000000,0x3f800000,0xbf800000] : List Bits) do
    for radius in ([(0:Rat),1/1048576,1/10,1/(2:Rat)^150] : List Rat) do
      let some b := scalarTubeBox center radius | throw (IO.userError "finite scalar tube rejected")
      if radius==0 then
        unless b.lower==center && b.upper==center do throw (IO.userError "singleton tube widened")
      for q in [value center-radius,value center,value center+radius] do
        unless value b.lower≤q && q≤value b.upper do throw (IO.userError "tube endpoint not enclosed")
        tubeChecks := tubeChecks+1
  for (center,radius) in ([(0x7fc00000,(0:Rat)),(0x3f800000,-1),(0x7f7fffff,1)] : List (Bits × Rat)) do
    unless (scalarTubeBox center radius).isNone do throw (IO.userError "invalid/overflow tube accepted")
  let mut geometric := 0
  let mut maxTubeWidth : Rat := 0
  for (ax,ay) in ([(0x3f800000,0x3f800000),(0x3e800000,0x3f400000)] : List (Bits × Bits)) do
    for eta in ([0x3f000000,0x3f400000,0x3fa00000,0x3fc00000] : List Bits) do
      let view : BitVec3 := ⟨0x3f19999a,0,0x3f4ccccd⟩
      let half : BitVec3 := ⟨0,0,0x3f800000⟩
      let reflection := reflectedF32 half view
      let transmission := transmittedF32 half view eta (snellCosineF32 half view)
      let center := anisotropicLocalScalars ax ay eta view half reflection transmission
      let radii := preparedTubeRadii (1/1048576) (1/1048576) (1/1048576)
      let some out := certifyPreparedTubeResponse center radii | throw (IO.userError "geometric prepared tube rejected")
      let c := out.response
      let width := enclosureWidthQ c.joint
      unless width<1/100 do throw (IO.userError "prepared response tube too wide")
      maxTubeWidth := max maxTubeWidth width
      let env := anisotropicPowerEnv center
      let j := value (anisotropicJointResponseExpr.f32 env)
      unless value c.joint.lower≤j && j≤value c.joint.upper do throw (IO.userError "center escaped tube response")
      let inputs := (List.range 13).flatMap fun i => [(out.box ⟨i%13,by omega⟩).lower,(out.box ⟨i%13,by omega⟩).upper]
      IO.println ("C " ++ String.intercalate " " ((inputs++[c.reflection.lower,c.reflection.upper,c.transmission.lower,c.transmission.upper,c.joint.lower,c.joint.upper]).map toString))
      geometric := geometric+1
  unless tubeChecks==48 && geometric==8 do throw (IO.userError "tube adapter coverage mismatch")
  IO.println s!"PASS: scalar tube endpoint checks={tubeChecks}, invalid-rejected=3, geometric prepared tubes={geometric}, max joint width={maxTubeWidth}"
