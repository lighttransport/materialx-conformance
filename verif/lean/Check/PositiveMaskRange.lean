import MtlxSpec.IdealHalfResponse
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut checks := 0
  for view in ([⟨0,0,oneBits⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
    for x in ([0x3f4ccccd,0xbf4ccccd] : List Bits) do
      for y in ([0,0x3ecccccd] : List Bits) do
        let values : Array Bits := #[0x3e800000,0x3f400000,0x3f000000,0x3f4ccccd,
          view.x,view.y,view.z,x,y,0,0,0,oneBits]
        let crossing : Enclosure := ⟨0xbe800000,0x3d4ccccd⟩
        let box := fun i => if i%13=9 then crossing else (⟨values[i%13]!,values[i%13]!⟩ : Enclosure)
        let old := idealBaseMaskRange 7 box
        let out := idealMaskRange 7 box
        unless value old.lower≤value out.lower ∧ value out.upper<value old.upper do
          throw (IO.userError "positive-part horizon mask did not retain and strictly tighten baseline")
        let some jointOld := idealBaseResponseRange box | throw (IO.userError "baseline response rejected")
        let some joint := idealResponseRange box | throw (IO.userError "refined response lost baseline acceptance")
        unless value jointOld.lower≤value joint.lower ∧ value joint.upper<value jointOld.upper do
          throw (IO.userError "affine response failed to use tighter horizon mask")
        IO.println s!"H {view.x} {view.y} {view.z} {x} {y} {crossing.lower} {crossing.upper} {out.lower} {out.upper} {joint.lower} {joint.upper}"
        checks := checks+1
  let invalid := fun _ => (⟨0xbf800000,oneBits⟩ : Enclosure)
  let old := idealBaseMaskRange 7 invalid
  let out := idealMaskRange 7 invalid
  unless (idealPositiveMaskRange 7 invalid).isNone ∧ out.lower=old.lower ∧ out.upper=old.upper do
    throw (IO.userError "failed positive-part producer did not keep baseline exactly")
  IO.println s!"PASS: positive-part horizon masks and complete responses strictly improve={checks}/12; exact rejected-producer fallback=1"
