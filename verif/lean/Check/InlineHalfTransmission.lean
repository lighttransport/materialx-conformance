import MtlxSpec.InlineHalfTransmission
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut accepted := 0
  let mut rejected := 0
  for (ax,ay) in ([(oneBits,oneBits),(0x3e800000,0x3f400000)] : List (Bits × Bits)) do
    for view in ([⟨0,0,oneBits⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
      for eta in ([0x3f000000,0x3fc00000] : List Bits) do
        let a : Rat := 1/8
        let b := a+1/256
        let j0 := 4194304
        let j1 := 4259839
        for k in List.range 3 do
          let out := certifyHalfTransmissionJets ax ay eta view a b j0 j1 ⟨k%3,by omega⟩
          match out with
          | none =>
            unless view.x=0x3f7eb77f ∧ eta=0x3fc00000 ∧ ax=0x3e800000 do
              throw (IO.userError "regular actual transmission rejected")
            rejected := rejected+1
          | some out =>
            for axis in [0,1] do
              let b := if axis=0 then out.component.azimuth.box else out.component.height.box
              IO.println s!"T {axis} {k} {ax} {ay} {eta} {view.x} {view.y} {view.z} {b.value.lower} {b.value.upper} {b.first.lower} {b.first.upper} {b.second.lower} {b.second.upper}"
            accepted := accepted+1
  for eta in ([0,oneBits,0x7f800000] : List Bits) do
    unless (certifyHalfTransmissionJets oneBits oneBits eta ⟨0,0,oneBits⟩ (1/8) (1/4) 4194304 4259839 0).isNone do
      throw (IO.userError "invalid/delta eta accepted")
    rejected := rejected+1
  unless (certifyHalfTransmissionJets oneBits oneBits 0x3fc00000 ⟨0,0,oneBits⟩ (1/8) (1/8+1/256) 12582912 12648447 0).isNone do
    throw (IO.userError "TIR cell accepted")
  rejected := rejected+1
  IO.println s!"PASS: actual transmission component cases={accepted}, pure-axis boxes={accepted*2}, domain rejections={rejected}"
