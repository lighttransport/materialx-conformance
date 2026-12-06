import MtlxSpec.HalfGeometryJetBounds
open MtlxSpec.Certified MtlxSpec.Binary32

def emit (kind : String) (axis k : Nat) (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) (out : SecondJetBox) : IO Unit :=
  IO.println s!"{kind} {axis} {k} {ax} {ay} {view.x} {view.y} {view.z} {a.num} {a.den} {b.num} {b.den} {j0} {j1} {out.value.lower} {out.value.upper} {out.first.lower} {out.first.upper} {out.second.lower} {out.second.upper}"

def main : IO Unit := do
  let mut cells := 0
  let mut improved := 0
  let mut secondImproved := 0
  let mut normImproved := 0
  for (ax,ay) in ([(0x3f800000,0x3f800000),(0x3e800000,0x3f400000)] : List (Bits × Bits)) do
    for view in ([⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
        ⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
      for phase in [1,5] do
        for height in [16,48] do
          let a : Rat := phase/8
          let b := a+1/64
          let j0 := height*262144
          let j1 := (height+1)*262144-1
          let some out := certifyHalfGeometryJets ax ay view a b j0 j1 |
            throw (IO.userError "actual half geometry jets rejected")
          let some base := certifyBaseHalfGeometryJets ax ay view a b j0 j1 |
            throw (IO.userError "base geometry missing")
          let normRefined := refineCorrelatedGeometryNorm ax ay base
          for axis in [0,1] do
            let oldNorm := if axis=0 then base.azimuth.normSquared else base.height.normSquared
            let newNorm := if axis=0 then out.azimuth.normSquared else out.height.normSquared
            unless value oldNorm.value.lower≤value newNorm.value.lower ∧ value newNorm.value.upper≤value oldNorm.value.upper ∧
                value oldNorm.first.lower≤value newNorm.first.lower ∧ value newNorm.first.upper≤value oldNorm.first.upper ∧
                value oldNorm.second.lower≤value newNorm.second.lower ∧ value newNorm.second.upper≤value oldNorm.second.upper do
              throw (IO.userError "correlated norm metadata widened")
            if max |value newNorm.second.lower| |value newNorm.second.upper| <
                max |value oldNorm.second.lower| |value oldNorm.second.upper| then normImproved := normImproved+1
            emit "Q" axis 0 ax ay view a b j0 j1 newNorm
            for k in List.finRange 3 do
              let old := if axis=0 then base.azimuth.components k else base.height.components k
              let refined := if axis=0 then out.azimuth.components k else out.height.components k
              let normOnly := if axis=0 then normRefined.azimuth.components k else normRefined.height.components k
              unless value old.value.lower≤value refined.value.lower ∧ value refined.value.upper≤value old.value.upper ∧
                  value old.first.lower≤value refined.first.lower ∧ value refined.first.upper≤value old.first.upper ∧
                  value old.second.lower≤value refined.second.lower ∧ value refined.second.upper≤value old.second.upper do
                throw (IO.userError "correlated normalization widened a jet field")
              unless normOnly.first.lower=refined.first.lower ∧ normOnly.first.upper=refined.first.upper ∧
                  normOnly.second.lower=refined.second.lower ∧ normOnly.second.upper=refined.second.upper do
                throw (IO.userError "value-only stage changed derivative intervals")
              if max |value refined.second.lower| |value refined.second.upper| <
                  max |value old.second.lower| |value old.second.upper| then secondImproved := secondImproved+1
              if value old.value.lower<value refined.value.lower ∨ value refined.value.upper<value old.value.upper then
                improved := improved+1
          for k in List.range 3 do
            emit "H" 0 k ax ay view a b j0 j1 (out.azimuth.components ⟨k%3,by omega⟩)
            emit "H" 1 k ax ay view a b j0 j1 (out.height.components ⟨k%3,by omega⟩)
          cells := cells+1
  unless normImproved>0 ∧ secondImproved>0 do throw (IO.userError "correlated norm derivatives never improve")
  IO.println s!"PASS: correlated norm second improvements={normImproved}/48, component second improvements={secondImproved}/144"
  unless improved>0 do throw (IO.userError "physical values never tighten jet inputs")
  IO.println s!"PASS: strict physical jet value improvements={improved}, value-only derivative retention, base jet subset checks"
  let zero := SecondJetBox.constant 0
  unless (certifyNormalizeJets ![zero,zero,zero]).isNone do throw (IO.userError "zero normalization accepted")
  let some crossing := rationalRealBand 0 1 | throw (IO.userError "crossing input")
  let input := SecondJetBox.identity crossing
  unless (certifyNormalizeJets ![input,input,input]).isNone do throw (IO.userError "uncertain zero normalization accepted")
  unless (certifyHalfGeometryJets 0x3f800000 0x3f800000 ⟨0,0,0x3f800000⟩ 0 (1/8) 0 1).isNone do
    throw (IO.userError "pole derivative accepted")
  unless (certifyHalfGeometryJets 0 0x3f800000 ⟨0,0,0x3f800000⟩ 0 (1/8) 4194304 4456447).isNone do
    throw (IO.userError "invalid axes accepted")
  IO.println s!"PASS: actual half geometry derivative cells={cells}, pure-axis boxes={cells*6}, singular/pole/invalid rejections=4"
