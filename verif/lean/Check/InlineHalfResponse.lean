import MtlxSpec.InlineHalfResponse
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut strictViews : List Bits := []
  let mut improvements := 0
  let mut rawSelections := 0
  let mut rawImprovements := 0
  let mut correlatedSelections := 0
  let mut correlatedImprovements := 0
  let mut nonunitStrict := false
  for view in ([⟨0,0,oneBits⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩,⟨0x3f19999a,0,0x3f666666⟩] : List BitVec3) do
    for (n,phase) in ([(256,1),(1024,1),(256,5),(1024,5)] : List (Nat × Nat)) do
      let a : Rat := phase/8
      let b : Rat := a+1/(n:Rat)
      let j0 := 4194304
      let j1 := j0+16777216/n-1
      let some out := certifyHalfResponseJets 0x3e800000 0x3f400000 0x3f000000 view a b j0 j1 |
        throw (IO.userError "actual joint response rejected")
      let some previous := selectNormalizedHalfResponseJets 0x3e800000 0x3f400000 0x3f000000 view a b j0 j1 |
        throw (IO.userError "previous normalized response rejected")
      let du := b-a
      let dv : Rat := ((j1:Rat)-(j0:Rat))/16777216
      unless responseMidpointDominates du dv previous.response out.response do
        throw (IO.userError "normalization-free candidate widened previous value/score")
      let some uncorrelated := selectUncorrelatedHalfResponseJets 0x3e800000 0x3f400000 0x3f000000 view a b j0 j1 |
        throw (IO.userError "previous uncorrelated response rejected")
      unless responseMidpointDominates du dv uncorrelated.response out.response do
        throw (IO.userError "correlated candidate widened previous value/score")
      if out.form≠.reference ∧ out.form≠.difference then rawSelections := rawSelections+1
      if out.form=.correlatedReference ∨ out.form=.correlatedDifference then correlatedSelections := correlatedSelections+1
      if responseMidpointScore du dv out.response<responseMidpointScore du dv uncorrelated.response then
        correlatedImprovements := correlatedImprovements+1
        if view.z=0x3f666666 then nonunitStrict := true
      if responseMidpointScore du dv out.response<responseMidpointScore du dv previous.response then
        rawImprovements := rawImprovements+1
      let some base := certifyBaseHalfGeometryJets 0x3e800000 0x3f400000 view a b j0 j1 |
        throw (IO.userError "base geometry rejected")
      let expr := inlineHalfResponseFor out.form 0x3e800000 0x3f400000 0x3f000000 view
      let mut strict := false
      for axis in [0,1] do
        let b := if axis=0 then out.response.azimuth.box else out.response.height.box
        let geometry := if axis=0 then base.azimuth.components else base.height.components
        let some old := certifyExpressionJetsMemo (halfExpressionJetBoxEnv geometry view) expr |
          throw (IO.userError "base response compilation rejected")
        unless responseJetMagnitude b≤responseJetMagnitude old.box ∧
            value old.box.value.lower≤value b.value.lower ∧ value b.value.upper≤value old.box.value.upper do
          throw (IO.userError "physical inputs widened response values or curvature")
        if responseJetMagnitude b<responseJetMagnitude old.box then strict := true
        IO.println s!"R {axis} {view.x} {view.y} {view.z} {n} {phase} {b.value.lower} {b.value.upper} {b.first.lower} {b.first.upper} {b.second.lower} {b.second.upper}"
      if strict then
        improvements := improvements+1
        strictViews := view.x::strictViews
  unless strictViews.contains 0 ∧ strictViews.contains 0x3f19999a ∧ strictViews.contains 0x3f7eb77f do
    throw (IO.userError "response curvature refinement lost a tested view family")
  IO.println s!"PASS: strict actual response curvature improvements={improvements}/16 across all four view cases"
  unless rawSelections>0 ∧ rawImprovements>0 do
    throw (IO.userError "normalization-free response never selected with a strict score improvement")
  IO.println s!"PASS: normalization-free selected={rawSelections}/16, strict previous-score improvements={rawImprovements}/16"
  unless correlatedSelections>0 ∧ correlatedImprovements>0 ∧ nonunitStrict do
    throw (IO.userError "correlated outgoing roots never selected with a strict score improvement")
  IO.println s!"PASS: correlated outgoing selected={correlatedSelections}/16, strict uncorrelated-score improvements={correlatedImprovements}/16"
  for eta in ([0,oneBits,0x7f800000] : List Bits) do
    unless (certifyHalfResponseJets oneBits oneBits eta ⟨0,0,oneBits⟩ (1/8) (1/4) 4194304 4259839).isNone do
      throw (IO.userError "invalid/delta joint response accepted")
  unless (certifyHalfResponseJets oneBits oneBits 0x3fc00000 ⟨0,0,oneBits⟩ (1/8) (1/8+1/256) 12582912 12648447).isNone do
    throw (IO.userError "TIR regular joint response accepted")
  IO.println "PASS: actual anisotropic joint response cells=16, pure-axis boxes=32, domain rejections=4"
