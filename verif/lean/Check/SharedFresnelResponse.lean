import MtlxSpec.InlineHalfResponse
open MtlxSpec.Certified MtlxSpec.Binary32

def sameJet (a b : ExpressionJetCertificate) : Bool :=
  decide (a.code=b.code ∧ a.box.value.lower=b.box.value.lower ∧ a.box.value.upper=b.box.value.upper ∧
    a.box.first.lower=b.box.first.lower ∧ a.box.first.upper=b.box.first.upper ∧
    a.box.second.lower=b.box.second.lower ∧ a.box.second.upper=b.box.second.upper)

def sameHalf (a b : Option HalfExpressionJetCertificate) : Bool :=
  match a,b with
  | none,none => true
  | some a,some b => sameJet a.azimuth b.azimuth && sameJet a.height b.height
  | _,_ => false

def compilePriorValueGeometry (geometry : HalfGeometryJetCertificate) (view : BitVec3) (expr : Expr) : Option HalfExpressionJetCertificate := do
  let u ← certifyExpressionJetsMemo (halfExpressionJetBoxEnv geometry.azimuth.components view) expr
  let v ← certifyExpressionJetsMemo (halfExpressionJetBoxEnv geometry.height.components view) expr
  some ⟨geometry,u,v⟩

def main : IO Unit := do
  let some band := rationalRealBand (1/2) (1/32) | throw (IO.userError "incidence band")
  let values : Array Bits := #[0x3e800000,0x3f400000,0x3f000000,0,0,0,oneBits,
    0x3f000000,0,oneBits,0x3f000000,0,oneBits]
  let env := fun i => if i=3 then SecondJetBox.identity band else SecondJetBox.constant (values[i%13]!)
  let pair := certifyExpressionJetsMemoPair env anisotropicJointResponseExpr anisotropicJointResponseDifferenceExpr
  let some reference := pair.1 | throw (IO.userError "prepared reference rejected")
  let some alternative := pair.2 | throw (IO.userError "prepared difference rejected")
  unless responseJetMagnitude alternative.box<responseJetMagnitude reference.box do
    throw (IO.userError "shared Fresnel curvature did not improve")
  for (label,b) in [(0,reference.box),(1,alternative.box)] do
    IO.println s!"F {label} {b.value.lower} {b.value.upper} {b.first.lower} {b.first.upper} {b.second.lower} {b.second.upper}"
  let mut selected := 0
  for view in ([⟨0,0,oneBits⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
    for n in ([256,1024] : List Nat) do
      let a : Rat := 1/8
      let b := a+1/(n:Rat)
      let j0 := 4194304
      let j1 := j0+16777216/n-1
      let e0 := inlineHalfResponseExpr 0x3e800000 0x3f400000 0x3f000000 view
      let e1 := inlineHalfDifferenceResponseExpr 0x3e800000 0x3f400000 0x3f000000 view
      let pair := certifyHalfExpressionJetsPair 0x3e800000 0x3f400000 view a b j0 j1 e0 e1
      unless sameHalf pair.1 (certifyHalfExpressionJets 0x3e800000 0x3f400000 view a b j0 j1 e0) ∧
          sameHalf pair.2 (certifyHalfExpressionJets 0x3e800000 0x3f400000 view a b j0 j1 e1) do
        throw (IO.userError "shared pair differs from standalone certificates")
      let some reference := pair.1 | throw (IO.userError "original material certificate lost")
      let some choice := chooseHalfResponseJetsWeighted (b-a) (((j1:Rat)-(j0:Rat))/16777216) pair.1 pair.2 | throw (IO.userError "candidate selection rejected")
      unless (chooseHalfResponseJets (some reference) none).isSome do throw (IO.userError "reference fallback lost")
      if choice.form=.difference then
        unless responseMidpointDominates (b-a) (((j1:Rat)-(j0:Rat))/16777216) reference choice.response do throw (IO.userError "larger midpoint error selected")
        selected := selected+1
      let some material := certifyHalfResponseJets 0x3e800000 0x3f400000 0x3f000000 view a b j0 j1 |
        throw (IO.userError "selected material certificate rejected")
      let some combined := selectHalfResponseJets 0x3e800000 0x3f400000 0x3f000000 view a b j0 j1 |
        throw (IO.userError "combined selection rejected")
      unless material.form=combined.form ∧ sameJet material.response.azimuth combined.response.azimuth ∧
          sameJet material.response.height combined.response.height do throw (IO.userError "material selection differs")
      unless responseMidpointDominates (b-a) (((j1:Rat)-(j0:Rat))/16777216) choice.response material.response do
        throw (IO.userError "raw schedule widened previous selected value/score")
      IO.println s!"SELECT {view.x} {n} {if choice.form=.difference then 1 else 0}"
  for (ax,ay,j0) in ([(oneBits,oneBits,7350000),(oneBits,oneBits,7420000),
      (0x3e800000,0x3f400000,11900000),(0x3e800000,0x3f400000,12000000)] : List (Bits × Bits × Nat)) do
    let view : BitVec3 := ⟨0,0,oneBits⟩
    let pair := certifyHalfExpressionJetsPair ax ay view (1/8) (1/8+1/4096) j0 (j0+4095)
      (inlineHalfResponseExpr ax ay 0x3fc00000 view) (inlineHalfDifferenceResponseExpr ax ay 0x3fc00000 view)
    let some reference := pair.1 | throw (IO.userError "critical reference rejected")
    let some choice := chooseHalfResponseJetsWeighted (1/4096) (4095/16777216) pair.1 pair.2 |
      throw (IO.userError "critical selection rejected")
    let some base := certifyBaseHalfGeometryJets ax ay view (1/8) (1/8+1/4096) j0 (j0+4095) |
      throw (IO.userError "prior geometry rejected")
    let prior := refineHalfGeometryValues ax ay view (1/8) (1/8+1/4096) j0 (j0+4095) base
    let some oldChoice := chooseHalfResponseJets
        (compilePriorValueGeometry prior view (inlineHalfResponseExpr ax ay 0x3fc00000 view))
        (compilePriorValueGeometry prior view (inlineHalfDifferenceResponseExpr ax ay 0x3fc00000 view)) |
      throw (IO.userError "prior selected certificate missing")
    unless responseDifferenceDominates oldChoice.response choice.response do
      throw (IO.userError "correlated response lost a previous critical bound")
    unless choice.form=.difference ∧ responseMidpointDominates (1/4096) (4095/16777216) reference choice.response do
      throw (IO.userError "critical cell failed to retain proved improvement")
    let some material := certifyHalfResponseJets ax ay 0x3fc00000 view (1/8) (1/8+1/4096) j0 (j0+4095) |
      throw (IO.userError "critical material rejected")
    unless responseMidpointDominates (1/4096) (4095/16777216) choice.response material.response ∧
        responseDifferenceDominates oldChoice.response material.response do
      throw (IO.userError "critical material lost previous value/curvature bounds")
    for axis in [0,1] do
      let ref := if axis=0 then oldChoice.response.azimuth.box else oldChoice.response.height.box
      let out := if axis=0 then material.response.azimuth.box else material.response.height.box
      IO.println s!"C {axis} {ax} {ay} {j0} {out.value.lower} {out.value.upper} {out.first.lower} {out.first.upper} {out.second.lower} {out.second.upper} {ref.second.lower} {ref.second.upper}"
    selected := selected+1
  unless selected>0 do throw (IO.userError "difference form never selected on actual material cells")
  unless (chooseHalfResponseJets none none).isNone do throw (IO.userError "missing candidates accepted")
  IO.println s!"PASS: shared Fresnel prepared curvature improvement, 6 exact paired/standalone material comparisons, actual selections={selected}, 4 near-critical cells, reference preservation"
