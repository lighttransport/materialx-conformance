import MtlxSpec.NormalizeJetBounds
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  for (index,xl,xh,yl,yh,zl,zh) in ([(0,1,2,1/4,1/2,1/2,3/2),
      (1,1,2,1/4,1/2,-3/2,-1/2),(2,1,2,1/4,1/2,-1/2,1/2),
      (3,1,2,1/4,1/2,1/1000,1/100),(4,-1,1,-1,1,1/2,3/2)] :
      List (Nat × Rat × Rat × Rat × Rat × Rat × Rat)) do
    let some xb := rationalRealBand ((xl+xh)/2) ((xh-xl)/2) | throw (IO.userError "X band")
    let some yb := rationalRealBand ((yl+yh)/2) ((yh-yl)/2) | throw (IO.userError "Y band")
    let some zb := rationalRealBand ((zl+zh)/2) ((zh-zl)/2) | throw (IO.userError "Z band")
    let inputs := ![SecondJetBox.parameter xb,SecondJetBox.parameter yb,SecondJetBox.identity zb]
    let some out := certifyNormalizeJets inputs | throw (IO.userError "normalization rejected")
    let some root := secondJetSqrtBounds out.normSquared | throw (IO.userError "sqrt rejected")
    let some inverse := secondJetInvBounds root | throw (IO.userError "inverse rejected")
    let some original := secondJetMulBounds (inputs 2) inverse | throw (IO.userError "component rejected")
    let refined := out.components 2
    unless refined.first.lower=original.first.lower ∧ refined.first.upper=original.first.upper ∧
        refined.second.lower=original.second.lower ∧ refined.second.upper=original.second.upper do
      throw (IO.userError "value refinement changed derivative fields")
    unless value original.value.lower≤value refined.value.lower ∧ value refined.value.upper≤value original.value.upper do
      throw (IO.userError "value refinement widened the interval")
    if index=0 then
      unless value refined.value.upper<value original.value.upper ∧ value original.value.lower<value refined.value.lower do throw (IO.userError "dependency refinement ineffective")
    if index=1 then
      unless refined.value.lower=original.value.lower ∧ refined.value.upper=original.value.upper do
        throw (IO.userError "negative sign changed the positive-only jet interval")
    if index=2 then
      unless refined.value.lower=original.value.lower ∧ value refined.value.upper<value original.value.upper do
        throw (IO.userError "crossing upper refinement failed or changed unsupported lower bound")
    IO.println s!"N {index} {xb.lower} {xb.upper} {yb.lower} {yb.upper} {zb.lower} {zb.upper} {refined.value.lower} {refined.value.upper} {refined.first.lower} {refined.first.upper} {refined.second.lower} {refined.second.upper}"
  IO.println "PASS: positive normalized value cases=5, derivative retention, strict improvement, negative fallback, strict crossing upper improvement"
