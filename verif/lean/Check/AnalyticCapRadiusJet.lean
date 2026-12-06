import MtlxSpec.CapRadiusJetBounds
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  for (sl,sh) in ([(1,1),(1/2,1/2),(1/2,5000001/10000000)] : List (Rat × Rat)) do
    for j0 in ([4194304,8388608,12582912] : List Nat) do
      for n in ([16,256,4096] : List Nat) do
        let j1 := j0+16777216/n
        let some analytic := analyticCapRadiusJetBox sl sh j0 j1 | throw (IO.userError "analytic radius box rejected")
        let some cap := certifyCapRadiusJet sl sh j0 j1 | throw (IO.userError "refined radius factory rejected")
        let some old := capRadiusJetBox cap.margin.radialMargin | throw (IO.userError "baseline rejected")
        for (tight,baseline) in [(cap.box.value,old.value),(cap.box.first,old.first),(cap.box.second,old.second)] do
          unless value baseline.lower≤value tight.lower ∧ value tight.upper≤value baseline.upper do
            throw (IO.userError "refinement widened baseline")
        unless value cap.box.first.upper-value cap.box.first.lower≤value analytic.first.upper-value analytic.first.lower do
          throw (IO.userError "analytic derivative refinement discarded")
        let b := cap.box
        IO.println s!"K {sl.num} {sl.den} {sh.num} {sh.den} {j0} {j1} {n} {b.value.lower} {b.value.upper} {b.first.lower} {b.first.upper} {b.second.lower} {b.second.upper}"
  unless (analyticCapRadiusJetBox 1 1 0 0).isNone do throw (IO.userError "singular analytic radius accepted")
  IO.println "PASS: analytic/refined actual radius boxes=27, baseline intersections and singular rejection"
