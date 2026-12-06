import MtlxSpec.HalfCellReflection
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut accepted := 0
  let mut rejected := 0
  let mut finiteChecks := 0
  let mut realChecks := 0
  let mut maxWidth : Rat := 0
  for view in ([⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
    for half in ([⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
        ⟨0xbf19999a,0,0x3f4ccccd⟩,⟨0,0x3f19999a,0x3f4ccccd⟩] : List BitVec3) do
      for radius in ([(1:Rat)/1048576,1/10000] : List Rat) do
        let some x := scalarTubeBox half.x radius | throw (IO.userError "half X tube missing")
        let some y := scalarTubeBox half.y radius | throw (IO.userError "half Y tube missing")
        let some z := scalarTubeBox half.z radius | throw (IO.userError "half Z tube missing")
        let box : HalfCellBox := ![x,y,z]
        match certifyHalfReflectionCell box view with
        | none => rejected := rejected+1
        | some c =>
          accepted := accepted+1
          maxWidth := max maxWidth (enclosureWidthQ c.z)
          for ix in List.range 3 do
            for iy in List.range 3 do
              for iz in List.range 3 do
                let choose := fun (b : Enclosure) (center : Bits) (mode : Nat) => if mode==0 then b.lower else if mode==1 then center else b.upper
                let h : BitVec3 := ⟨choose x half.x ix,choose y half.y iy,choose z half.z iz⟩
                let dot := h.dotF32 view
                let r := reflectedF32 h view
                unless clampUnitF32 dot==dot && value c.incidence.lower≤value dot && value dot≤value c.incidence.upper do
                  throw (IO.userError "finite incidence escaped cell or clamp changed")
                unless value c.x.lower≤value r.x && value r.x≤value c.x.upper &&
                    value c.y.lower≤value r.y && value r.y≤value c.y.upper &&
                    value c.z.lower≤value r.z && value r.z≤value c.z.upper do
                  throw (IO.userError "rounded reflection escaped whole-half cell")
                finiteChecks := finiteChecks+1
          for mode in List.range 5 do
            let q : Fin 3 → Rat := fun k =>
              let b := box k
              if mode==0 then value b.lower else if mode==1 then value b.upper
              else if mode==2 then (value b.lower+value b.upper)/2
              else if mode==3 then (4*value b.lower+3*value b.upper)/7
              else if k==0 then value b.lower else value b.upper
            let d := q 0*value view.x+q 1*value view.y+q 2*value view.z
            unless value c.incidence.lower≤d && d≤value c.incidence.upper do throw (IO.userError "real incidence escaped cell")
            for k in List.range 3 do
              let r := 2*d*q ⟨k%3,by omega⟩-value (vecComponent view k)
              let b := if k==0 then c.x else if k==1 then c.y else c.z
              unless value b.lower≤r && r≤value b.upper do throw (IO.userError "real reflection escaped cell")
            realChecks := realChecks+1
  let zero : HalfCellBox := fun _ => ⟨0,0⟩
  unless (certifyHalfReflectionCell zero ⟨0x7fc00000,0,0x3f800000⟩).isNone do throw (IO.userError "nonfinite view accepted")
  unless (certifyHalfReflectionCell zero ⟨0,0,0x3f800000⟩).isNone do throw (IO.userError "zero incidence boundary accepted")
  unless accepted≥8 && rejected≥2 do throw (IO.userError "insufficient whole-half cell coverage")
  IO.println s!"PASS: whole-half reflection cells accepted={accepted}, rejected={rejected}, finite checks={finiteChecks}, real rational points={realChecks}, invalid-rejected=2, max Z width={maxWidth}"
