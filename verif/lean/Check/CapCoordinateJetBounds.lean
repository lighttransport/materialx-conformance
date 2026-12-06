import MtlxSpec.CapCoordinateJetBounds
open MtlxSpec.Certified MtlxSpec.Binary32

def emit (axis k : Nat) (sl sh a b : Rat) (j0 j1 : Nat) (out : SecondJetBox) : IO Unit :=
  IO.println s!"J {axis} {k} {sl.num} {sl.den} {sh.num} {sh.den} {a.num} {a.den} {b.num} {b.den} {j0} {j1} {out.value.lower} {out.value.upper} {out.first.lower} {out.first.upper} {out.second.lower} {out.second.upper}"

def main : IO Unit := do
  let mut cells := 0
  for (sl,sh) in ([(0,1/10),(1/10,1/2),(1/2,1)] : List (Rat × Rat)) do
    for height in [1,16,32,62] do
      for phase in [0,2,4,7] do
        let j0 := height*262144
        let j1 := (height+1)*262144-1
        let a : Rat := phase/8
        let b : Rat := (phase+1)/8
        let some out := certifyCapCoordinateJets sl sh a b j0 j1 | throw (IO.userError "cap coordinate jets rejected")
        for k in List.range 3 do
          emit 0 k sl sh a b j0 j1 (out.azimuth ⟨k%3,by omega⟩)
          emit 1 k sl sh a b j0 j1 (out.height ⟨k%3,by omega⟩)
        cells := cells+1
  for (a,b,j0,j1) in ([(0,2,4194304,4456447),(1,0,4194304,4456447),
      (0,1/8,0,1),(0,1/8,1000,100)] : List (Rat × Rat × Nat × Nat)) do
    unless (certifyCapCoordinateJets 1 1 a b j0 j1).isNone do throw (IO.userError "invalid/pole coordinate jets accepted")
  IO.println s!"PASS: full cap coordinate derivative cells={cells}, pure-axis boxes={cells*6}, invalid/pole rejections=4"
