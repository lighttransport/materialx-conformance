import MtlxSpec.VndfGridRegions
open MtlxSpec.Certified

def average (n : Nat) (f : Nat → Nat → Rat) : Rat :=
  ((List.range n).map fun i => ((List.range n).map (f i)).sum).sum / (n:Rat)^2

def main : IO Unit := do
  let mut checked := 0
  for n in [1,2,4] do
    for x0 in List.range (n+1) do
      for x1 in List.range (n+1) do
        for y0 in List.range (n+1) do
          for y1 in List.range (n+1) do
            let r : GridRectangle := ⟨x0,x1,y0,y1⟩
            if r.Valid n then
              let indicator := average n (fun i j => if r.Contains i j then 1 else 0)
              unless indicator == r.mass n do throw (IO.userError "rectangle mass mismatch")
              let f := fun i j => (((i+2*j+3)%17:Nat):Rat)/17
              let full := average n f
              let masked := average n (fun i j => if r.Contains i j then 0 else f i j)
              unless masked ≤ full && full ≤ masked+r.mass n do
                throw (IO.userError "rectangle reserve mismatch")
              checked := checked+1
  let r : GridRectangle := ⟨0,3,0,3⟩
  let s : GridRectangle := ⟨1,4,1,4⟩
  let full := average 4 (fun _ _ => 1)
  let masked := average 4 (fun i j => if r.Contains i j ∨ s.Contains i j then 0 else 1)
  unless masked ≤ full && full ≤ masked+r.mass 4+s.mass 4 do
    throw (IO.userError "overlapping reserve mismatch")
  unless vndfTailRectangle.mass 16777216+vndfCancellationCandidate.mass 16777216 == 5/1048576 do
    throw (IO.userError "candidate reserve mismatch")
  unless vndfCancellationCandidate.Contains 8388608 (0xffffbf00/256) do
    throw (IO.userError "observed case missing")
  IO.println s!"PASS: {checked} rectangles; overlap, candidate mass and observed case"
