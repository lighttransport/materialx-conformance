import MtlxSpec
open MtlxSpec.Certified MtlxSpec.Binary32

def build (t : Rat) (ax ay : Bits) (view : BitVec3) : Nat → Rat → Rat → Rat → Rat → UvPartition
  | 0, a, b, c, d => .leaf
  | n+1, a, b, c, d =>
    let q := (a+b)/2
    let r := (c+d)/2
    let decided : Bool :=
      match sliverOhLeaf t ax ay view a b c d with
      | some o => o.lower == o.upper
      | none => false
    if decided then .leaf
    else .splitU q (.splitV r (build t ax ay view n a q c r) (build t ax ay view n a q r d))
                   (.splitV r (build t ax ay view n q b c r) (build t ax ay view n q b r d))

def go : IO Unit := do
  let t : Rat := 1/10
  let ax : Bits := 0x3e800000
  let ay : Bits := 0x3f400000
  let view : BitVec3 := ⟨0x3f19999a, 0, 0x3f4ccccd⟩
  for d in [4, 5, 6] do
    let tree := build t ax ay view d 0 1 0 1
    match checkUvPartition (sliverOhLeaf t ax ay view) tree 0 1 0 1 with
    | some out =>
      IO.println s!"t={t} depth={d} upper={out.integral.upper.num}/{out.integral.upper.den}"
    | none => IO.println s!"t={t} depth={d} REJECTED"

def main : IO Unit := go
