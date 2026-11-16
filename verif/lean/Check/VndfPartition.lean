import MtlxSpec.VndfPartition
open MtlxSpec.Certified MtlxSpec.Binary32

def polynomialLeaf (a b c d : Rat) : Option IntegralBounds :=
  if 0≤a ∧ a≤b ∧ b≤1 ∧ 0≤c ∧ c≤d ∧ d≤1 then some ⟨a*c,b*d⟩ else none

def makeTree : Nat → Rat → Rat → Rat → Rat → UvPartition
  | 0,_,_,_,_ => .leaf
  | n+1,a,b,c,d =>
    let q := a+(b-a)/3
    let r := (c+d)/2
    .splitU q (.splitV r (makeTree n a q c r) (makeTree n a q r d))
      (.splitV r (makeTree n q b c r) (makeTree n q b r d))

def emit (tag : String) (id : Nat) (out : UvPartitionBounds) : IO Unit :=
  IO.println s!"{tag} {id} {out.integral.lower.num} {out.integral.lower.den} {out.integral.upper.num} {out.integral.upper.den}"

def main : IO Unit := do
  for depth in List.range 4 do
    let tree := makeTree depth 0 1 0 1
    let some out := checkUvPartition polynomialLeaf tree 0 1 0 1 | throw (IO.userError "valid partition rejected")
    unless out.integral.lower≤1/4 && (1:Rat)/4≤out.integral.upper do
      throw (IO.userError "partition integral escaped bounds")
    emit "P" depth out
  for tree in ([.splitU (-1) .leaf .leaf,.splitU 2 .leaf .leaf,
      .splitV (-1) .leaf .leaf,.splitV 2 .leaf .leaf] : List UvPartition) do
    unless (checkUvPartition polynomialLeaf tree 0 1 0 1).isNone do
      throw (IO.userError "out-of-parent split accepted")
  let reject : Rat → Rat → Rat → Rat → Option IntegralBounds := fun a b c d =>
    if a<1/2 then none else polynomialLeaf a b c d
  unless (checkUvPartition reject (.splitU (1/2) .leaf .leaf) 0 1 0 1).isNone do
    throw (IO.userError "missing leaf silently omitted")
  unless (checkUvPartition polynomialLeaf .leaf 1 0 0 1).isNone do
    throw (IO.userError "reversed rectangle accepted")
  let a : Rat := 1/8
  let b := a+16/16777216
  let c : Rat := 1/4
  let d := c+16/16777216
  let tree := makeTree 1 a b c d
  for (ax,ay,view,id) in ([(0x3f800000,0x3f800000,⟨0,0,0x3f800000⟩,0),
      (0x3e800000,0x3f400000,⟨0x3f19999a,0,0x3f4ccccd⟩,1)] : List (Bits × Bits × BitVec3 × Nat)) do
    let some out := certifyIdealVndfPartition ax ay 0x3f000000 view tree a b c d |
      throw (IO.userError "local ideal VNDF partition rejected")
    unless 0≤out.integral.lower && out.integral.upper≤(b-a)*(d-c) do
      throw (IO.userError "local partition passivity bound failed")
    emit "V" id out
  IO.println "PASS: nonuniform polynomial trees=4, local VNDF trees=2, invalid splits=4, missing leaf=1, reversed=1"
