import MtlxSpec.CapRadiusJetBounds
open MtlxSpec.Certified MtlxSpec.Binary32

def emit (op : Nat) (sl sh : Rat) (j0 j1 : Nat) (out : SecondJetBox) : IO Unit :=
  IO.println s!"K {op} {sl.num} {sl.den} {sh.num} {sh.den} {j0} {j1} {out.value.lower} {out.value.upper} {out.first.lower} {out.first.upper} {out.second.lower} {out.second.upper}"

def main : IO Unit := do
  let mut bands := 0
  let mut composed :=  0
  for (sl,sh) in ([(0,1/10),(1/10,1/2),(1/2,1)] : List (Rat × Rat)) do
    for cell in [1,8,16,32,48,62] do
      let j0 := cell*262144
      let j1 := (cell+1)*262144-1
      let some cap := certifyCapRadiusJet sl sh j0 j1 | throw (IO.userError "actual cap jet rejected")
      let r := cap.box
      let one := SecondJetBox.constant oneBits
      let two := SecondJetBox.constant 0x40000000
      let some product := secondJetMulBounds r two | throw (IO.userError "cap product")
      let some inverse := secondJetInvBounds r | throw (IO.userError "cap reciprocal")
      let some root := secondJetSqrtBounds r | throw (IO.userError "cap sqrt")
      let some rr := secondJetMulBounds r r | throw (IO.userError "cap squared")
      let some length2 := secondJetAddBounds rr one | throw (IO.userError "cap norm squared")
      let some length := secondJetSqrtBounds length2 | throw (IO.userError "cap norm")
      let some invLength := secondJetInvBounds length | throw (IO.userError "cap inverse norm")
      let some normalized := secondJetMulBounds r invLength | throw (IO.userError "cap normalized component")
      for (op,out) in ([(0,r),(1,product),(2,inverse),(3,root),(4,normalized)] : List (Nat × SecondJetBox)) do
        emit op sl sh j0 j1 out
        composed := composed+1
      bands := bands+1
  for (sl,sh,j0,j1) in ([(1,1,0,1),(-1,1,100,1000),(1,0,100,1000),(0,1,1000,100)] : List (Rat × Rat × Nat × Nat)) do
    unless (certifyCapRadiusJet sl sh j0 j1).isNone do throw (IO.userError "singular/invalid cap jet accepted")
  IO.println s!"PASS: uniform actual cap jet bands={bands}, composed cases={composed}, pole/invalid rejections=4"
