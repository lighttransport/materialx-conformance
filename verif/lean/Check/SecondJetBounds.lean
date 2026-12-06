import MtlxSpec.SecondJetBounds
open MtlxSpec.Certified MtlxSpec.Binary32

noncomputable def polynomialJet : RealSecondJet :=
  (RealSecondJet.identity.mul RealSecondJet.identity).add (RealSecondJet.constant 1)

example (x : ℝ) : polynomialJet.CorrectAt x :=
  RealSecondJet.correct_add _ _ x
    (RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_identity x) (RealSecondJet.correct_identity x))
    (RealSecondJet.correct_constant 1 x)

def emit (op : Nat) (a b : Rat) (out : SecondJetBox) : IO Unit :=
  IO.println s!"J {op} {a.num} {a.den} {b.num} {b.den} {out.value.lower} {out.value.upper} {out.first.lower} {out.first.upper} {out.second.lower} {out.second.upper}"

def main : IO Unit := do
  let mut count := 0
  for (a,b) in ([(-1/2,-1/4),(-1/4,1/4),(1/4,1/2),(1/2,1)] : List (Rat × Rat)) do
    let some band := rationalRealBand ((a+b)/2) ((b-a)/2) | throw (IO.userError "input band")
    let input := SecondJetBox.identity band
    let one := SecondJetBox.constant oneBits
    let two := SecondJetBox.constant 0x40000000
    let some square := secondJetMulBounds input input | throw (IO.userError "input square")
    let some f := secondJetAddBounds square one | throw (IO.userError "polynomial")
    let some g := secondJetAddBounds input two | throw (IO.userError "affine")
    let some sum := secondJetAddBounds f g | throw (IO.userError "sum")
    let some product := secondJetMulBounds f g | throw (IO.userError "product")
    let some inverse := secondJetInvBounds f | throw (IO.userError "inverse")
    let some root := secondJetSqrtBounds f | throw (IO.userError "sqrt")
    let some ff := secondJetMulBounds f f | throw (IO.userError "F squared")
    let some gg := secondJetMulBounds g g | throw (IO.userError "G squared")
    let some norm2 := secondJetAddBounds ff gg | throw (IO.userError "norm square")
    let some length := secondJetSqrtBounds norm2 | throw (IO.userError "length")
    let some invLength := secondJetInvBounds length | throw (IO.userError "inverse length")
    let some normalized := secondJetMulBounds f invLength | throw (IO.userError "normalization")
    for (op,out) in ([(0,sum),(1,product),(2,inverse),(3,root),(4,normalized)] : List (Nat × SecondJetBox)) do
      emit op a b out
      count := count+1
  let some crossing := rationalRealBand 0 1 | throw (IO.userError "crossing band")
  let some negative := rationalRealBand (-2) (1/2) | throw (IO.userError "negative band")
  unless (secondJetInvBounds (SecondJetBox.identity crossing)).isNone do throw (IO.userError "zero-crossing reciprocal accepted")
  unless (secondJetSqrtBounds (SecondJetBox.identity negative)).isNone do throw (IO.userError "negative sqrt derivative accepted")
  IO.println s!"PASS: arithmetic second-jet cases={count}, singular-domain rejections=2"
