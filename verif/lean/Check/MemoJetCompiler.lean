import MtlxSpec.InlineHalfResponse
open MtlxSpec.Certified MtlxSpec.Binary32

def sameOutcome (a b : Option ExpressionJetCertificate) : Bool :=
  match a,b with
  | none,none => true
  | some a,some b => decide (a.code=b.code ∧
      a.box.value.lower=b.box.value.lower ∧ a.box.value.upper=b.box.value.upper ∧
      a.box.first.lower=b.box.first.lower ∧ a.box.first.upper=b.box.first.upper ∧
      a.box.second.lower=b.box.second.lower ∧ a.box.second.upper=b.box.second.upper)
  | _,_ => false

def main : IO Unit := do
  let some crossing := rationalRealBand 0 1 | throw (IO.userError "crossing band")
  let env := fun _ => SecondJetBox.identity crossing
  for expr in ([.inv (.var 0),.sqrt (.var 0),.ifLE0 (.var 0) exprZero exprOne,
      .lit 0x7f800000,.ifLE0 (.sqrt exprZero) exprOne (.inv exprZero)] : List Expr) do
    unless sameOutcome (certifyExpressionJetsMemo env expr) (certifyExpressionJets env expr) do
      throw (IO.userError "memoized rejection/selection differs")
  let rejected : Expr := .inv (.var 0)
  let accepted : Expr := .add (exprSquare (.var 0)) exprOne
  let forest := certifyExpressionJetsMemoForest env [rejected,accepted,rejected,accepted]
  for expr in ([rejected,accepted,.add accepted accepted,.lit oneBits] : List Expr) do
    unless sameOutcome (forest.get expr) (certifyExpressionJetsMemo env expr) do
      throw (IO.userError "forest duplicate/rejection/outside request differs")
    unless sameOutcome ((certifyExpressionJetsMemoForest env []).get expr) (certifyExpressionJetsMemo env expr) do
      throw (IO.userError "empty forest fallback differs")
  let rangeEnv := fun _ => crossing
  for expr in ([exprSquare (.var 0),.sqrt (.sub exprOne (exprSquare (.var 0))),
      .ifLE0 (.var 0) exprZero (.var 0),.ifLE0 (.var 0) (.lit 0xbf800000) exprOne,
      .inv (.var 0),.lit 0x7f800000] : List Expr) do
    let actual := idealRangeMemo rangeEnv expr
    let expected := expr.idealRange rangeEnv
    let same := match actual,expected with
      | none,none => true
      | some a,some b => decide (a.lower=b.lower ∧ a.upper=b.upper)
      | _,_ => false
    unless same do throw (IO.userError "ideal interval memo result differs")
  let some positive := rationalRealBand (3/2) (1/2) | throw (IO.userError "positive band")
  let input := SecondJetBox.identity positive
  let expected := evaluateSecondJetBox jetSqrtExpressions (secondJetBoxEnv input input)
  let actual := secondJetSqrtBounds input
  match actual,expected with
  | some a,some b =>
    unless sameOutcome (some ⟨.var 0,a⟩) (some ⟨.var 0,b⟩) do throw (IO.userError "primitive sqrt memo result differs")
  | _,_ => throw (IO.userError "primitive sqrt check rejected")
  let base : Expr := .sqrt (.add (exprSquare (.var 0)) exprOne)
  let repeated := .add (.mul base base) (.add base base)
  unless sameOutcome (certifyExpressionJetsMemo env repeated) (certifyExpressionJets env repeated) do
    throw (IO.userError "repeated subtree certificate differs")
  let mut cases := 0
  for view in ([⟨0,0,oneBits⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
    let some geometry := certifyHalfGeometryJets 0x3e800000 0x3f400000 view (1/8) (1/8+1/1024) 4194304 4210687 |
      throw (IO.userError "geometry rejected")
    let expr := inlineHalfResponseExpr 0x3e800000 0x3f400000 0x3f000000 view
    for axis in [0,1] do
      let boxes := if axis=0 then geometry.azimuth.components else geometry.height.components
      let env := halfExpressionJetBoxEnv boxes view
      let cache := compileJetMemoNodes env (expr.jetMemoOrder []).reverse []
      let actual := jetMemoGet env cache expr
      let expected := certifyExpressionJets env expr
      unless actual.isSome ∧ sameOutcome actual expected do throw (IO.userError "actual material memo certificate differs")
      unless cache.length<expr.jetPostorder.length do throw (IO.userError "repeated material subtrees not shared")
      let schedules := [inlineHalfResponseExpr 0x3e800000 0x3f400000 0x3f000000 view,
        inlineHalfDifferenceResponseExpr 0x3e800000 0x3f400000 0x3f000000 view,
        inlineRawHalfResponseExpr 0x3e800000 0x3f400000 0x3f000000 view,
        inlineRawHalfDifferenceResponseExpr 0x3e800000 0x3f400000 0x3f000000 view,
        inlineCorrelatedHalfResponseExpr 0x3e800000 0x3f400000 0x3f000000 view,
        inlineCorrelatedHalfDifferenceResponseExpr 0x3e800000 0x3f400000 0x3f000000 view]
      let get := certifyExpressionJetsMemoForest env schedules
      for schedule in schedules do
        unless sameOutcome (get.get schedule) (certifyExpressionJetsMemo env schedule) do
          throw (IO.userError "shared six-schedule forest differs from standalone result")
      IO.println s!"CACHE {view.x} {axis} {expr.jetPostorder.length} {cache.length}"
      cases := cases+1
  IO.println s!"PASS: memoized exact material certificates={cases}, branch/rejection cases=5, ideal-range cases=6, primitive sqrt=1, repeated-expression case=1, six-schedule forest comparisons=36, empty/duplicate/outside forest comparisons=8"
