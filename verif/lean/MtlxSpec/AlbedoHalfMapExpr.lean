import MtlxSpec.GgxNormalExpr

/-!
# The half-map front end as expressions
SPEC: MaterialX.PBRSpec.md L319-350

Variables: 0 μ, 1 α, 2 η, 3 cos w, 4 sin w, 5 cos φ, 6 sin φ, 7 π, where `w = πx/2` and
`φ = 2πy - π`. The roots are the half vector of `halfMapHalf` and the weight of
`halfMapWeight` (`MtlxSpec/AlbedoHalfMap.lean`).
-/
namespace MtlxSpec.Certified

def hmapSinViewExpr : Expr := .sqrt (.sub exprOne (exprSquare (.var 0)))
def hmapNormExpr : Expr :=
  .sqrt (.add (exprSquare (.var 3)) (.mul (exprSquare (.var 1)) (exprSquare (.var 4))))
def hmapHalfExpr : Nat → Expr
  | 0 => .divide (.mul (.mul (.var 1) (.var 4)) (.var 5)) hmapNormExpr
  | 1 => .divide (.mul (.mul (.var 1) (.var 4)) (.var 6)) hmapNormExpr
  | _ => .divide (.var 3) hmapNormExpr
/-- `μ sin w cos w + s α sin² w cos φ` -/
def hmapFacingExpr : Expr :=
  .add (.mul (.var 0) (.mul (.var 4) (.var 3)))
    (.mul (.mul hmapSinViewExpr (.var 1)) (.mul (exprSquare (.var 4)) (.var 5)))
def hmapWeightExpr : Expr :=
  .mul (.divide (.mul exprTwo (.var 7))
      (.add (.var 0) (.sqrt (.add (exprSquare (.mul (.var 1) hmapSinViewExpr)) (exprSquare (.var 0))))))
    (.ifLE0 hmapFacingExpr exprZero hmapFacingExpr)

end MtlxSpec.Certified
