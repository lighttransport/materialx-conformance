import MtlxSpec.TransmissionGeometryExpr

/-! Base-white rough-transmission evaluator schedules. The h-square clamp is a
prepared finite input; remaining operations follow bsdf.c exactly. Color,
coat/sheen layering and multiscatter table correction are separate. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- 0 alpha, 1 eta, 2 nv, 3 nl, 4 nh, 5 oh, 6 ih, 7 hraw²,
8 clipped nh², 9 mixture probability, 10 glass weight. -/
def evalGgxRootExpr (cosine : Expr) : Expr :=
  let a2 := exprSquare (.var 0)
  .sqrt (.add a2 (.mul (.mul (.sub exprOne a2) cosine) cosine))
def evalGgxDExpr : Expr :=
  let a2 := exprSquare (.var 0)
  let h2 := Expr.var 8
  let d := Expr.add (.sub exprOne h2) (.mul a2 h2)
  .ifLE0 (.var 4) exprZero (.divide a2 (.mul (.mul (.lit 0x40490fdb) d) d))
def evalG1Expr : Expr :=
  .divide (.mul exprTwo (.var 2)) (.add (.var 2) (evalGgxRootExpr (.var 2)))
def evalG2Expr : Expr :=
  .divide (.mul (.mul exprTwo (.var 2)) (.var 3))
    (.add (.mul (.var 2) (evalGgxRootExpr (.var 3))) (.mul (.var 3) (evalGgxRootExpr (.var 2))))
def evalFresnelExpr : Expr := fresnelPowerExpr (.var 1) (.var 5)
def evalHalfDensityExpr : Expr :=
  .divide (.mul (.mul evalGgxDExpr evalG1Expr) (.var 5)) (.var 2)
def evalTransmissionJacobianExpr : Expr :=
  .divide (.neg (.var 6)) (.mul (exprSquare (.var 1)) (.var 7))
def evalTransmissionPdfExpr : Expr :=
  .mul (.mul (.var 9) evalHalfDensityExpr) evalTransmissionJacobianExpr
def evalTransmissionBsdfExpr : Expr :=
  .divide (.mul (.mul (.mul (.mul (.divide evalG2Expr evalG1Expr) (.var 10))
    (.sub exprOne evalFresnelExpr)) evalHalfDensityExpr) evalTransmissionJacobianExpr) (.var 3)
def evalTransmissionRadianceExpr : Expr := .mul evalTransmissionBsdfExpr (exprSquare (.var 1))

/-- Conditional NDF proposal used by the proved normal-view sampler. Slot9
is the exact finite transmission-branch probability. -/
def evalNdfTransmissionPdfExpr : Expr :=
  .mul (.mul (.var 9) (.mul evalGgxDExpr (.var 4))) evalTransmissionJacobianExpr

theorem evalTransmissionPdfExpr_real (env : Nat → ℝ) :
    evalTransmissionPdfExpr.real env=env 9*evalHalfDensityExpr.real env*evalTransmissionJacobianExpr.real env := rfl

theorem evalTransmissionBsdfExpr_real (env : Nat → ℝ) :
    evalTransmissionBsdfExpr.real env=
      (evalG2Expr.real env/evalG1Expr.real env)*env 10*(1-evalFresnelExpr.real env)*
      evalHalfDensityExpr.real env*evalTransmissionJacobianExpr.real env/env 3 := by
  simp only [evalTransmissionBsdfExpr,Expr.real,exprOne_real]

theorem evalTransmission_power_ratio (env : Nat → ℝ)
    (hp : env 9≠0) (hd : evalHalfDensityExpr.real env≠0) (hj : evalTransmissionJacobianExpr.real env≠0)
    (hl : env 3≠0) :
    evalTransmissionBsdfExpr.real env*env 3/evalTransmissionPdfExpr.real env=
      (evalG2Expr.real env/evalG1Expr.real env)*env 10*(1-evalFresnelExpr.real env)/env 9 := by
  rw [evalTransmissionBsdfExpr_real,evalTransmissionPdfExpr_real]
  field_simp

theorem evalTransmission_radiance_ratio (env : Nat → ℝ) (heta : env 1≠0) :
    evalTransmissionRadianceExpr.real env/(env 1)^2=evalTransmissionBsdfExpr.real env := by
  simp only [evalTransmissionRadianceExpr,Expr.real,exprSquare_real]
  field_simp

end MtlxSpec.Certified
