import MtlxSpec.WorldScatter

/-! Half reconstruction and transmission Jacobian schedules from
`eval_rough_transmission`: reciprocal eta, ordered raw vector/norm, reciprocal
sqrt normalization, orientation, and native -ih/(eta*eta*h2). -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- Variables 0..2 normal, 3..5 view, 6..8 outgoing, 9 alpha, 10 eta. -/
def transmissionInput (normal view outgoing : BitVec3) (alpha eta : Bits) (i : Nat) : Bits :=
  if i<3 then vecComponent normal i else if i<6 then vecComponent view (i-3)
  else if i<9 then vecComponent outgoing (i-6) else if i=9 then alpha else eta

def transmissionRawComponent (axis : Nat) : Expr :=
  .add (.var (3+axis)) (.mul (.var (6+axis)) (.divide exprOne (.var 10)))
def transmissionRawExpr : ExprVec3 :=
  ⟨transmissionRawComponent 0,transmissionRawComponent 1,transmissionRawComponent 2⟩
def exprDot3 (v w : ExprVec3) : Expr :=
  .add (.add (.mul v.x w.x) (.mul v.y w.y)) (.mul v.z w.z)
def transmissionRawNormExpr : Expr := exprDot3 transmissionRawExpr transmissionRawExpr

def transmissionHalfExpr : ExprVec3 :=
  let inverse := Expr.divide exprOne (.sqrt transmissionRawNormExpr)
  let unflipped : ExprVec3 := ⟨.mul transmissionRawExpr.x inverse,.mul transmissionRawExpr.y inverse,.mul transmissionRawExpr.z inverse⟩
  let nh := exprDot3 unflipped ⟨.var 0,.var 1,.var 2⟩
  ⟨.ifLE0 (.neg nh) unflipped.x (.neg unflipped.x),
   .ifLE0 (.neg nh) unflipped.y (.neg unflipped.y),
   .ifLE0 (.neg nh) unflipped.z (.neg unflipped.z)⟩
def transmissionNhExpr : Expr := exprDot3 ⟨.var 0,.var 1,.var 2⟩ transmissionHalfExpr
def transmissionOhExpr : Expr := exprDot3 ⟨.var 3,.var 4,.var 5⟩ transmissionHalfExpr
def transmissionIhExpr : Expr := exprDot3 ⟨.var 6,.var 7,.var 8⟩ transmissionHalfExpr

def transmissionJacobianExpr : Expr :=
  .divide (.neg transmissionIhExpr) (.mul (exprSquare (.var 10)) transmissionRawNormExpr)

def transmissionRawF32 (normal view outgoing : BitVec3) (alpha eta : Bits) : BitVec3 :=
  transmissionRawExpr.f32 (transmissionInput normal view outgoing alpha eta)
def transmissionHalfF32 (normal view outgoing : BitVec3) (alpha eta : Bits) : BitVec3 :=
  transmissionHalfExpr.f32 (transmissionInput normal view outgoing alpha eta)

theorem transmissionRawComponent_real (axis : Nat) (env : Nat → ℝ) :
    (transmissionRawComponent axis).real env=env (3+axis)+env (6+axis)/env 10 := by
  simp [transmissionRawComponent,Expr.real];ring

theorem transmissionJacobianExpr_real (env : Nat → ℝ) :
    transmissionJacobianExpr.real env=
      -(transmissionIhExpr.real env)/((env 10)^2*transmissionRawNormExpr.real env) := by
  simp [transmissionJacobianExpr,Expr.real,pow_two]

end MtlxSpec.Certified
