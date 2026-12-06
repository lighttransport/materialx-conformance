import MtlxSpec.TransmissionGeometryExpr
import MtlxSpec.ExactSingletonRange

/-! Scaled half reconstruction avoids reciprocal-eta cancellation. It is a new
finite schedule with the same real geometry for positive eta, not a claim of
bit equality with the original reconstruction. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def scaledTransmissionRawComponent (axis : Nat) : Expr :=
  .add (.mul (.var 10) (.var (3+axis))) (.var (6+axis))
def scaledTransmissionRawExpr : ExprVec3 :=
  ⟨scaledTransmissionRawComponent 0,scaledTransmissionRawComponent 1,scaledTransmissionRawComponent 2⟩
def scaledTransmissionNormExpr : Expr := exprDot3 scaledTransmissionRawExpr scaledTransmissionRawExpr

def scaledTransmissionHalfExpr : ExprVec3 :=
  let inverse := Expr.divide exprOne (.sqrt scaledTransmissionNormExpr)
  let h : ExprVec3 := ⟨.mul scaledTransmissionRawExpr.x inverse,.mul scaledTransmissionRawExpr.y inverse,
    .mul scaledTransmissionRawExpr.z inverse⟩
  let nh := exprDot3 h ⟨.var 0,.var 1,.var 2⟩
  ⟨.ifLE0 (.neg nh) h.x (.neg h.x),.ifLE0 (.neg nh) h.y (.neg h.y),.ifLE0 (.neg nh) h.z (.neg h.z)⟩

def scaledTransmissionSourceNormExpr : Expr := .divide scaledTransmissionNormExpr (exprSquare (.var 10))
def scaledTransmissionIhExpr : Expr := exprDot3 ⟨.var 6,.var 7,.var 8⟩ scaledTransmissionHalfExpr
def scaledTransmissionJacobianExpr : Expr :=
  .divide (.neg scaledTransmissionIhExpr) (.mul (exprSquare (.var 10)) scaledTransmissionSourceNormExpr)

noncomputable def normalizedRaw (raw : Transport.Vec) : Transport.Vec :=
  fun i => raw i / Real.sqrt (Transport.dot raw raw)
noncomputable def orientedRaw (normal raw : Transport.Vec) : Transport.Vec :=
  let h := normalizedRaw raw
  if -Transport.dot h normal≤0 then h else -h

theorem exprDot3_real (v w : ExprVec3) (env : Nat → ℝ) :
    (exprDot3 v w).real env=Transport.dot (v.real env) (w.real env) := by
  simp [exprDot3,Expr.real,ExprVec3.real,Transport.dot]

theorem scaledTransmissionRaw_real (env : Nat → ℝ) (he : env 10≠0) :
    scaledTransmissionRawExpr.real env=fun i => env 10*(transmissionRawExpr.real env) i := by
  funext i
  fin_cases i <;> simp [scaledTransmissionRawExpr,scaledTransmissionRawComponent,
    transmissionRawExpr,transmissionRawComponent,ExprVec3.real,Expr.real] <;> field_simp <;> ring

theorem scaledTransmissionNorm_real (env : Nat → ℝ) (he : env 10≠0) :
    scaledTransmissionNormExpr.real env=(env 10)^2*transmissionRawNormExpr.real env := by
  simp only [scaledTransmissionNormExpr,transmissionRawNormExpr,exprDot3_real,scaledTransmissionRaw_real env he]
  unfold Transport.dot
  ring

theorem normalizedRaw_scale (raw : Transport.Vec) (scale : ℝ) (hs : 0<scale)
    (hn : 0<Transport.dot raw raw) :
    normalizedRaw (fun i => scale*raw i)=normalizedRaw raw := by
  have hdot : Transport.dot (fun i => scale*raw i) (fun i => scale*raw i)=scale^2*Transport.dot raw raw := by
    unfold Transport.dot;ring
  have hr : Real.sqrt (scale^2*Transport.dot raw raw)=scale*Real.sqrt (Transport.dot raw raw) := by
    rw [Real.sqrt_mul (sq_nonneg scale),Real.sqrt_sq hs.le]
  funext i
  simp only [normalizedRaw,hdot,hr]
  field_simp

theorem orientedRaw_scale (normal raw : Transport.Vec) (scale : ℝ) (hs : 0<scale)
    (hn : 0<Transport.dot raw raw) :
    orientedRaw normal (fun i => scale*raw i)=orientedRaw normal raw := by
  simp only [orientedRaw,normalizedRaw_scale raw scale hs hn]

theorem transmissionHalfExpr_oriented (env : Nat → ℝ) :
    transmissionHalfExpr.real env=orientedRaw ![env 0,env 1,env 2] (transmissionRawExpr.real env) := by
  funext i
  fin_cases i <;> simp [transmissionHalfExpr,ExprVec3.real,Expr.real,exprDot3,exprOne_real,
    orientedRaw,normalizedRaw,Transport.dot,transmissionRawNormExpr,ExprVec3.real,exprDot3,Expr.real,
    div_eq_mul_inv,ite_apply,Pi.neg_apply] <;> ring

theorem scaledTransmissionHalfExpr_oriented (env : Nat → ℝ) :
    scaledTransmissionHalfExpr.real env=orientedRaw ![env 0,env 1,env 2] (scaledTransmissionRawExpr.real env) := by
  funext i
  fin_cases i <;> simp [scaledTransmissionHalfExpr,ExprVec3.real,Expr.real,exprDot3,exprOne_real,
    orientedRaw,normalizedRaw,Transport.dot,scaledTransmissionNormExpr,ExprVec3.real,exprDot3,Expr.real,
    div_eq_mul_inv,ite_apply,Pi.neg_apply] <;> ring

theorem scaledTransmissionHalf_real_eq (env : Nat → ℝ) (he : 0<env 10)
    (hn : 0<transmissionRawNormExpr.real env) :
    scaledTransmissionHalfExpr.real env=transmissionHalfExpr.real env := by
  rw [scaledTransmissionHalfExpr_oriented,transmissionHalfExpr_oriented,scaledTransmissionRaw_real env he.ne']
  apply orientedRaw_scale _ _ _ he
  simpa only [transmissionRawNormExpr,exprDot3_real] using hn

theorem scaledTransmissionSourceNorm_real_eq (env : Nat → ℝ) (he : env 10≠0) :
    scaledTransmissionSourceNormExpr.real env=transmissionRawNormExpr.real env := by
  simp only [scaledTransmissionSourceNormExpr,Expr.real,exprSquare_real,scaledTransmissionNorm_real env he]
  field_simp

theorem scaledTransmissionJacobian_real_eq (env : Nat → ℝ) (he : 0<env 10)
    (hn : 0<transmissionRawNormExpr.real env) :
    scaledTransmissionJacobianExpr.real env=transmissionJacobianExpr.real env := by
  simp only [scaledTransmissionJacobianExpr,transmissionJacobianExpr,Expr.real,exprSquare_real,
    scaledTransmissionSourceNorm_real_eq env he.ne']
  congr 2
  simp only [scaledTransmissionIhExpr,transmissionIhExpr,exprDot3_real,scaledTransmissionHalf_real_eq env he hn]

end MtlxSpec.Certified
