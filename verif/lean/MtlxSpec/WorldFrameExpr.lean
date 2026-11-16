import MtlxSpec.NdfGeometryInput
import MtlxSpec.DuffFrame

/-! Strict Duff-frame and world-transform schedules from vecmath.h. The raw local
NDF vector is transformed before the single reciprocal-then-scale normalization. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

structure ExprVec3 where
  x : Expr
  y : Expr
  z : Expr

def ExprVec3.f32 (v : ExprVec3) (env : Nat → Bits) : BitVec3 :=
  ⟨v.x.f32 env,v.y.f32 env,v.z.f32 env⟩

def duffTExpr : ExprVec3 :=
  let x := Expr.var 0; let y := Expr.var 1; let z := Expr.var 2; let s := Expr.var 3
  let a := Expr.divide (.neg exprOne) (.add s z)
  let bb := Expr.mul (.mul x y) a
  ⟨.add exprOne (.mul (.mul (.mul s x) x) a),.mul s bb,.mul (.neg s) x⟩
def duffBExpr : ExprVec3 :=
  let x := Expr.var 0; let y := Expr.var 1; let z := Expr.var 2; let s := Expr.var 3
  let a := Expr.divide (.neg exprOne) (.add s z)
  let bb := Expr.mul (.mul x y) a
  ⟨bb,.add s (.mul (.mul y y) a),.neg y⟩

def frameSignBits (normal : BitVec3) : Bits := if sign normal.z then 0xbf800000 else oneBits
def frameEnv (normal : BitVec3) (n : Nat) : Bits :=
  if n=0 then normal.x else if n=1 then normal.y else if n=2 then normal.z else frameSignBits normal

def duffTF32 (normal : BitVec3) : BitVec3 := duffTExpr.f32 (frameEnv normal)
def duffBF32 (normal : BitVec3) : BitVec3 := duffBExpr.f32 (frameEnv normal)

def worldComponentExpr (axis : Nat) : Expr :=
  .add (.add (.mul (.var (3+axis)) (.var 0)) (.mul (.var (6+axis)) (.var 1)))
    (.mul (.var (9+axis)) (.var 2))
def worldVectorExpr : ExprVec3 := ⟨worldComponentExpr 0,worldComponentExpr 1,worldComponentExpr 2⟩
def vecComponent (v : BitVec3) (axis : Nat) : Bits := if axis=0 then v.x else if axis=1 then v.y else v.z

def worldEnv (d t b n : BitVec3) (i : Nat) : Bits :=
  if i<3 then vecComponent d i else if i<6 then vecComponent t (i-3)
  else if i<9 then vecComponent b (i-6) else vecComponent n (i-9)
def worldVectorF32 (d t b n : BitVec3) : BitVec3 := worldVectorExpr.f32 (worldEnv d t b n)

def BitVec3.dotF32 (v w : BitVec3) : Bits :=
  (add (add (mul v.x w.x).bits (mul v.y w.y).bits).bits (mul v.z w.z).bits).bits

def worldRawFromScalar (normal : BitVec3) (azimuth cosine : Bits) : BitVec3 :=
  worldVectorF32 (polarRawF32 cosine (ndf24PhaseF32 azimuth)) (duffTF32 normal) (duffBF32 normal) normal

def worldHalfFromScalar (normal : BitVec3) (azimuth cosine : Bits) : BitVec3 :=
  (worldRawFromScalar normal azimuth cosine).normalizeF32

def worldCosFromScalar (normal : BitVec3) (azimuth cosine : Bits) : Bits :=
  clampUnitF32 ((worldHalfFromScalar normal azimuth cosine).dotF32 normal)

noncomputable def ExprVec3.real (v : ExprVec3) (env : Nat → ℝ) : Transport.Vec :=
  ![v.x.real env,v.y.real env,v.z.real env]

theorem duffTExpr_real (env : Nat → ℝ) :
    duffTExpr.real env=Transport.duffT (env 3) ![env 0,env 1,env 2] := by
  funext i
  fin_cases i <;> simp [ExprVec3.real,duffTExpr,Expr.real,Transport.duffT,Transport.duffA]

theorem duffBExpr_real (env : Nat → ℝ) :
    duffBExpr.real env=Transport.duffB (env 3) ![env 0,env 1,env 2] := by
  funext i
  fin_cases i <;> simp [ExprVec3.real,duffBExpr,Expr.real,Transport.duffB,Transport.duffA]

theorem worldComponentExpr_real (axis : Nat) (env : Nat → ℝ) :
    (worldComponentExpr axis).real env=
      env (3+axis)*env 0+env (6+axis)*env 1+env (9+axis)*env 2 := rfl

end MtlxSpec.Certified
