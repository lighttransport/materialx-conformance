import MtlxSpec.WorldBranchEvent

/-! Strict selected outgoing schedules. Reflection preserves the native
unnormalized result; transmission normalizes once. eta=1 is an explicit delta
transmission and does not use a regular refraction Jacobian. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def outgoingDotExpr : Expr :=
  .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))
def reflectedComponentExpr (axis : Nat) : Expr :=
  .sub (.mul (.var axis) (.mul exprTwo outgoingDotExpr)) (.var (3+axis))
def reflectedVectorExpr : ExprVec3 :=
  ⟨reflectedComponentExpr 0,reflectedComponentExpr 1,reflectedComponentExpr 2⟩
def outgoingSinSquaredExpr : Expr :=
  .mul (exprSquare (.var 6)) (.sub exprOne (exprSquare (.var 7)))
def outgoingDiscriminantExpr : Expr := .sub exprOne outgoingSinSquaredExpr

def transmittedComponentExpr (axis : Nat) : Expr :=
  let discriminant := outgoingDiscriminantExpr
  let cost := Expr.sqrt (.ifLE0 discriminant exprZero discriminant)
  let scale := Expr.sub (.mul (.var 6) (.var 7)) cost
  .sub (.mul (.var axis) scale) (.mul (.var (3+axis)) (.var 6))
def transmittedVectorExpr : ExprVec3 :=
  ⟨transmittedComponentExpr 0,transmittedComponentExpr 1,transmittedComponentExpr 2⟩

def outgoingEnv (half view : BitVec3) (eta cosine : Bits) (i : Nat) : Bits :=
  if i<3 then vecComponent half i else if i<6 then vecComponent view (i-3)
  else if i=6 then eta else cosine

def reflectedF32 (half view : BitVec3) : BitVec3 :=
  reflectedVectorExpr.f32 (outgoingEnv half view 0 0)
def transmittedRawF32 (half view : BitVec3) (eta cosine : Bits) : BitVec3 :=
  transmittedVectorExpr.f32 (outgoingEnv half view eta cosine)
def transmittedF32 (half view : BitVec3) (eta cosine : Bits) : BitVec3 :=
  (transmittedRawF32 half view eta cosine).normalizeF32

def BitVec3.negF32 (v : BitVec3) : BitVec3 :=
  ⟨v.x ^^^ 0x80000000,v.y ^^^ 0x80000000,v.z ^^^ 0x80000000⟩

theorem outgoingDotExpr_real (env : Nat → ℝ) :
    outgoingDotExpr.real env=Transport.dot ![env 0,env 1,env 2] ![env 3,env 4,env 5] := by
  dsimp [outgoingDotExpr,Expr.real,Transport.dot]

theorem reflectedVectorExpr_real (env : Nat → ℝ) :
    reflectedVectorExpr.real env=Transport.reflected ![env 3,env 4,env 5] ![env 0,env 1,env 2] := by
  funext i
  fin_cases i <;> simp [ExprVec3.real,reflectedVectorExpr,reflectedComponentExpr,Expr.real,
    outgoingDotExpr,Transport.reflected,Transport.dot] <;> ring

theorem outgoingDiscriminantExpr_real (env : Nat → ℝ) :
    outgoingDiscriminantExpr.real env=1-(env 6)^2*(1-(env 7)^2) := by
  simp [outgoingDiscriminantExpr,outgoingSinSquaredExpr,exprSquare,Expr.real,pow_two]

theorem outgoingCostExpr_real (env : Nat → ℝ)
    (hg : 0≤1-(env 6)^2*(1-(env 7)^2)) :
    (Expr.sqrt (.ifLE0 outgoingDiscriminantExpr exprZero outgoingDiscriminantExpr)).real env=
      Real.sqrt (1-(env 6)^2*(1-(env 7)^2)) := by
  simp only [Expr.real,outgoingDiscriminantExpr_real,exprZero_real]
  split_ifs with hz
  · have he : 1-(env 6)^2*(1-(env 7)^2)=0 := le_antisymm hz hg
    rw [he]
  · rfl

theorem transmittedVectorExpr_real (env : Nat → ℝ)
    (hc : env 7=Transport.dot ![env 3,env 4,env 5] ![env 0,env 1,env 2])
    (hg : 0≤1-(env 6)^2*(1-(env 7)^2)) :
    transmittedVectorExpr.real env=Transport.transmitted (env 6) ![env 3,env 4,env 5] ![env 0,env 1,env 2] := by
  have hcost := outgoingCostExpr_real env hg
  have hcost' : Real.sqrt (if outgoingDiscriminantExpr.real env≤0 then 0 else outgoingDiscriminantExpr.real env)=
      Real.sqrt (1-(env 6)^2*(1-(env 7)^2)) := by
    simpa only [Expr.real,exprZero_real] using hcost
  funext i
  simp only [Transport.transmitted,Transport.snellScale,Transport.snellRoot]
  rw [← hc]
  fin_cases i <;>
    simp only [ExprVec3.real,transmittedVectorExpr,transmittedComponentExpr,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Expr.real,exprZero_real,hcost'] <;>
    dsimp <;> ring

end MtlxSpec.Certified
