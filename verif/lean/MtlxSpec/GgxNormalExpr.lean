import MtlxSpec.GgxNormalPower

/-!
# Executable interval program for normal-view GGX joint power
Its real denotation is proved equal to the physical power integrand. Native
code is generated from this expression rather than a separately edited formula.
-/
namespace MtlxSpec.Certified
open Binary32
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem zero_value : value (0:Bits)=0 := by
  norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
private theorem two_value : value (0x40000000:Bits)=2 := by
  norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem half_value : value (0x3f000000:Bits)=1/2 := by
  norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

def exprZero : Expr := .lit 0
def exprOne : Expr := .lit oneBits
def exprTwo : Expr := .lit 0x40000000
def exprHalf : Expr := .lit 0x3f000000
def exprSquare (a : Expr) : Expr := .mul a a

def normalHalfExpr (alpha t : Expr) : Expr :=
  .divide t (.sqrt (.add (exprSquare alpha) (.mul (.sub exprOne (exprSquare alpha)) (exprSquare t))))

def snellDiscriminantExpr (eta c : Expr) : Expr :=
  .sub exprOne (.mul (exprSquare eta) (.sub exprOne (exprSquare c)))

def normalSnellExpr (eta c : Expr) : Expr :=
  .add (.mul eta (.sub exprOne (exprSquare c))) (.mul c (.sqrt (snellDiscriminantExpr eta c)))

def smithMaskExpr (alpha c : Expr) : Expr :=
  .ifLE0 c exprZero
    (.divide (.mul exprTwo c)
      (.add c (.sqrt (.add (exprSquare alpha) (.mul (.sub exprOne (exprSquare alpha)) (exprSquare c))))))

def fresnelPowerExpr (eta c : Expr) : Expr :=
  let cost := Expr.sqrt (snellDiscriminantExpr eta c)
  let rs := Expr.divide (.sub (.mul eta c) cost) (.add (.mul eta c) cost)
  let rp := Expr.divide (.sub c (.mul eta cost)) (.add c (.mul eta cost))
  .ifLE0 (snellDiscriminantExpr eta c) exprOne (.mul exprHalf (.add (exprSquare rs) (exprSquare rp)))

def jointCosPowerExpr (alpha eta c : Expr) : Expr :=
  let f := fresnelPowerExpr eta c
  let mr := smithMaskExpr alpha (.sub (.mul exprTwo (exprSquare c)) exprOne)
  let mt := Expr.ifLE0 (snellDiscriminantExpr eta c) exprZero (smithMaskExpr alpha (normalSnellExpr eta c))
  .add (.mul f mr) (.mul (.sub exprOne f) mt)

def jointPowerExpr (alpha eta t : Expr) : Expr :=
  jointCosPowerExpr alpha eta (normalHalfExpr alpha t)

/-- Variables 0/1/2 are t, alpha and incident/transmitted IOR respectively. -/
def normalJointDensityExpr : Expr :=
  .mul (.mul exprTwo (.var 0)) (jointPowerExpr (.var 1) (.var 2) (.var 0))

@[simp] theorem exprZero_real (env : Nat → ℝ) : exprZero.real env=0 := by
  simp only [exprZero,Expr.real,zero_value,Rat.cast_zero]
@[simp] theorem exprOne_real (env : Nat → ℝ) : exprOne.real env=1 := by
  simp only [exprOne,Expr.real,oneBits_value,Rat.cast_one]
@[simp] theorem exprTwo_real (env : Nat → ℝ) : exprTwo.real env=2 := by
  simp only [exprTwo,Expr.real,two_value,Rat.cast_ofNat]
@[simp] theorem exprHalf_real (env : Nat → ℝ) : exprHalf.real env=1/2 := by
  simp only [exprHalf,Expr.real,half_value,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
@[simp] theorem exprSquare_real (a : Expr) (env : Nat → ℝ) : (exprSquare a).real env=(a.real env)^2 := by
  simp [exprSquare,Expr.real,pow_two]

theorem normalHalfExpr_real (a t : Expr) (env : Nat → ℝ) :
    (normalHalfExpr a t).real env=normalGgxHalfCos (a.real env) (t.real env) := by
  simp [normalHalfExpr,Expr.real,normalGgxHalfCos,exprSquare,pow_two,exprOne,oneBits_value]

theorem snellDiscriminantExpr_real (eta c : Expr) (env : Nat → ℝ) :
    (snellDiscriminantExpr eta c).real env=1-(eta.real env)^2*(1-(c.real env)^2) := by
  simp [snellDiscriminantExpr,Expr.real,exprSquare,pow_two,exprOne,oneBits_value]

theorem normalSnellExpr_real (eta c : Expr) (env : Nat → ℝ) :
    (normalSnellExpr eta c).real env=normalSnellCos (eta.real env) (c.real env) := by
  simp only [normalSnellExpr,Expr.real,exprOne_real,exprSquare_real,snellDiscriminantExpr_real,normalSnellCos]

theorem smithMaskExpr_real (a c : Expr) (env : Nat → ℝ) :
    (smithMaskExpr a c).real env=lightRtGgxSmithG1 (a.real env) (c.real env) := by
  simp only [smithMaskExpr,Expr.real,exprZero_real,exprTwo_real,exprOne_real,exprSquare_real,lightRtGgxSmithG1]

theorem fresnelPowerExpr_real (eta c : Expr) (env : Nat → ℝ) :
    (fresnelPowerExpr eta c).real env=nativeDielectricPowerFresnel (eta.real env) (c.real env) := by
  simp only [fresnelPowerExpr,Expr.real,snellDiscriminantExpr_real,exprOne_real,exprHalf_real,
    exprSquare_real,nativeDielectricPowerFresnel,interfacePower]
  split_ifs <;> ring

theorem jointPowerExpr_real (a eta t : Expr) (env : Nat → ℝ) :
    (jointPowerExpr a eta t).real env=normalGgxJointPower (a.real env) (eta.real env) (t.real env) := by
  simp only [jointPowerExpr,jointCosPowerExpr,Expr.real,exprOne_real,exprZero_real,exprTwo_real,exprSquare_real,
    normalHalfExpr_real,fresnelPowerExpr_real,smithMaskExpr_real,snellDiscriminantExpr_real,normalSnellExpr_real,
    normalGgxJointPower]

theorem normalJointDensityExpr_real (env : Nat → ℝ) :
    normalJointDensityExpr.real env=normalGgxJointDensity (env 1) (env 2) (env 0) := by
  simp only [normalJointDensityExpr,Expr.real,exprTwo_real,jointPowerExpr_real,normalGgxJointDensity]

theorem normalJointDensityExpr_range (env : Nat → ℝ) (ha : 0 < env 1) (ha1 : env 1 ≤ 1)
    (he : 0 ≤ env 2) (ht : 0 ≤ env 0 ∧ env 0 ≤ 1) :
    0 ≤ normalJointDensityExpr.real env ∧ normalJointDensityExpr.real env ≤ 2*env 0 := by
  rw [normalJointDensityExpr_real]
  exact normalGgxJointDensity_range _ _ _ ha ha1 he ht

end MtlxSpec.Certified
