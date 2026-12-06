import MtlxSpec.AlbedoIsotropicMask

namespace MtlxSpec.Certified
open Real
set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable def isotropicRootRatio (alpha c : ℝ) : ℝ := sqrt (1+alpha^2*(1/c^2-1))

theorem isotropicRootRatio_eq (alpha c : ℝ) (hc : 0 < c) :
    isotropicRootRatio alpha c = isotropicUnitRoot alpha c/c := by
  have he : 1+alpha^2*(1/c^2-1) = (alpha^2+(1-alpha^2)*c^2)/c^2 := by
    field_simp
    <;> ring
  unfold isotropicRootRatio isotropicUnitRoot
  rw [he,Real.sqrt_div' _ (sq_nonneg c),Real.sqrt_sq hc.le]

theorem isotropicUnitRoot_pos (alpha c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    0 < isotropicUnitRoot alpha c := by
  unfold isotropicUnitRoot
  apply Real.sqrt_pos.mpr
  have hh := mul_nonneg (sq_nonneg alpha) (show 0 ≤ 1-c^2 by nlinarith)
  nlinarith [sq_pos_of_pos hc]

/-- Writing Smith masking as one minus a nonnegative loss avoids interval
upper bounds above one merely because numerator/denominator occurrences were
considered independent. The identity itself is exact real arithmetic. -/
theorem isotropicMask_loss_eq (alpha cv cl : ℝ)
    (hv : 0 < cv) (hv1 : cv ≤ 1) (hl : 0 < cl) (hl1 : cl ≤ 1) :
    1-(isotropicRootRatio alpha cl-1)/(isotropicRootRatio alpha cv+isotropicRootRatio alpha cl) =
      isotropicUnitMask alpha cv cl := by
  have hrv := isotropicUnitRoot_pos alpha cv hv hv1
  have hrl := isotropicUnitRoot_pos alpha cl hl hl1
  have hd : 0 < cv*isotropicUnitRoot alpha cl+cl*isotropicUnitRoot alpha cv :=
    add_pos (mul_pos hv hrl) (mul_pos hl hrv)
  rw [isotropicRootRatio_eq alpha cv hv,isotropicRootRatio_eq alpha cl hl]
  unfold isotropicUnitMask
  rw [if_neg (not_le.mpr hl)]
  field_simp [hv.ne',hl.ne',hd.ne']
  <;> ring

noncomputable def isotropicGuardedLossMask (alpha cv cl : ℝ) : ℝ :=
  if cv ≤ 0 then isotropicUnitMask alpha cv cl
  else if cv-1 ≤ 0 then
    if cl ≤ 0 then 0 else if cl-1 ≤ 0 then
      1-(isotropicRootRatio alpha cl-1)/(isotropicRootRatio alpha cv+isotropicRootRatio alpha cl)
    else isotropicUnitMask alpha cv cl
  else isotropicUnitMask alpha cv cl

theorem isotropicGuardedLossMask_eq (alpha cv cl : ℝ) :
    isotropicGuardedLossMask alpha cv cl = isotropicUnitMask alpha cv cl := by
  unfold isotropicGuardedLossMask
  split_ifs with hv hv1 hl hl1 <;> try rfl
  · simp only [isotropicUnitMask,if_pos hl]
  · exact isotropicMask_loss_eq alpha cv cl (lt_of_not_ge hv) (by linarith)
      (lt_of_not_ge hl) (by linarith)

def isotropicRootRatioExpr (alpha c : Expr) : Expr :=
  .sqrt (.add exprOne (.mul (exprSquare alpha) (.sub (.inv (exprSquare c)) exprOne)))

def isotropicLossMaskExpr (base : Nat) : Expr :=
  let cv := Expr.var 6
  let cl := Expr.var (base+2)
  let normal := isotropicUnitMaskExpr base
  let sv := isotropicRootRatioExpr (.var 1) cv
  let sl := isotropicRootRatioExpr (.var 1) cl
  let loss := Expr.sub exprOne (.divide (.sub sl exprOne) (.add sv sl))
  .ifLE0 cv normal (.ifLE0 (.sub cv exprOne)
    (.ifLE0 cl exprZero (.ifLE0 (.sub cl exprOne) loss normal)) normal)

def isotropicLossTransmissionExpr : Expr :=
  .ifLE0 (snellDiscriminantExpr (.var 2) (.var 3)) exprZero (isotropicLossMaskExpr 10)

def isotropicLossJointExpr : Expr :=
  .add (.mul anisotropicFresnelExpr (isotropicLossMaskExpr 7))
    (.mul (.sub exprOne anisotropicFresnelExpr) isotropicLossTransmissionExpr)

theorem isotropicRootRatioExpr_real (alpha c : Expr) (env : Nat → ℝ) :
    (isotropicRootRatioExpr alpha c).real env = isotropicRootRatio (alpha.real env) (c.real env) := by
  simp only [isotropicRootRatioExpr,isotropicRootRatio,Expr.real,exprOne_real,exprSquare_real]

theorem isotropicLossMaskExpr_eq (base : Nat) (env : Nat → ℝ) :
    (isotropicLossMaskExpr base).real env = (isotropicUnitMaskExpr base).real env := by
  have hh : (isotropicLossMaskExpr base).real env = isotropicGuardedLossMask (env 1) (env 6) (env (base+2)) := by
    simp only [isotropicLossMaskExpr,Expr.real,exprOne_real,exprZero_real,
      isotropicUnitMaskExpr_real,isotropicRootRatioExpr_real,isotropicGuardedLossMask]
  rw [hh,isotropicGuardedLossMask_eq,isotropicUnitMaskExpr_real]

theorem isotropicLossTransmissionExpr_eq (env : Nat → ℝ) :
    isotropicLossTransmissionExpr.real env = isotropicTransmissionMaskExpr.real env := by
  change (if (snellDiscriminantExpr (.var 2) (.var 3)).real env ≤ 0 then exprZero.real env
    else (isotropicLossMaskExpr 10).real env) = _
  rw [isotropicLossMaskExpr_eq]
  rfl

theorem isotropicLossJointExpr_eq (env : Nat → ℝ) :
    isotropicLossJointExpr.real env = isotropicJointResponseExpr.real env := by
  change anisotropicFresnelExpr.real env*(isotropicLossMaskExpr 7).real env+
    (exprOne.real env-anisotropicFresnelExpr.real env)*isotropicLossTransmissionExpr.real env = _
  rw [isotropicLossMaskExpr_eq,isotropicLossTransmissionExpr_eq]
  rfl

end MtlxSpec.Certified
