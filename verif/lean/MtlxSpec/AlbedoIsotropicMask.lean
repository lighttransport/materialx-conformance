import MtlxSpec.AlbedoFresnelFloor
import MtlxSpec.AlbedoMeasureIdentity

namespace MtlxSpec.Certified
open MtlxSpec.Transport Real
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Correlated unit-direction root avoids treating outgoing coordinates as
independent intervals in the isotropic material certificate. -/
def isotropicUnitRootExpr (alpha z : Expr) : Expr :=
  .sqrt (.add (exprSquare alpha) (.mul (.sub exprOne (exprSquare alpha)) (exprSquare z)))

def isotropicUnitMaskExpr (base : Nat) : Expr :=
  let alpha := Expr.var 1
  let cv := Expr.var 6
  let cl := Expr.var (base+2)
  let rv := isotropicUnitRootExpr alpha cv
  let rl := isotropicUnitRootExpr alpha cl
  .ifLE0 cl exprZero (.divide (.mul cl (.add cv rv)) (.add (.mul cv rl) (.mul cl rv)))

noncomputable def isotropicUnitRoot (alpha z : ℝ) : ℝ := sqrt (alpha^2+(1-alpha^2)*z^2)
noncomputable def isotropicUnitMask (alpha cv cl : ℝ) : ℝ :=
  if cl ≤ 0 then 0 else cl*(cv+isotropicUnitRoot alpha cv)/
    (cv*isotropicUnitRoot alpha cl+cl*isotropicUnitRoot alpha cv)

theorem isotropicUnitRootExpr_real (alpha z : Expr) (env : Nat → ℝ) :
    (isotropicUnitRootExpr alpha z).real env = isotropicUnitRoot (alpha.real env) (z.real env) := by
  simp only [isotropicUnitRootExpr,isotropicUnitRoot,Expr.real,exprSquare_real,exprOne_real]

theorem isotropicUnitMaskExpr_real (base : Nat) (env : Nat → ℝ) :
    (isotropicUnitMaskExpr base).real env = isotropicUnitMask (env 1) (env 6) (env (base+2)) := by
  simp only [isotropicUnitMaskExpr,isotropicUnitMask,Expr.real,isotropicUnitRootExpr_real,exprZero_real]

theorem anisotropicRoot_isotropic_unit (alpha x y z : ℝ) (hu : x^2+y^2+z^2=1) :
    anisotropicRoot alpha alpha x y z = isotropicUnitRoot alpha z := by
  unfold anisotropicRoot isotropicUnitRoot
  congr 1
  have hh := congrArg (fun q => alpha^2*q) hu
  nlinarith

theorem anisotropicMask_isotropic_unit (alpha vx vy cv lx ly cl : ℝ)
    (hv : vx^2+vy^2+cv^2=1) (hl : lx^2+ly^2+cl^2=1) :
    anisotropicMask alpha alpha vx vy cv lx ly cl = isotropicUnitMask alpha cv cl := by
  unfold anisotropicMask isotropicUnitMask
  rw [anisotropicRoot_isotropic_unit alpha vx vy cv hv,
    anisotropicRoot_isotropic_unit alpha lx ly cl hl]

/-- For strict cap input v<1 the visible half is a unit vector, allowing both
reflected and non-TIR transmitted directions to use the correlated root. -/
theorem albedoCap_directions_unit (mu alpha eta u v : ℝ)
    (hm : 0 < mu) (hm1 : mu ≤ 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    let view := albedoView mu
    let half := anisotropicCapHalf alpha alpha view u v
    dot view view = 1 ∧ dot half half = 1 ∧
    dot (reflected view half) (reflected view half) = 1 ∧
    (0 ≤ 1-eta^2*(1-(dot view half)^2) →
      dot (transmitted eta view half) (transmitted eta view half)=1) := by
  dsimp only
  have hview := albedoView_unit mu hm.le hm1
  have hhalf := (anisotropicCapHalf_visible alpha alpha (albedoView mu) hm u v hv0 hv1).1
  exact ⟨hview,hhalf,reflected_unit _ _ hview hhalf,
    fun hd => transmitted_unit _ _ _ hview hhalf hd⟩

def isotropicTransmissionMaskExpr : Expr :=
  .ifLE0 (snellDiscriminantExpr (.var 2) (.var 3)) exprZero (isotropicUnitMaskExpr 10)

def isotropicJointResponseExpr : Expr :=
  .add (.mul anisotropicFresnelExpr (isotropicUnitMaskExpr 7))
    (.mul (.sub exprOne anisotropicFresnelExpr) isotropicTransmissionMaskExpr)

theorem isotropicTransmissionMaskExpr_real (env : Nat → ℝ) :
    isotropicTransmissionMaskExpr.real env =
      if 1-(env 2)^2*(1-(env 3)^2) ≤ 0 then 0 else (isotropicUnitMaskExpr 10).real env := by
  change (if (snellDiscriminantExpr (.var 2) (.var 3)).real env ≤ 0 then exprZero.real env
    else (isotropicUnitMaskExpr 10).real env) = _
  rw [snellDiscriminantExpr_real,exprZero_real]
  rfl

/-- Correlated cosine-only masks have the same joint ideal response. The TIR
transmission branch is zeroed only where its Fresnel multiplier is exactly zero. -/
theorem isotropicJointResponseExpr_eq (env : Nat → ℝ) (ha : env 0=env 1)
    (hv : (env 4)^2+(env 5)^2+(env 6)^2=1)
    (hr : (env 7)^2+(env 8)^2+(env 9)^2=1)
    (ht : 0 ≤ 1-(env 2)^2*(1-(env 3)^2) → (env 10)^2+(env 11)^2+(env 12)^2=1) :
    isotropicJointResponseExpr.real env = anisotropicJointResponseExpr.real env := by
  have hR : (isotropicUnitMaskExpr 7).real env = (anisotropicMaskExpr 7).real env := by
    rw [isotropicUnitMaskExpr_real,anisotropicMaskExpr_real,ha]
    exact (anisotropicMask_isotropic_unit _ _ _ _ _ _ _ hv hr).symm
  change anisotropicFresnelExpr.real env*(isotropicUnitMaskExpr 7).real env+
      (exprOne.real env-anisotropicFresnelExpr.real env)*isotropicTransmissionMaskExpr.real env =
    anisotropicFresnelExpr.real env*(anisotropicMaskExpr 7).real env+
      (exprOne.real env-anisotropicFresnelExpr.real env)*(anisotropicMaskExpr 10).real env
  rw [exprOne_real,hR,isotropicTransmissionMaskExpr_real]
  by_cases hd : 1-(env 2)^2*(1-(env 3)^2) ≤ 0
  · have hf : anisotropicFresnelExpr.real env = 1 := by
      simp only [anisotropicFresnelExpr,fresnelPowerExpr_real,Expr.real,MtlxSpec.nativeDielectricPowerFresnel]
      exact if_pos hd
    simp only [hf,sub_self,zero_mul,add_zero]
  · have hT : (isotropicUnitMaskExpr 10).real env = (anisotropicMaskExpr 10).real env := by
      rw [isotropicUnitMaskExpr_real,anisotropicMaskExpr_real,ha]
      exact (anisotropicMask_isotropic_unit _ _ _ _ _ _ _ hv (ht (le_of_lt (lt_of_not_ge hd)))).symm
    rw [if_neg hd,hT]

def IsotropicDirections (env : Nat → ℝ) : Prop :=
  env 0=env 1 ∧ (env 4)^2+(env 5)^2+(env 6)^2=1 ∧
  (env 7)^2+(env 8)^2+(env 9)^2=1 ∧
  (0 ≤ 1-(env 2)^2*(1-(env 3)^2) → (env 10)^2+(env 11)^2+(env 12)^2=1)

theorem albedoPhysicalScalars_isotropic (mu alpha eta u v : ℝ)
    (hm : 0 < mu) (hm1 : mu ≤ 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    IsotropicDirections (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha eta u v) u)) := by
  let env := albedoStageEnv (albedoCellEnv mu alpha eta u v) u
  let half := anisotropicCapHalf alpha alpha (albedoView mu) u v
  have hvec : albedoStageHalf env = half := by
    funext k
    fin_cases k <;> rfl
  have hg := albedoCap_directions_unit mu alpha eta u v hm hm1 hv0 hv1
  refine ⟨rfl,?_,?_,?_⟩
  · change (albedoView mu 0)^2+(albedoView mu 1)^2+(albedoView mu 2)^2=1
    simpa only [dot,pow_two] using hg.1
  · change (reflected (albedoView mu) (albedoStageHalf env) 0)^2+
      (reflected (albedoView mu) (albedoStageHalf env) 1)^2+
      (reflected (albedoView mu) (albedoStageHalf env) 2)^2=1
    rw [hvec]
    simpa only [dot,pow_two] using hg.2.2.1
  · intro hd
    change 0 ≤ 1-eta^2*(1-(dot (albedoView mu) (albedoStageHalf env))^2) at hd
    rw [hvec] at hd
    change (transmitted eta (albedoView mu) (albedoStageHalf env) 0)^2+
      (transmitted eta (albedoView mu) (albedoStageHalf env) 1)^2+
      (-(transmitted eta (albedoView mu) (albedoStageHalf env) 2))^2=1
    rw [hvec]
    simpa only [dot,← pow_two,neg_sq] using hg.2.2.2 hd

theorem isotropic_masks_unit (env : Nat → ℝ) (hg : IsotropicDirections env) (hv : 0 < env 6) :
    (0 ≤ (isotropicUnitMaskExpr 7).real env ∧ (isotropicUnitMaskExpr 7).real env ≤ 1) ∧
    (0 ≤ isotropicTransmissionMaskExpr.real env ∧ isotropicTransmissionMaskExpr.real env ≤ 1) := by
  have hR : (isotropicUnitMaskExpr 7).real env = (anisotropicMaskExpr 7).real env := by
    rw [isotropicUnitMaskExpr_real,anisotropicMaskExpr_real,hg.1]
    exact (anisotropicMask_isotropic_unit _ _ _ _ _ _ _ hg.2.1 hg.2.2.1).symm
  constructor
  · rw [hR,anisotropicMaskExpr_real]
    exact anisotropicMask_range _ _ _ _ _ _ _ _ hv
  · rw [isotropicTransmissionMaskExpr_real]
    split_ifs with hd
    · norm_num
    · have hT : (isotropicUnitMaskExpr 10).real env = (anisotropicMaskExpr 10).real env := by
        rw [isotropicUnitMaskExpr_real,anisotropicMaskExpr_real,hg.1]
        exact (anisotropicMask_isotropic_unit _ _ _ _ _ _ _ hg.2.1 (hg.2.2.2 (le_of_lt (lt_of_not_ge hd)))).symm
      rw [hT,anisotropicMaskExpr_real]
      exact anisotropicMask_range _ _ _ _ _ _ _ _ hv

theorem isotropicPreparedJointResponse_real (mu alpha eta u v : ℝ)
    (hm : 0 < mu) (hm1 : mu ≤ 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    (isotropicJointResponseExpr.substitute albedoPreparedScalarExpr).real
      (albedoStageEnv (albedoCellEnv mu alpha eta u v) u) = uniformAlbedoResponse mu alpha eta u v := by
  rw [albedoPreparedExpression_real]
  have hg := albedoPhysicalScalars_isotropic mu alpha eta u v hm hm1 hv0 hv1
  rw [isotropicJointResponseExpr_eq _ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2,
    preparedPhysicalAlbedoResponse_expr]
  rfl

end MtlxSpec.Certified
