import MtlxSpec.EnergyAnisotropic
import MtlxSpec.FiniteBranchPower

/-! Prepared local-direction power for a strict anisotropic single-scattering
path. This is a conditional transport component, not a proposal or area PDF. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- Slots: ax,ay,eta,view-dot-half, Vx,Vy,Vz, Rx,Ry,Rz, Tx,Ty,Tz.
Outgoing Z slots are positive only on the accepted branch hemisphere. -/
abbrev AnisotropicPowerScalars := Fin 13 → Bits

def anisotropicRootExpr (base : Nat) : Expr :=
  .sqrt (.add (.add (exprSquare (.mul (.var 0) (.var base)))
    (exprSquare (.mul (.var 1) (.var (base+1))))) (exprSquare (.var (base+2))))

def anisotropicMaskExpr (base : Nat) : Expr :=
  let cv := Expr.var 6
  let cl := Expr.var (base+2)
  let rv := anisotropicRootExpr 4
  let rl := anisotropicRootExpr base
  .ifLE0 cl exprZero (.divide (.mul cl (.add cv rv)) (.add (.mul cv rl) (.mul cl rv)))

def anisotropicFresnelExpr : Expr := fresnelPowerExpr (.var 2) (.var 3)
def anisotropicReflectionPowerExpr : Expr := .mul anisotropicFresnelExpr (anisotropicMaskExpr 7)
def anisotropicTransmissionPowerExpr : Expr :=
  .mul (.sub exprOne anisotropicFresnelExpr) (anisotropicMaskExpr 10)

def anisotropicPowerEnv (values : AnisotropicPowerScalars) (i : Nat) : Bits := values ⟨i%13,Nat.mod_lt _ (by norm_num)⟩
def anisotropicPowerF32 (expr : Expr) (values : AnisotropicPowerScalars) : Bits := expr.f32 (anisotropicPowerEnv values)

noncomputable def anisotropicRoot (ax ay x y z : ℝ) : ℝ := Real.sqrt ((ax*x)^2+(ay*y)^2+z^2)
noncomputable def anisotropicMask (ax ay vx vy cv lx ly cl : ℝ) : ℝ :=
  if cl≤0 then 0 else
    cl*(cv+anisotropicRoot ax ay vx vy cv)/
      (cv*anisotropicRoot ax ay lx ly cl+cl*anisotropicRoot ax ay vx vy cv)

theorem anisotropicRoot_ge (ax ay x y z : ℝ) (hz : 0≤z) : z≤anisotropicRoot ax ay x y z := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (ax*x),sq_nonneg (ay*y)]

theorem anisotropicMask_range (ax ay vx vy cv lx ly cl : ℝ) (hv : 0<cv) :
    0≤anisotropicMask ax ay vx vy cv lx ly cl ∧ anisotropicMask ax ay vx vy cv lx ly cl≤1 := by
  unfold anisotropicMask
  split_ifs with hl
  · norm_num
  · have hc : 0<cl := lt_of_not_ge hl
    have rv := anisotropicRoot_ge ax ay vx vy cv hv.le
    have rl := anisotropicRoot_ge ax ay lx ly cl hc.le
    have hd : 0<cv*anisotropicRoot ax ay lx ly cl+cl*anisotropicRoot ax ay vx vy cv := by
      nlinarith [mul_pos hv hc]
    refine ⟨div_nonneg (mul_nonneg hc.le (by linarith)) hd.le,(div_le_one hd).mpr ?_⟩
    nlinarith

theorem anisotropicMask_smithVisibleFraction (ax ay vx vy cv lx ly cl : ℝ)
    (hv : 0<cv) (hl : 0<cl) :
    anisotropicMask ax ay vx vy cv lx ly cl=
      MtlxSpec.smithVisibleFraction (MtlxSpec.anisotropicSmithLambda ax ay vx vy cv)
        (MtlxSpec.anisotropicSmithLambda ax ay lx ly cl) := by
  have rv := anisotropicRoot_ge ax ay vx vy cv hv.le
  have rl := anisotropicRoot_ge ax ay lx ly cl hl.le
  have hd : cv*anisotropicRoot ax ay lx ly cl+cl*anisotropicRoot ax ay vx vy cv≠0 := by
    have hp : 0<cv*anisotropicRoot ax ay lx ly cl+cl*anisotropicRoot ax ay vx vy cv := by nlinarith [mul_pos hv hl]
    exact hp.ne'
  let v := anisotropicRoot ax ay vx vy cv
  let l := anisotropicRoot ax ay lx ly cl
  change (if cl≤0 then 0 else cl*(cv+v)/(cv*l+cl*v))=
    (1+(v/cv-1)/2)/(1+(v/cv-1)/2+(l/cl-1)/2)
  rw [if_neg (not_le.mpr hl)]
  have hn : 1+(v/cv-1)/2=(cv+v)/(2*cv) := by field_simp;ring
  have hden : 1+(v/cv-1)/2+(l/cl-1)/2=(cv*l+cl*v)/(2*cv*cl) := by field_simp;ring
  rw [hden,hn]
  field_simp [hv.ne',hl.ne',hd]
  <;> ring

theorem anisotropicMask_isotropic_normal (alpha lx ly cl : ℝ)
    (hunit : lx^2+ly^2+cl^2=1) :
    anisotropicMask alpha alpha 0 0 1 lx ly cl=lightRtGgxSmithG1 alpha cl := by
  by_cases hc : cl≤0
  · simp [anisotropicMask,lightRtGgxSmithG1,hc]
  · have hxy : lx^2+ly^2=1-cl^2 := by linarith
    have hr : (alpha*lx)^2+(alpha*ly)^2+cl^2=alpha^2+(1-alpha^2)*cl^2 := by
      calc
        _ = alpha^2*(lx^2+ly^2)+cl^2 := by ring
        _ = _ := by rw [hxy];ring
    simp only [anisotropicMask,if_neg hc,anisotropicRoot,mul_zero,zero_pow,zero_add,one_pow,Real.sqrt_one,
      lightRtGgxSmithG1]
    rw [hr]
    norm_num <;> ring

theorem anisotropicRoot_scale (ax ay x y z scale : ℝ) (hs : 0≤scale) :
    anisotropicRoot ax ay (scale*x) (scale*y) (scale*z)=scale*anisotropicRoot ax ay x y z := by
  have hq : (ax*(scale*x))^2+(ay*(scale*y))^2+(scale*z)^2=
      scale^2*((ax*x)^2+(ay*y)^2+z^2) := by ring
  unfold anisotropicRoot
  rw [hq,Real.sqrt_mul (sq_nonneg scale),Real.sqrt_sq hs]

theorem anisotropicMask_scale (ax ay vx vy cv lx ly cl sv sl : ℝ)
    (hv : 0<cv) (hsv : 0<sv) (hsl : 0<sl) :
    anisotropicMask ax ay (sv*vx) (sv*vy) (sv*cv) (sl*lx) (sl*ly) (sl*cl)=
      anisotropicMask ax ay vx vy cv lx ly cl := by
  by_cases hc : cl≤0
  · have hscaled : sl*cl≤0 := mul_nonpos_of_nonneg_of_nonpos hsl.le hc
    simp only [anisotropicMask,if_pos hc,if_pos hscaled]
  · have hscaled : ¬sl*cl≤0 := not_le.mpr (mul_pos hsl (lt_of_not_ge hc))
    simp only [anisotropicMask,if_neg hc,if_neg hscaled,
      anisotropicRoot_scale _ _ _ _ _ _ hsv.le,anisotropicRoot_scale _ _ _ _ _ _ hsl.le]
    have hn : (sl*cl)*(sv*cv+sv*anisotropicRoot ax ay vx vy cv)=
        (sv*sl)*(cl*(cv+anisotropicRoot ax ay vx vy cv)) := by ring
    have hd : (sv*cv)*(sl*anisotropicRoot ax ay lx ly cl)+(sl*cl)*(sv*anisotropicRoot ax ay vx vy cv)=
        (sv*sl)*(cv*anisotropicRoot ax ay lx ly cl+cl*anisotropicRoot ax ay vx vy cv) := by ring
    rw [hn,hd]
    exact mul_div_mul_left _ _ (mul_ne_zero hsv.ne' hsl.ne')

theorem anisotropicRootExpr_real (base : Nat) (env : Nat → ℝ) :
    (anisotropicRootExpr base).real env=anisotropicRoot (env 0) (env 1) (env base) (env (base+1)) (env (base+2)) := by
  simp [anisotropicRootExpr,anisotropicRoot,exprSquare_real,Expr.real]

theorem anisotropicMaskExpr_real (base : Nat) (env : Nat → ℝ) :
    (anisotropicMaskExpr base).real env=anisotropicMask (env 0) (env 1) (env 4) (env 5) (env 6)
      (env base) (env (base+1)) (env (base+2)) := by
  simp only [anisotropicMaskExpr,Expr.real,exprZero_real,anisotropicRootExpr_real,anisotropicMask]

theorem anisotropicPowerExpr_real_budget (env : Nat → ℝ) (he : 0≤env 2) (hc : 0≤env 3) (hv : 0<env 6) :
    0≤anisotropicReflectionPowerExpr.real env ∧ 0≤anisotropicTransmissionPowerExpr.real env ∧
      anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env≤1 := by
  have hf := MtlxSpec.nativeDielectricPowerFresnel_range (env 2) (env 3) he hc
  have hr := anisotropicMask_range (env 0) (env 1) (env 4) (env 5) (env 6) (env 7) (env 8) (env 9) hv
  have ht := anisotropicMask_range (env 0) (env 1) (env 4) (env 5) (env 6) (env 10) (env 11) (env 12) hv
  have hb := MtlxSpec.dielectric_fraction_budget _ _ _ hf hr ht
  simpa only [anisotropicReflectionPowerExpr,anisotropicTransmissionPowerExpr,Expr.real,exprOne_real,
    anisotropicFresnelExpr,fresnelPowerExpr_real,anisotropicMaskExpr_real] using hb

end MtlxSpec.Certified
