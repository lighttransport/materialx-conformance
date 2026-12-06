import MtlxSpec.AlbedoUniformGeometry
import MtlxSpec.InlineHalfTransmission

namespace MtlxSpec.Certified
open Binary32 MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Second-stage slots: mu, alpha, eta, followed by the checked half vector.
Separating stages avoids duplicating the cap normalization in every response
expression. All operations still use the sound interval evaluator. -/
def albedoStageViewExpr (k : Fin 3) : Expr :=
  match k.val with
  | 0 => albedoViewSinExpr
  | 1 => exprZero
  | _ => .var 0

def albedoIncidenceExpr : Expr :=
  .add (.mul albedoViewSinExpr (.var 3)) (.mul (.var 0) (.var 5))

def albedoReflectedExpr (k : Fin 3) : Expr :=
  .sub (.mul (.mul exprTwo albedoIncidenceExpr) (.var (3+k.val))) (albedoStageViewExpr k)

def albedoDiscriminantExpr : Expr :=
  .sub exprOne (.mul (exprSquare (.var 2)) (.sub exprOne (exprSquare albedoIncidenceExpr)))

def albedoSnellRootExpr : Expr :=
  .sqrt (.ifLE0 albedoDiscriminantExpr exprZero albedoDiscriminantExpr)

def albedoTransmittedExpr (k : Fin 3) : Expr :=
  .sub (.mul (.sub (.mul (.var 2) albedoIncidenceExpr) albedoSnellRootExpr)
    (.var (3+k.val))) (.mul (.var 2) (albedoStageViewExpr k))

/-- Full geometric preparation for the physical joint response. Transmission
uses its raw direction; the Smith ratio is invariant under positive normalization.
The Snell root clamps a nonpositive discriminant to zero, agreeing with total
real sqrt and allowing wholly TIR boxes to use their actual response. -/
def albedoPreparedScalarExpr (i : Nat) : Expr :=
  match i with
  | 0 | 1 => .var 1
  | 2 => .var 2
  | 3 => albedoIncidenceExpr
  | 4 => albedoStageViewExpr 0
  | 5 => albedoStageViewExpr 1
  | 6 => albedoStageViewExpr 2
  | 7 => albedoReflectedExpr 0
  | 8 => albedoReflectedExpr 1
  | 9 => albedoReflectedExpr 2
  | 10 => albedoTransmittedExpr 0
  | 11 => albedoTransmittedExpr 1
  | 12 => .neg (albedoTransmittedExpr 2)
  | _ => exprZero

def albedoPreparedJointExpr : Expr :=
  anisotropicJointResponseExpr.substitute albedoPreparedScalarExpr

noncomputable def albedoStageHalf (env : Nat → ℝ) : Vec := ![env 3,env 4,env 5]

noncomputable def albedoPhysicalScalars (env : Nat → ℝ) (i : Nat) : ℝ :=
  let v := albedoView (env 0)
  let h := albedoStageHalf env
  let r := reflected v h
  let t := transmitted (env 2) v h
  match i with
  | 0 | 1 => env 1
  | 2 => env 2
  | 3 => dot v h
  | 4 => v 0
  | 5 => v 1
  | 6 => v 2
  | 7 => r 0
  | 8 => r 1
  | 9 => r 2
  | 10 => t 0
  | 11 => t 1
  | 12 => -t 2
  | _ => 0

theorem albedoIncidenceExpr_real (env : Nat → ℝ) :
    albedoIncidenceExpr.real env = dot (albedoView (env 0)) (albedoStageHalf env) := by
  simp [albedoIncidenceExpr,albedoViewSinExpr,Expr.real,exprOne_real,exprSquare_real,
    albedoView,albedoStageHalf,dot]

theorem albedoStageViewExpr_real (env : Nat → ℝ) (k : Fin 3) :
    (albedoStageViewExpr k).real env = albedoView (env 0) k := by
  fin_cases k <;> simp [albedoStageViewExpr,albedoViewSinExpr,Expr.real,
    exprOne_real,exprSquare_real,exprZero_real,albedoView]

theorem albedoReflectedExpr_real (env : Nat → ℝ) (k : Fin 3) :
    (albedoReflectedExpr k).real env = reflected (albedoView (env 0)) (albedoStageHalf env) k := by
  fin_cases k <;> simp [albedoReflectedExpr,Expr.real,exprTwo_real,
    albedoIncidenceExpr_real,albedoStageViewExpr_real,reflected,albedoStageHalf]

theorem albedoTransmittedExpr_real (env : Nat → ℝ) (k : Fin 3) :
    (albedoTransmittedExpr k).real env =
      transmitted (env 2) (albedoView (env 0)) (albedoStageHalf env) k := by
  have hs : albedoSnellRootExpr.real env = Real.sqrt (albedoDiscriminantExpr.real env) := by
    simp only [albedoSnellRootExpr,Expr.real,exprZero_real]
    split_ifs with hd
    · simp [Real.sqrt_eq_zero_of_nonpos hd]
    · rfl
  fin_cases k <;> simp [albedoTransmittedExpr,hs,albedoDiscriminantExpr,Expr.real,
    exprOne_real,exprSquare_real,albedoIncidenceExpr_real,albedoStageViewExpr_real,
    transmitted,snellScale,snellRoot,albedoStageHalf]

theorem albedoPreparedScalarExpr_real (env : Nat → ℝ) (i : Nat) :
    (albedoPreparedScalarExpr i).real env = albedoPhysicalScalars env i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals simp [albedoPreparedScalarExpr,albedoPhysicalScalars,
    Expr.real,exprZero_real,albedoIncidenceExpr_real,albedoStageViewExpr_real,
    albedoReflectedExpr_real,albedoTransmittedExpr_real]

theorem albedoPreparedJointExpr_real (env : Nat → ℝ) :
    albedoPreparedJointExpr.real env = preparedPhysicalAlbedoResponse (albedoPhysicalScalars env) := by
  unfold albedoPreparedJointExpr
  rw [Expr.substitute_real]
  simp only [albedoPreparedScalarExpr_real,preparedPhysicalAlbedoResponse_expr]

theorem albedoPreparedExpression_real (expr : Expr) (env : Nat → ℝ) :
    (expr.substitute albedoPreparedScalarExpr).real env = expr.real (albedoPhysicalScalars env) := by
  rw [Expr.substitute_real]
  simp only [albedoPreparedScalarExpr_real]

/-- Preserve the common Fresnel weight across both lobes. Independent interval
products lose this dependency and can return upper=1 even on fine UV partitions. -/
def albedoStageMaskRange (base : Nat) (box : Nat → Enclosure) : Enclosure :=
  match idealRangeMemo box ((anisotropicMaskExpr base).substitute albedoPreparedScalarExpr) with
  | none => idealUnitInterval
  | some r => intersectIdealEnclosures r idealUnitInterval

theorem albedoStageMaskRange_sound (base : Nat) (box : Nat → Enclosure) (env : Nat → ℝ)
    (he : ∀ n, (box n).Contains (env n)) (hm : 0 < env 0) :
    (albedoStageMaskRange base box).Contains ((anisotropicMaskExpr base).real (albedoPhysicalScalars env)) := by
  have hv : 0 < albedoPhysicalScalars env 6 := hm
  have hu : idealUnitInterval.Contains ((anisotropicMaskExpr base).real (albedoPhysicalScalars env)) := by
    rw [anisotropicMaskExpr_real]
    exact idealUnitInterval_contains _ (anisotropicMask_range _ _ _ _ _ _ _ _ hv)
  unfold albedoStageMaskRange
  cases h : idealRangeMemo box ((anisotropicMaskExpr base).substitute albedoPreparedScalarExpr) with
  | none => exact hu
  | some r =>
    rw [idealRangeMemo_eq] at h
    have hr := Expr.idealRange_sound _ box env he r h
    rw [albedoPreparedExpression_real] at hr
    exact intersectIdealEnclosures_sound _ _ _ hr hu

def albedoStageResponseRange (box : Nat → Enclosure) : Option Enclosure := do
  if 0 < value (box 0).lower then
    let f ← idealRangeMemo box (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr)
    idealEndpointResponseRange f (albedoStageMaskRange 7 box) (albedoStageMaskRange 10 box)
  else idealRangeMemo box albedoPreparedJointExpr

theorem albedoStageResponseRange_sound (box : Nat → Enclosure) (env : Nat → ℝ)
    (he : ∀ n, (box n).Contains (env n)) (out : Enclosure)
    (h : albedoStageResponseRange box = some out) :
    out.Contains (preparedPhysicalAlbedoResponse (albedoPhysicalScalars env)) := by
  unfold albedoStageResponseRange at h
  split_ifs at h with hm
  · have hm0 : 0 < env 0 := lt_of_lt_of_le (by exact_mod_cast hm) (he 0).2.1
    obtain ⟨f,hf,h⟩ := bindSome_exists _ _ _ h
    rw [idealRangeMemo_eq] at hf
    have hfr := Expr.idealRange_sound _ box env he f hf
    rw [albedoPreparedExpression_real] at hfr
    have hr := albedoStageMaskRange_sound 7 box env he hm0
    have ht := albedoStageMaskRange_sound 10 box env he hm0
    have hs := idealEndpointResponseRange_sound _ _ _ out _ _ _ hfr hr ht h
    simpa only [← preparedPhysicalAlbedoResponse_expr,anisotropicJointResponseExpr,
      anisotropicReflectionPowerExpr,anisotropicTransmissionPowerExpr,Expr.real,exprOne_real] using hs
  · rw [idealRangeMemo_eq] at h
    have hr := Expr.idealRange_sound _ box env he out h
    rwa [albedoPreparedJointExpr_real] at hr

def albedoStageBox (box : Nat → Enclosure) (half : Fin 3 → Enclosure) (i : Nat) : Enclosure :=
  match i with
  | 3 => half 0
  | 4 => half 1
  | 5 => half 2
  | _ => box i

noncomputable def albedoStageEnv (env : Nat → ℝ) (u : ℝ) (i : Nat) : ℝ :=
  let h := anisotropicCapHalf (env 1) (env 1) (albedoView (env 0)) u (env 3)
  match i with
  | 3 => h 0
  | 4 => h 1
  | 5 => h 2
  | _ => env i

/-- Checked uniform parameter/sample box to actual physical response enclosure.
No supplied numerical leaf bound enters this producer. -/
def certifyAlbedoResponse (box : Nat → Enclosure) : Option Enclosure := do
  let half ← certifyAlbedoHalf box
  albedoStageResponseRange (albedoStageBox box half)

theorem certifyAlbedoResponse_sound (box : Nat → Enclosure) (out : Enclosure)
    (h : certifyAlbedoResponse box = some out) (env : Nat → ℝ)
    (he : ∀ n, (box n).Contains (env n)) (u : ℝ)
    (hc : env 4 = Real.cos (2*Real.pi*u)) (hs : env 5 = Real.sin (2*Real.pi*u)) :
    out.Contains (preparedPhysicalAlbedoResponse (albedoPhysicalScalars (albedoStageEnv env u))) := by
  unfold certifyAlbedoResponse at h
  obtain ⟨half,hh,h⟩ := bindSome_exists _ _ _ h
  have hhalf := certifyAlbedoHalf_sound box half hh env he u hc hs
  have henv : ∀ i, (albedoStageBox box half i).Contains (albedoStageEnv env u i) := by
    intro i
    rcases i with _ | _ | _ | _ | _ | _ | i
    all_goals first | exact he _ | exact hhalf 0 | exact hhalf 1 | exact hhalf 2
  exact albedoStageResponseRange_sound (albedoStageBox box half) (albedoStageEnv env u) henv out h

end MtlxSpec.Certified
