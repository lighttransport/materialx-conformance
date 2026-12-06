import MtlxSpec.AlbedoPhysicalExpression
import MtlxSpec.VndfAnisotropicMap
import MtlxSpec.MemoIdealRange

namespace MtlxSpec.Certified
open Binary32 MtlxSpec.Transport

/-- Uniform cell slots: view cosine mu at 0 and isotropic alpha at 1. -/
def albedoViewSinExpr : Expr := .sqrt (.sub exprOne (exprSquare (.var 0)))
def albedoStretchNormExpr : Expr :=
  .sqrt (.add (exprSquare (.mul (.var 1) albedoViewSinExpr)) (exprSquare (.var 0)))
def albedoStretchXExpr : Expr := .divide (.mul (.var 1) albedoViewSinExpr) albedoStretchNormExpr
def albedoStretchZExpr : Expr := .divide (.var 0) albedoStretchNormExpr

noncomputable def albedoView (mu : ℝ) : Vec := ![Real.sqrt (1-mu^2),0,mu]

theorem albedoStretchXExpr_real (env : Nat → ℝ) :
    albedoStretchXExpr.real env =
      normalizedReal (anisoAxes (env 1) (env 1) (albedoView (env 0))) 0 := by
  simp [albedoStretchXExpr,albedoStretchNormExpr,albedoViewSinExpr,Expr.real,
    exprSquare_real,exprOne_real,albedoView,normalizedReal,anisoAxes,dot,pow_two]

theorem albedoStretchZExpr_real (env : Nat → ℝ) :
    albedoStretchZExpr.real env =
      normalizedReal (anisoAxes (env 1) (env 1) (albedoView (env 0))) 2 := by
  simp [albedoStretchZExpr,albedoStretchNormExpr,albedoViewSinExpr,Expr.real,
    exprSquare_real,exprOne_real,albedoView,normalizedReal,anisoAxes,dot,pow_two]

/-- Actual uniform interval producer for the stretched view. Invalid sqrt/divide
ranges reject rather than assuming a point-material certificate. -/
def certifyAlbedoStretch (box : Nat → Enclosure) : Option (Enclosure × Enclosure) := do
  let x ← idealRangeMemo box albedoStretchXExpr
  let z ← idealRangeMemo box albedoStretchZExpr
  some (x,z)

theorem certifyAlbedoStretch_sound (box : Nat → Enclosure) (out : Enclosure × Enclosure)
    (h : certifyAlbedoStretch box = some out) (env : Nat → ℝ)
    (he : ∀ n, (box n).Contains (env n)) :
    out.1.Contains (normalizedReal (anisoAxes (env 1) (env 1) (albedoView (env 0))) 0) ∧
    out.2.Contains (normalizedReal (anisoAxes (env 1) (env 1) (albedoView (env 0))) 2) := by
  unfold certifyAlbedoStretch at h
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  simp only [idealRangeMemo_eq] at hx hz
  have sx := Expr.idealRange_sound albedoStretchXExpr box env he x hx
  have sz := Expr.idealRange_sound albedoStretchZExpr box env he z hz
  rw [albedoStretchXExpr_real] at sx
  rw [albedoStretchZExpr_real] at sz
  exact ⟨sx,sz⟩

/-- Additional slots: cap height uniform at 3, cosine/sine phase at 4/5.
Phase bounds must be produced by a separate certified trig enclosure. -/
def albedoCapZExpr : Expr :=
  .sub (.mul (.sub exprOne (.var 3)) (.add exprOne albedoStretchZExpr)) albedoStretchZExpr

def albedoCapRadiusExpr : Expr := .sqrt (.sub exprOne (exprSquare albedoCapZExpr))

def albedoCapRawExpr (k : Fin 3) : Expr :=
  match k.val with
  | 0 => .add (.mul albedoCapRadiusExpr (.var 4)) albedoStretchXExpr
  | 1 => .mul albedoCapRadiusExpr (.var 5)
  | _ => .mul (.sub exprOne (.var 3)) (.add exprOne albedoStretchZExpr)

theorem albedoCapZExpr_real (env : Nat → ℝ) :
    albedoCapZExpr.real env =
      capZ (normalizedReal (anisoAxes (env 1) (env 1) (albedoView (env 0))) 2) (env 3) := by
  simp only [albedoCapZExpr,Expr.real,exprOne_real,albedoStretchZExpr_real,capZ]

theorem albedoCapRawExpr_real (env : Nat → ℝ) (u : ℝ)
    (hc : env 4 = Real.cos (2*Real.pi*u)) (hs : env 5 = Real.sin (2*Real.pi*u))
    (k : Fin 3) :
    (albedoCapRawExpr k).real env =
      capRaw (normalizedReal (anisoAxes (env 1) (env 1) (albedoView (env 0))))
        (capSample (normalizedReal (anisoAxes (env 1) (env 1) (albedoView (env 0)))) u (env 3)) k := by
  fin_cases k
  · simp [albedoCapRawExpr,albedoCapRadiusExpr,Expr.real,exprOne_real,exprSquare_real,
      albedoCapZExpr_real,albedoStretchXExpr_real,capRaw,capSample,capPoint,hc]
  · simp [albedoCapRawExpr,albedoCapRadiusExpr,Expr.real,exprOne_real,exprSquare_real,
      albedoCapZExpr_real,capRaw,capSample,capPoint,hs,normalizedReal,anisoAxes,albedoView]
  · simp only [albedoCapRawExpr,Expr.real,exprOne_real,albedoStretchZExpr_real,
      capRaw,capSample,capPoint,capZ]
    simp

def albedoHalfRawExpr (k : Fin 3) : Expr :=
  if k.val < 2 then .mul (.var 1) (albedoCapRawExpr k)
  else .ifLE0 (albedoCapRawExpr k) exprZero (albedoCapRawExpr k)

def albedoHalfNormExpr : Expr := .sqrt
  (.add (.add (exprSquare (albedoHalfRawExpr 0)) (exprSquare (albedoHalfRawExpr 1)))
    (exprSquare (albedoHalfRawExpr 2)))

def albedoHalfExpr (k : Fin 3) : Expr := .divide (albedoHalfRawExpr k) albedoHalfNormExpr

theorem albedoHalfRawExpr_real (env : Nat → ℝ) (u : ℝ)
    (hc : env 4 = Real.cos (2*Real.pi*u)) (hs : env 5 = Real.sin (2*Real.pi*u))
    (k : Fin 3) :
    (albedoHalfRawExpr k).real env =
      anisotropicCapRaw (env 1) (env 1) (albedoView (env 0)) u (env 3) k := by
  fin_cases k <;>
    simp [albedoHalfRawExpr,Expr.real,albedoCapRawExpr_real env u hc hs,
      anisotropicCapRaw,capRaw,exprZero_real,max_def]

theorem albedoHalfExpr_real (env : Nat → ℝ) (u : ℝ)
    (hc : env 4 = Real.cos (2*Real.pi*u)) (hs : env 5 = Real.sin (2*Real.pi*u))
    (k : Fin 3) :
    (albedoHalfExpr k).real env =
      anisotropicCapHalf (env 1) (env 1) (albedoView (env 0)) u (env 3) k := by
  simp only [albedoHalfExpr,albedoHalfNormExpr,Expr.real,exprSquare_real,
    albedoHalfRawExpr_real env u hc hs,anisotropicCapHalf,normalizedReal,dot,pow_two]

/-- Full uniform half-vector coordinate producer; unresolved denominators reject. -/
def certifyAlbedoHalf (box : Nat → Enclosure) : Option (Fin 3 → Enclosure) := do
  let x ← idealRangeMemo box (albedoHalfExpr 0)
  let y ← idealRangeMemo box (albedoHalfExpr 1)
  let z ← idealRangeMemo box (albedoHalfExpr 2)
  some ![x,y,z]

theorem certifyAlbedoHalf_sound (box : Nat → Enclosure) (out : Fin 3 → Enclosure)
    (h : certifyAlbedoHalf box = some out) (env : Nat → ℝ)
    (he : ∀ n, (box n).Contains (env n)) (u : ℝ)
    (hc : env 4 = Real.cos (2*Real.pi*u)) (hs : env 5 = Real.sin (2*Real.pi*u)) :
    ∀ k, (out k).Contains
      (anisotropicCapHalf (env 1) (env 1) (albedoView (env 0)) u (env 3) k) := by
  unfold certifyAlbedoHalf at h
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  simp only [idealRangeMemo_eq] at hx hy hz
  intro k
  fin_cases k
  · have h := Expr.idealRange_sound (albedoHalfExpr 0) box env he x hx
    rw [albedoHalfExpr_real env u hc hs 0] at h
    simpa using h
  · have h := Expr.idealRange_sound (albedoHalfExpr 1) box env he y hy
    rw [albedoHalfExpr_real env u hc hs 1] at h
    simpa using h
  · have h := Expr.idealRange_sound (albedoHalfExpr 2) box env he z hz
    rw [albedoHalfExpr_real env u hc hs 2] at h
    simpa using h

end MtlxSpec.Certified
