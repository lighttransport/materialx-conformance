import MtlxSpec.VndfCapPointFinite
import MtlxSpec.CheckedScaledTransmission

/-! Certificates for the actual stretched-view normalization schedule.
SPEC: MaterialX.PBRSpec.md L319-350
A positive certified rounded length justifies the native normalize guard.
-/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def stretchedViewInput (ax ay : Bits) (view : BitVec3) (i : Nat) : Bits :=
  if i=0 then ax else if i=1 then ay else if i=2 then view.x else if i=3 then view.y else view.z

def stretchedViewRawExpr : ExprVec3 := ⟨.mul (.var 0) (.var 2),.mul (.var 1) (.var 3),.var 4⟩
def stretchedViewLengthExpr : Expr := .sqrt (exprDot3 stretchedViewRawExpr stretchedViewRawExpr)
def stretchedViewExpr : ExprVec3 :=
  let f := Expr.divide exprOne stretchedViewLengthExpr
  ⟨.mul stretchedViewRawExpr.x f,.mul stretchedViewRawExpr.y f,.mul stretchedViewRawExpr.z f⟩
def stretchedViewF32 (ax ay : Bits) (view : BitVec3) : BitVec3 :=
  stretchedViewExpr.f32 (stretchedViewInput ax ay view)

theorem stretchedViewInput_finite (ax ay : Bits) (view : BitVec3)
    (hax : exponent ax<255) (hay : exponent ay<255) (hv : view.Finite) :
    ∀ i, exponent (stretchedViewInput ax ay view i)<255 := by
  unfold BitVec3.Finite at hv
  intro i
  unfold stretchedViewInput
  split_ifs <;> tauto

theorem stretchedViewExpr_real (env : Nat → ℝ) :
    stretchedViewExpr.real env=MtlxSpec.Transport.normalizedReal
      (MtlxSpec.Transport.anisoAxes (env 0) (env 1) ![env 2,env 3,env 4]) := by
  funext i
  fin_cases i <;> simp [stretchedViewExpr,stretchedViewLengthExpr,stretchedViewRawExpr,
    exprDot3,exprOne_real,ExprVec3.real,Expr.real,MtlxSpec.Transport.normalizedReal,
    MtlxSpec.Transport.anisoAxes,MtlxSpec.Transport.dot,div_eq_mul_inv]

theorem stretchedViewExpr_input_real (ax ay : Bits) (view : BitVec3) :
    stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))=
      MtlxSpec.Transport.normalizedReal (MtlxSpec.Transport.anisoAxes (value ax) (value ay)
        ![(value view.x:ℝ),(value view.y:ℝ),(value view.z:ℝ)]) := by
  simpa [stretchedViewInput] using stretchedViewExpr_real (fun i => (value (stretchedViewInput ax ay view i):ℝ))

structure StretchedViewCertificate where
  length : Enclosure
  x : Enclosure
  y : Enclosure
  z : Enclosure

local instance (v : BitVec3) : Decidable v.Finite :=
  inferInstanceAs (Decidable (exponent v.x<255 ∧ exponent v.y<255 ∧ exponent v.z<255))

def certifyStretchedView (ax ay : Bits) (view : BitVec3) : Option StretchedViewCertificate := do
  if exponent ax<255 ∧ exponent ay<255 ∧ view.Finite ∧ 0<value ax ∧ 0<value ay ∧ 0<value view.z then do
    let env := stretchedViewInput ax ay view
    let length ← exactProgramBounds stretchedViewLengthExpr env
    let x ← exactProgramBounds stretchedViewExpr.x env
    let y ← exactProgramBounds stretchedViewExpr.y env
    let z ← exactProgramBounds stretchedViewExpr.z env
    if 0<value length.lower ∧ 0<value z.lower ∧ value (stretchedViewF32 ax ay view).z≤1 ∧
        value x.upper-value x.lower≤1/1048576 ∧ value y.upper-value y.lower≤1/1048576 ∧
        value z.upper-value z.lower≤1/1048576 then some ⟨length,x,y,z⟩ else none
  else none

theorem certifyStretchedView_sources (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) :
    (exponent ax<255 ∧ exponent ay<255 ∧ view.Finite ∧ 0<value ax ∧ 0<value ay ∧ 0<value view.z) ∧
    exactProgramBounds stretchedViewLengthExpr (stretchedViewInput ax ay view)=some out.length ∧
    exactProgramBounds stretchedViewExpr.x (stretchedViewInput ax ay view)=some out.x ∧
    exactProgramBounds stretchedViewExpr.y (stretchedViewInput ax ay view)=some out.y ∧
    exactProgramBounds stretchedViewExpr.z (stretchedViewInput ax ay view)=some out.z ∧
    (0<value out.length.lower ∧ 0<value out.z.lower ∧ value (stretchedViewF32 ax ay view).z≤1 ∧
      value out.x.upper-value out.x.lower≤1/1048576 ∧ value out.y.upper-value out.y.lower≤1/1048576 ∧
      value out.z.upper-value out.z.lower≤1/1048576) := by
  unfold certifyStretchedView at h
  split_ifs at h with hi
  obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hc
  cases Option.some.inj h
  exact ⟨hi,hl,hx,hy,hz,hc⟩

private theorem box_pair_error (box : Enclosure) (a b : ℝ) (ha : box.Contains a) (hb : box.Contains b)
    (hw : value box.upper-value box.lower≤(1:Rat)/1048576) : |a-b|≤1/1048576 := by
  have hwr : (value box.upper:ℝ)-(value box.lower:ℝ)≤1/1048576 := by
    have hr := (Rat.cast_le (K := ℝ)).mpr hw
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hr
  apply abs_le.mpr
  constructor <;> linarith [ha.2.1,ha.2.2,hb.2.1,hb.2.2]

theorem certifyStretchedView_sound (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) :
    (stretchedViewF32 ax ay view).Finite ∧
    0<value (stretchedViewLengthExpr.f32 (stretchedViewInput ax ay view)) ∧
    0<value (stretchedViewF32 ax ay view).z ∧ value (stretchedViewF32 ax ay view).z≤1 ∧
    |(value (stretchedViewF32 ax ay view).x:ℝ)-
      (stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 0|≤1/1048576 ∧
    |(value (stretchedViewF32 ax ay view).y:ℝ)-
      (stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 1|≤1/1048576 ∧
    |(value (stretchedViewF32 ax ay view).z:ℝ)-
      (stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 2|≤1/1048576 := by
  obtain ⟨hi,hl,hx,hy,hz,hc⟩ := certifyStretchedView_sources ax ay view out h
  have hf := stretchedViewInput_finite ax ay view hi.1 hi.2.1 hi.2.2.1
  have sl := exactProgramBounds_sound _ _ hf _ hl
  have sx := exactProgramBounds_sound _ _ hf _ hx
  have sy := exactProgramBounds_sound _ _ hf _ hy
  have sz := exactProgramBounds_sound _ _ hf _ hz
  have hlen : 0<(value (stretchedViewLengthExpr.f32 (stretchedViewInput ax ay view)):ℝ) := by
    have hp : (0:ℝ)<(value out.length.lower:ℝ) := by exact_mod_cast hc.1
    linarith [sl.2.2.2.1]
  have hzlo : 0<(value (stretchedViewExpr.z.f32 (stretchedViewInput ax ay view)):ℝ) := by
    have hp : (0:ℝ)<(value out.z.lower:ℝ) := by exact_mod_cast hc.2.1
    linarith [sz.2.2.2.1]
  have hzhi : (value (stretchedViewExpr.z.f32 (stretchedViewInput ax ay view)):ℝ)≤1 := by
    exact_mod_cast hc.2.2.1
  refine ⟨⟨sx.1,sy.1,sz.1⟩,by exact_mod_cast hlen,by exact_mod_cast hzlo,by exact_mod_cast hzhi,?_,?_,?_⟩
  · exact box_pair_error out.x _ _ sx.2.2 sx.2.1 hc.2.2.2.1
  · exact box_pair_error out.y _ _ sy.2.2 sy.2.1 hc.2.2.2.2.1
  · exact box_pair_error out.z _ _ sz.2.2 sz.2.1 hc.2.2.2.2.2

theorem stretchedViewF32_normalize (ax ay : Bits) (view : BitVec3) :
    stretchedViewF32 ax ay view=
      (stretchedViewRawExpr.f32 (stretchedViewInput ax ay view)).normalizeF32 := rfl

def guardedNormalizeF32 (v : BitVec3) : BitVec3 :=
  if f32LEZero v.lengthF32 then v else v.normalizeF32

theorem certifyStretchedView_guard (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) :
    guardedNormalizeF32 (stretchedViewRawExpr.f32 (stretchedViewInput ax ay view))=stretchedViewF32 ax ay view := by
  have hs := certifyStretchedView_sound ax ay view out h
  obtain ⟨hi,hl,_,_,_,_⟩ := certifyStretchedView_sources ax ay view out h
  have hf := (exactProgramBounds_sound _ _
    (stretchedViewInput_finite ax ay view hi.1 hi.2.1 hi.2.2.1) _ hl).1
  have he : (stretchedViewRawExpr.f32 (stretchedViewInput ax ay view)).lengthF32=
      stretchedViewLengthExpr.f32 (stretchedViewInput ax ay view) := rfl
  unfold guardedNormalizeF32
  rw [he,f32LEZero_finite _ hf]
  simp only [not_le.mpr hs.2.1]
  exact (stretchedViewF32_normalize ax ay view).symm

end MtlxSpec.Certified
