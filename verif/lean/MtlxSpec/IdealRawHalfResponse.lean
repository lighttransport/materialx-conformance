import MtlxSpec.InlineHalfResponse
import MtlxSpec.MemoIdealRange

/-! Normalization-free pointwise ideal response ranges over physical half cells.
SPEC: MaterialX.PBRSpec.md L319-350
Raw transmitted directions are used only under the proved mask-normalization
identity. Discriminant coverage is checked; failed optional ranges reject.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def rawHalfResponseBoxes (ax ay eta : Bits) (view : BitVec3)
    (inc rx ry rz tx ty nz : Enclosure) : AnisotropicResponseBox :=
  ![⟨ax,ax⟩,⟨ay,ay⟩,⟨eta,eta⟩,inc,⟨view.x,view.x⟩,⟨view.y,view.y⟩,⟨view.z,view.z⟩,
    rx,ry,rz,tx,ty,nz]

theorem rawHalfResponseBoxes_contains (ax ay eta : Bits) (view : BitVec3)
    (inc rx ry rz tx ty nz : Enclosure) (c : ℝ) (r t : Vec)
    (ha : exponent ax<255) (hb : exponent ay<255) (he : exponent eta<255) (hv : view.Finite)
    (hc : inc.Contains c) (hr : rx.Contains (r 0) ∧ ry.Contains (r 1) ∧ rz.Contains (r 2))
    (ht : tx.Contains (t 0) ∧ ty.Contains (t 1) ∧ nz.Contains (-(t 2))) :
    ∀ i, (rawHalfResponseBoxes ax ay eta view inc rx ry rz tx ty nz i).Contains
      (preparedIdealResponseScalars ax ay eta view c r t i) := by
  intro i
  fin_cases i
  · exact ⟨⟨ha,ha⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hb,hb⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨he,he⟩,le_rfl,le_rfl⟩
  · exact hc
  · exact ⟨⟨hv.1,hv.1⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hv.2.1,hv.2.1⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hv.2.2,hv.2.2⟩,le_rfl,le_rfl⟩
  · exact hr.1
  · exact hr.2.1
  · exact hr.2.2
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

def idealRawHalfBoxResponseRange (ax ay eta : Bits) (view : BitVec3) (box : HalfCellBox) : Option Enclosure := do
  if exponent ax<255 ∧ exponent ay<255 ∧ exponent eta<255 ∧
      exponent view.x<255 ∧ exponent view.y<255 ∧ exponent view.z<255 ∧ 0<value view.z then do
    let env := halfReflectionBoxEnv box view
    let inc ← idealRangeMemo env outgoingDotExpr
    let disc ← idealRangeMemo env (inlineHalfTransmissionExpr eta outgoingDiscriminantExpr)
    if 0≤value disc.lower then do
      let rx ← idealRangeMemo env (reflectedComponentExpr 0)
      let ry ← idealRangeMemo env (reflectedComponentExpr 1)
      let rz ← idealRangeMemo env (reflectedComponentExpr 2)
      let tx ← idealRangeMemo env (inlineHalfTransmissionExpr eta (transmittedComponentExpr 0))
      let ty ← idealRangeMemo env (inlineHalfTransmissionExpr eta (transmittedComponentExpr 1))
      let tz ← idealRangeMemo env (inlineHalfTransmissionExpr eta (transmittedComponentExpr 2))
      let nz ← rangeNeg tz
      idealResponseRange (responseBoxEnv (rawHalfResponseBoxes ax ay eta view inc rx ry rz tx ty nz))
    else none
  else none

theorem idealRawHalfBoxResponseRange_sound (ax ay eta : Bits) (view : BitVec3) (box : HalfCellBox)
    (out : Enclosure) (h : idealRawHalfBoxResponseRange ax ay eta view box=some out)
    (half : Vec) (hh : ∀ k, (box k).Contains (half k)) :
    out.Contains (anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))+
      anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))) := by
  unfold idealRawHalfBoxResponseRange at h
  split_ifs at h with hf
  obtain ⟨inc,hi,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨disc,hd,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hg
  obtain ⟨rx,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ry,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨rz,hz,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨tx,htx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ty,hty,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨tz,htz,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨nz,hnz,h⟩ := bindSome_exists _ _ _ h
  simp only [idealRangeMemo_eq] at hi hd hx hy hz htx hty htz
  have hv : view.Finite := ⟨hf.2.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2.1⟩
  have henv := halfReflectionRealEnv_contains box view half hv hh
  have hinc := Expr.idealRange_sound _ _ _ henv _ hi
  have hdisc := Expr.idealRange_sound _ _ _ henv _ hd
  have heq : (inlineHalfTransmissionExpr eta outgoingDiscriminantExpr).real (halfReflectionRealEnv half view)=
      1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2) := by
    rw [inlineHalfTransmissionExpr_real,outgoingDiscriminantExpr_real]
    rfl
  rw [heq] at hdisc
  have hnon : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2) :=
    (by exact_mod_cast hg : (0:ℝ)≤(value disc.lower:ℝ)).trans hdisc.2.1
  rw [outgoingDotExpr_half_real] at hinc
  have hrx := Expr.idealRange_sound _ _ _ henv _ hx
  have hry := Expr.idealRange_sound _ _ _ henv _ hy
  have hrz := Expr.idealRange_sound _ _ _ henv _ hz
  have hreflect0 : (reflectedComponentExpr 0).real (halfReflectionRealEnv half view)=
      reflected view.realVector half 0 := reflectedComponentExpr_half_real half view 0
  rw [hreflect0] at hrx
  have hreflect1 : (reflectedComponentExpr 1).real (halfReflectionRealEnv half view)=
      reflected view.realVector half 1 := reflectedComponentExpr_half_real half view 1
  rw [hreflect1] at hry
  have hreflect2 : (reflectedComponentExpr 2).real (halfReflectionRealEnv half view)=
      reflected view.realVector half 2 := reflectedComponentExpr_half_real half view 2
  rw [hreflect2] at hrz
  have htxr := Expr.idealRange_sound _ _ _ henv _ htx
  have htyr := Expr.idealRange_sound _ _ _ henv _ hty
  have htzr := Expr.idealRange_sound _ _ _ henv _ htz
  have htrans0 : (inlineHalfTransmissionExpr eta (transmittedComponentExpr 0)).real
      (halfReflectionRealEnv half view)=transmitted (value eta) view.realVector half 0 :=
    inlineRawTransmission_real eta half view 0 hnon
  rw [htrans0] at htxr
  have htrans1 : (inlineHalfTransmissionExpr eta (transmittedComponentExpr 1)).real
      (halfReflectionRealEnv half view)=transmitted (value eta) view.realVector half 1 :=
    inlineRawTransmission_real eta half view 1 hnon
  rw [htrans1] at htyr
  have htrans2 : (inlineHalfTransmissionExpr eta (transmittedComponentExpr 2)).real
      (halfReflectionRealEnv half view)=transmitted (value eta) view.realVector half 2 :=
    inlineRawTransmission_real eta half view 2 hnon
  rw [htrans2] at htzr
  have hn := rangeNeg_sound _ _ _ htzr hnz
  have hboxes := rawHalfResponseBoxes_contains ax ay eta view inc rx ry rz tx ty nz _ _ _
    hf.1 hf.2.1 hf.2.2.1 hv hinc ⟨hrx,hry,hrz⟩ ⟨htxr,htyr,hn⟩
  have hout := idealResponseRange_sound _ out
    (preparedResponseRealEnv (preparedIdealResponseScalars ax ay eta view (dot view.realVector half)
      (reflected view.realVector half) (transmitted (value eta) view.realVector half)))
    (fun i => hboxes ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)
    (by change (0:ℝ)<(value view.z:ℝ);exact_mod_cast hf.2.2.2.2.2.2) h
  change out.Contains (anisotropicJointResponseExpr.real (preparedResponseRealEnv
    (preparedIdealResponseScalars ax ay eta view (dot view.realVector half)
      (reflected view.realVector half) (transmitted (value eta) view.realVector half)))) at hout
  rw [← preparedJointResponse_normalized] at hout
  exact hout

def idealRawVndfResponseRange (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat) : Option IntegralBounds := do
  let half ← certifyIdealVndfHalfCell ax ay view a b c d
  let out ← idealRawHalfBoxResponseRange ax ay eta view (idealHalfCellBox half.half)
  some ⟨value out.lower,value out.upper⟩

theorem idealRawVndfResponseRange_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IntegralBounds) (h : idealRawVndfResponseRange ax ay eta view a b c d=some out) :
    RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d out := by
  unfold idealRawVndfResponseRange at h
  obtain ⟨half,hh,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  intro u hu v hv
  exact (idealRawHalfBoxResponseRange_sound ax ay eta view _ r hr _
    (certifyIdealVndfHalfCell_sound ax ay view a b c d half hh u v hu hv)).2

end MtlxSpec.Certified
