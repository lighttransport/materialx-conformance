import MtlxSpec.IdealSquareExpr
import MtlxSpec.IdealPositiveMask
import MtlxSpec.VndfPartition

/-! Ideal-only response boxes with proved hemisphere-mask reserves.
SPEC: MaterialX.PBRSpec.md L319-350
If a mask interval is unresolved its proved [0,1] range is weighted by the
certified Fresnel factor. This is not a finite execution error reserve.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def idealUnitInterval : Enclosure := ⟨0,oneBits⟩
theorem idealUnitInterval_contains (x : ℝ) (hx : 0≤x ∧ x≤1) : idealUnitInterval.Contains x := by
  norm_num [idealUnitInterval,Enclosure.Contains,Enclosure.Finite,oneBits_value,oneBits,
    exponent,magnitude,value,toRat,sign,magnitudeRat,pow2] at *
  exact hx

def idealMaskedPowerRange (weight : Expr) (base : Nat) (w : Enclosure) (box : Nat → Enclosure) : Option Enclosure := do
  let cap ← rangeMul w idealUnitInterval
  match (Expr.mul weight (anisotropicMaskExpr base)).idealRange box with
  | some out => some (intersectIdealEnclosures out cap)
  | none => some cap

theorem idealMaskedPowerRange_sound (weight : Expr) (base : Nat) (w out : Enclosure)
    (box : Nat → Enclosure) (env : Nat → ℝ) (he : ∀ i, (box i).Contains (env i))
    (hw : w.Contains (weight.real env)) (hv : 0<env 6)
    (h : idealMaskedPowerRange weight base w box=some out) :
    out.Contains ((Expr.mul weight (anisotropicMaskExpr base)).real env) := by
  unfold idealMaskedPowerRange at h
  obtain ⟨cap,hcap,h⟩ := bindSome_exists _ _ _ h
  have hm := anisotropicMask_range (env 0) (env 1) (env 4) (env 5) (env 6)
    (env base) (env (base+1)) (env (base+2)) hv
  have hmask : idealUnitInterval.Contains ((anisotropicMaskExpr base).real env) := by
    rw [anisotropicMaskExpr_real]
    exact idealUnitInterval_contains _ hm
  have hcapr := rangeMul_sound _ _ _ _ _ hw hmask hcap
  cases hr : (Expr.mul weight (anisotropicMaskExpr base)).idealRange box with
  | some r =>
    simp only [hr] at h
    cases Option.some.inj h
    exact intersectIdealEnclosures_sound _ _ _ (Expr.idealRange_sound _ _ _ he _ hr) hcapr
  | none =>
    simp only [hr] at h
    cases Option.some.inj h
    exact hcapr

def idealBaseMaskRange (base : Nat) (box : Nat → Enclosure) : Enclosure :=
  match (anisotropicMaskExpr base).idealRange box with
  | some r => intersectIdealEnclosures r idealUnitInterval
  | none => idealUnitInterval

theorem idealBaseMaskRange_sound (base : Nat) (box : Nat → Enclosure) (env : Nat → ℝ)
    (he : ∀ i, (box i).Contains (env i)) (hv : 0<env 6) :
    (idealBaseMaskRange base box).Contains ((anisotropicMaskExpr base).real env) := by
  have hm : idealUnitInterval.Contains ((anisotropicMaskExpr base).real env) := by
    rw [anisotropicMaskExpr_real]
    exact idealUnitInterval_contains _ (anisotropicMask_range _ _ _ _ _ _ _ _ hv)
  unfold idealBaseMaskRange
  cases h : (anisotropicMaskExpr base).idealRange box with
  | none => exact hm
  | some r => exact intersectIdealEnclosures_sound _ _ _ (Expr.idealRange_sound _ _ _ he _ h) hm

def idealMaskRange (base : Nat) (box : Nat → Enclosure) : Enclosure :=
  let baseline := idealBaseMaskRange base box
  match idealPositiveMaskRange base box with
  | none => baseline
  | some r => intersectIdealEnclosures baseline r

theorem idealMaskRange_sound (base : Nat) (box : Nat → Enclosure) (env : Nat → ℝ)
    (he : ∀ i, (box i).Contains (env i)) (hv : 0<env 6) :
    (idealMaskRange base box).Contains ((anisotropicMaskExpr base).real env) := by
  have hb := idealBaseMaskRange_sound base box env he hv
  unfold idealMaskRange
  cases h : idealPositiveMaskRange base box with
  | none => exact hb
  | some r => exact intersectIdealEnclosures_sound _ _ _ hb (idealPositiveMaskRange_sound base box env he r h)

theorem idealMaskRange_subset (base : Nat) (box : Nat → Enclosure) :
    value (idealBaseMaskRange base box).lower≤value (idealMaskRange base box).lower ∧
    value (idealMaskRange base box).upper≤value (idealBaseMaskRange base box).upper := by
  unfold idealMaskRange
  split
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨le_upperBits_left _ _,lowerBits_le_left _ _⟩

theorem hull_contains_convex (a b : Enclosure) (r t f : ℝ)
    (hr : a.Contains r) (ht : b.Contains t) (hf : 0≤f ∧ f≤1) :
    (hull a b).Contains (f*r+(1-f)*t) := by
  have hrl := hull_contains_left a b r hr ht.1
  have htr := hull_contains_right a b t hr.1 ht
  refine ⟨hull_finite a b hr.1 ht.1,?_,?_⟩
  · nlinarith [mul_nonneg hf.1 (sub_nonneg.mpr hrl.2.1),
      mul_nonneg (sub_nonneg.mpr hf.2) (sub_nonneg.mpr htr.2.1)]
  · nlinarith [mul_nonneg hf.1 (sub_nonneg.mpr hrl.2.2),
      mul_nonneg (sub_nonneg.mpr hf.2) (sub_nonneg.mpr htr.2.2)]

def idealUnitConvexResponseRange (f joint : Enclosure) (box : Nat → Enclosure) : Enclosure :=
  if 0≤value f.lower ∧ value f.upper≤1 then
    intersectIdealEnclosures joint (hull (idealBaseMaskRange 7 box) (idealBaseMaskRange 10 box))
  else joint

theorem idealUnitConvexResponseRange_sound (f joint : Enclosure) (box : Nat → Enclosure)
    (env : Nat → ℝ) (he : ∀ i, (box i).Contains (env i)) (hv : 0<env 6)
    (hf : f.Contains (anisotropicFresnelExpr.real env))
    (hj : joint.Contains (anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env)) :
    (idealUnitConvexResponseRange f joint box).Contains
      (anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env) := by
  unfold idealUnitConvexResponseRange
  split_ifs with hp
  · have hfl : (0:ℝ)≤(value f.lower:ℝ) := by exact_mod_cast hp.1
    have hfu : (value f.upper:ℝ)≤1 := by exact_mod_cast hp.2
    have hc := hull_contains_convex _ _ _ _ _ (idealBaseMaskRange_sound 7 box env he hv)
      (idealBaseMaskRange_sound 10 box env he hv) ⟨hfl.trans hf.2.1,hf.2.2.trans hfu⟩
    exact intersectIdealEnclosures_sound _ _ _ hj (by
      simpa only [anisotropicReflectionPowerExpr,anisotropicTransmissionPowerExpr,Expr.real,exprOne_real] using hc)
  · exact hj

def idealFixedWeightRange (weight : Bits) (r t : Enclosure) : Option Enclosure := do
  let w ← rangePoint weight
  let one ← rangePoint oneBits
  let complement ← rangeSub one w
  let wr ← rangeMul w r
  let wt ← rangeMul complement t
  rangeAdd wr wt

theorem idealFixedWeightRange_sound (weight : Bits) (r t out : Enclosure) (x y : ℝ)
    (hr : r.Contains x) (ht : t.Contains y) (h : idealFixedWeightRange weight r t=some out) :
    out.Contains ((value weight:ℝ)*x+(1-(value weight:ℝ))*y) := by
  unfold idealFixedWeightRange at h
  obtain ⟨w,hw,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨one,ho,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨wr,hwr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨wt,hwt,h⟩ := bindSome_exists _ _ _ h
  have hwrange := (rangePoint_sound _ _ hw).2
  have hone : one.Contains 1 := by simpa only [oneBits_value,Rat.cast_one] using (rangePoint_sound _ _ ho).2
  have hcrange := rangeSub_sound _ _ _ _ _ hone hwrange hc
  exact rangeAdd_sound _ _ _ _ _ (rangeMul_sound _ _ _ _ _ hwrange hr hwr)
    (rangeMul_sound _ _ _ _ _ hcrange ht hwt) h

def idealEndpointResponseRange (f r t : Enclosure) : Option Enclosure := do
  let l ← idealFixedWeightRange f.lower r t
  let u ← idealFixedWeightRange f.upper r t
  some (hull l u)

theorem idealEndpointResponseRange_sound (f r t out : Enclosure) (w x y : ℝ)
    (hf : f.Contains w) (hr : r.Contains x) (ht : t.Contains y)
    (h : idealEndpointResponseRange f r t=some out) : out.Contains (w*x+(1-w)*y) := by
  unfold idealEndpointResponseRange at h
  obtain ⟨l,hl,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨u,hu,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hleft := idealFixedWeightRange_sound _ _ _ _ x y hr ht hl
  have hright := idealFixedWeightRange_sound _ _ _ _ x y hr ht hu
  have hb := hull_contains_left l u _ hleft hright.1
  have he := hull_contains_right l u _ hleft.1 hright
  refine ⟨hull_finite l u hleft.1 hright.1,?_,?_⟩
  · by_cases hxy : x≤y
    · nlinarith [mul_nonneg (sub_nonneg.mpr hf.2.2) (sub_nonneg.mpr hxy),he.2.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hf.2.1) (sub_nonneg.mpr (le_of_not_ge hxy)),hb.2.1]
  · by_cases hxy : x≤y
    · nlinarith [mul_nonneg (sub_nonneg.mpr hf.2.1) (sub_nonneg.mpr hxy),hb.2.2]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hf.2.2) (sub_nonneg.mpr (le_of_not_ge hxy)),he.2.2]

def idealConvexResponseRange (f joint : Enclosure) (box : Nat → Enclosure) : Enclosure :=
  let baseline := idealUnitConvexResponseRange f joint box
  if 0≤value f.lower ∧ value f.upper≤1 then
    match idealEndpointResponseRange f (idealMaskRange 7 box) (idealMaskRange 10 box) with
    | some r => intersectIdealEnclosures baseline r
    | none => baseline
  else baseline

theorem idealConvexResponseRange_sound (f joint : Enclosure) (box : Nat → Enclosure)
    (env : Nat → ℝ) (he : ∀ i, (box i).Contains (env i)) (hv : 0<env 6)
    (hf : f.Contains (anisotropicFresnelExpr.real env))
    (hj : joint.Contains (anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env)) :
    (idealConvexResponseRange f joint box).Contains
      (anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env) := by
  have hb := idealUnitConvexResponseRange_sound f joint box env he hv hf hj
  unfold idealConvexResponseRange
  split_ifs
  · cases h : idealEndpointResponseRange f (idealMaskRange 7 box) (idealMaskRange 10 box) with
    | none => exact hb
    | some r =>
      have hs := idealEndpointResponseRange_sound _ _ _ _ _ _ _ hf
        (idealMaskRange_sound 7 box env he hv) (idealMaskRange_sound 10 box env he hv) h
      exact intersectIdealEnclosures_sound _ _ _ hb (by
        simpa only [anisotropicReflectionPowerExpr,anisotropicTransmissionPowerExpr,Expr.real,exprOne_real] using hs)
  · exact hb

theorem idealConvexResponseRange_subset (f joint : Enclosure) (box : Nat → Enclosure) :
    value (idealUnitConvexResponseRange f joint box).lower≤value (idealConvexResponseRange f joint box).lower ∧
    value (idealConvexResponseRange f joint box).upper≤value (idealUnitConvexResponseRange f joint box).upper := by
  unfold idealConvexResponseRange
  split_ifs
  · split
    · exact ⟨le_upperBits_left _ _,lowerBits_le_left _ _⟩
    · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨le_rfl,le_rfl⟩

def idealBaseResponseRange (box : Nat → Enclosure) : Option Enclosure := do
  let f ← anisotropicFresnelExpr.idealRange box
  let one ← rangePoint oneBits
  let t ← rangeSub one f
  let r ← idealMaskedPowerRange anisotropicFresnelExpr 7 f box
  let tr ← idealMaskedPowerRange (.sub exprOne anisotropicFresnelExpr) 10 t box
  let joint ← rangeAdd r tr
  some (idealUnitConvexResponseRange f joint box)

theorem idealBaseResponseRange_sound (box : Nat → Enclosure) (out : Enclosure) (env : Nat → ℝ)
    (he : ∀ i, (box i).Contains (env i)) (hv : 0<env 6)
    (h : idealBaseResponseRange box=some out) :
    out.Contains (anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env) := by
  unfold idealBaseResponseRange at h
  obtain ⟨f,hf,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨one,ho,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨t,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨tr,htr,h⟩ := bindSome_exists _ _ _ h
  have hfr := Expr.idealRange_sound _ _ _ he _ hf
  have hone : one.Contains 1 := by simpa only [oneBits_value,Rat.cast_one] using (rangePoint_sound _ _ ho).2
  have hcomp := rangeSub_sound _ _ _ _ _ hone hfr ht
  have hrr := idealMaskedPowerRange_sound _ _ _ _ _ _ he hfr hv hr
  have htrr := idealMaskedPowerRange_sound _ _ _ _ _ _ he (by simpa only [Expr.real,exprOne_real] using hcomp) hv htr
  obtain ⟨joint,hjoint,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact idealUnitConvexResponseRange_sound f joint box env he hv hfr
    (rangeAdd_sound _ _ _ _ _ hrr htrr hjoint)

def idealResponseRange (box : Nat → Enclosure) : Option Enclosure := do
  let f ← anisotropicFresnelExpr.idealRange box
  let one ← rangePoint oneBits
  let t ← rangeSub one f
  let r ← idealMaskedPowerRange anisotropicFresnelExpr 7 f box
  let tr ← idealMaskedPowerRange (.sub exprOne anisotropicFresnelExpr) 10 t box
  let joint ← rangeAdd r tr
  some (idealConvexResponseRange f joint box)

theorem idealResponseRange_sound (box : Nat → Enclosure) (out : Enclosure) (env : Nat → ℝ)
    (he : ∀ i, (box i).Contains (env i)) (hv : 0<env 6)
    (h : idealResponseRange box=some out) :
    out.Contains (anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env) := by
  unfold idealResponseRange at h
  obtain ⟨f,hf,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨one,ho,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨t,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨tr,htr,h⟩ := bindSome_exists _ _ _ h
  have hfr := Expr.idealRange_sound _ _ _ he _ hf
  have hone : one.Contains 1 := by simpa only [oneBits_value,Rat.cast_one] using (rangePoint_sound _ _ ho).2
  have hcomp := rangeSub_sound _ _ _ _ _ hone hfr ht
  have hrr := idealMaskedPowerRange_sound _ _ _ _ _ _ he hfr hv hr
  have htrr := idealMaskedPowerRange_sound _ _ _ _ _ _ he (by simpa only [Expr.real,exprOne_real] using hcomp) hv htr
  obtain ⟨joint,hjoint,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact idealConvexResponseRange_sound f joint box env he hv hfr
    (rangeAdd_sound _ _ _ _ _ hrr htrr hjoint)

theorem idealResponseRange_keeps_base (box : Nat → Enclosure) (baseline : Enclosure)
    (h : idealBaseResponseRange box=some baseline) :
    ∃ out, idealResponseRange box=some out ∧ value baseline.lower≤value out.lower ∧ value out.upper≤value baseline.upper := by
  unfold idealBaseResponseRange at h
  obtain ⟨f,hf,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨one,ho,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨t,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨tr,htr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨joint,hjoint,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  refine ⟨idealConvexResponseRange f joint box,?_,idealConvexResponseRange_subset f joint box⟩
  unfold idealResponseRange
  simp only [Option.bind_eq_bind,Option.bind_some,hf,ho,ht,hr,htr,hjoint]

theorem idealGeometryResponse_inputs (box : HalfCellBox) (view : BitVec3) (ax ay eta : Bits)
    (geometry : HalfTransmissionCellCertificate) (negativeZ : Enclosure)
    (hax : exponent ax<255) (hay : exponent ay<255)
    (hg0 : certifyHalfTransmissionCell box view eta=some geometry)
    (hn0 : rangeNeg geometry.z=some negativeZ) (half : Vec)
    (hh : ∀ k, (box k).Contains (half k)) :
    ∀ i, (outgoingResponseBox ax ay eta view geometry negativeZ i).Contains
      (halfCellIdealScalars ax ay eta view half i) := by
  have hg := certifyHalfTransmissionCell_sources box view eta geometry hg0
  have hgr := certifyHalfReflectionCell_sources box view geometry.reflection hg.2.1
  have hr := halfReflectionCell_real box view geometry.reflection hg.2.1 half hh
  have ht := halfTransmissionCell_real box view eta geometry hg0 half hh
  have hn := rangeNeg_sound _ _ _ ht.2.2 hn0
  intro i
  fin_cases i <;> dsimp only [outgoingResponseBox,halfCellIdealScalars,preparedIdealResponseScalars]
  · exact ⟨⟨hax,hax⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hay,hay⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hg.1,hg.1⟩,le_rfl,le_rfl⟩
  · exact hr.1
  · exact ⟨⟨hgr.1.1,hgr.1.1⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hgr.1.2.1,hgr.1.2.1⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hgr.1.2.2,hgr.1.2.2⟩,le_rfl,le_rfl⟩
  · exact hr.2.1
  · exact hr.2.2.1
  · exact hr.2.2.2
  · exact ht.1
  · exact ht.2.1
  · exact hn

def idealHalfResponseLeafRange (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat) : Option IntegralBounds := do
  if exponent ax<255 ∧ exponent ay<255 then do
    let half ← certifyIdealVndfHalfCell ax ay view a b c d
    let g ← certifyHalfTransmissionCell (idealHalfCellBox half.half) view eta
    let nz ← rangeNeg g.z
    let out ← idealResponseRange (responseBoxEnv (outgoingResponseBox ax ay eta view g nz))
    some ⟨value out.lower,value out.upper⟩
  else none

theorem idealHalfResponseLeafRange_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IntegralBounds) (h : idealHalfResponseLeafRange ax ay eta view a b c d=some out) :
    RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d out := by
  unfold idealHalfResponseLeafRange at h
  split_ifs at h with hf
  obtain ⟨half,hh,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨g,hg,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨nz,hn,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  intro u hu v hv
  have hb := certifyIdealVndfHalfCell_sound ax ay view a b c d half hh u v hu hv
  have he := idealGeometryResponse_inputs _ view ax ay eta g nz hf.1 hf.2 hg hn _ hb
  have hgs := certifyHalfTransmissionCell_sources _ view eta g hg
  have hview := (certifyHalfReflectionCell_sources _ view g.reflection hgs.2.1).1
  have hvs := certifyStretchedView_sources ax ay view half.stretched (by
    unfold certifyIdealVndfHalfCell at hh
    obtain ⟨s,hs,hh⟩ := bindSome_exists _ _ _ hh
    obtain ⟨c,hc,hh⟩ := bindSome_exists _ _ _ hh
    obtain ⟨h,hp,hh⟩ := bindSome_exists _ _ _ hh
    cases Option.some.inj hh
    exact hs)
  have hp : (0:ℝ)<(value view.z:ℝ) := by exact_mod_cast hvs.1.2.2.2.2.2
  have hj := idealResponseRange_sound _ r
    (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v)))
    (fun i => he ⟨i%13,Nat.mod_lt _ (by norm_num)⟩) hp hr
  exact hj.2

end MtlxSpec.Certified
