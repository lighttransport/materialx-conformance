import MtlxSpec.HalfCellResponse

/-! Automatic common half boxes for real UV cells and finite grid samples.
SPEC: MaterialX.PBRSpec.md L319-350
The producer may reject; width and rejected-region accounting are separate.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def vndfCellVariationQ (c : DirectionCell2DCertificate) (i0 i1 j0 j1 : Nat) : Rat :=
  6*capCellVariationQ (((i1-i0:Nat):Rat)/16777216) (((j1-j0:Nat):Rat)/16777216)
    c.cap.radialMargin/(1-(j1:Rat)/16777216)
def vndfCellTubeRadiusQ (c : DirectionCell2DCertificate) (i0 i1 j0 j1 : Nat) : Rat :=
  2*c.error+vndfCellVariationQ c i0 i1 j0 j1

private theorem uniform24_real (i : Nat) (hi : i<16777216) :
    (value (uniform24Bits i):ℝ)=(i:ℝ)/16777216 := by
  rw [(uniform24Bits_spec i).2,Nat.mod_eq_of_lt hi]
  push_cast
  rfl

theorem vndfCell_ideal_variation (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (c : DirectionCell2DCertificate) (hc : certifyDirectionCell2D ax ay view i0 i1 j0 j1=some c)
    (u v : ℝ) (hu : (i0:ℝ)/16777216 ≤ u ∧ u ≤ (i1:ℝ)/16777216)
    (hv : (j0:ℝ)/16777216 ≤ v ∧ v ≤ (j1:ℝ)/16777216) (k : Fin 3) :
    |anisotropicCapHalf (value ax) (value ay) view.realVector u v k-
      anisotropicCapHalf (value ax) (value ay) view.realVector
        (value (uniform24Bits i0)) (value (uniform24Bits j0)) k| ≤
      (vndfCellVariationQ c i0 i1 j0 j1:ℝ) := by
  have hs := certifyDirectionCell2D_sources ax ay view i0 i1 j0 j1 c hc
  have hp := (certifyStretchedView_sources ax ay view c.stretched hs.2.2.2.2.1).1
  have hcap : CapCellAccepted (value c.stretched.z.lower) (value c.stretched.z.upper) j0 j1
      c.cap.heightBound c.cap.radialMargin := of_decide_eq_true hs.2.2.2.2.2
  have hjMax := hcap.2.2.2.1
  have hj0 : j0<16777216 := by have hh:=hcap.2.2.1;omega
  have hi0 : i0<16777216 := by omega
  have hvz : 0<view.realVector 2 := by
    change 0<(value view.z:ℝ)
    exact_mod_cast hp.2.2.2.2.2
  have ha : (0:Rat) ≤ value ax ∧ value ax ≤ 1 := ⟨hp.2.2.2.1.le,hs.1⟩
  have hb : (0:Rat) ≤ value ay ∧ value ay ≤ 1 := ⟨hp.2.2.2.2.1.le,hs.2.1⟩
  have hm := checkedCapCell_sampler_margins ax ay view c.stretched hs.2.2.2.2.1 j0 j1
    c.cap.heightBound c.cap.radialMargin hs.2.2.2.2.2 i0 j0 le_rfl hcap.2.2.1
  have heq : exactStretchedView ax ay view=normalizedReal (anisoAxes (value ax) (value ay) view.realVector) :=
    stretchedViewExpr_input_real ax ay view
  have hmargin := hm.2.1
  change (c.cap.radialMargin:ℝ) ≤ Real.sqrt (1-(capZ (exactStretchedView ax ay view 2) (value (uniform24Bits j0)))^2) at hmargin
  rw [heq] at hmargin
  have hiOrder : i0 ≤ i1 := hs.2.2.1
  have hjOrder : j0 ≤ j1 := hcap.2.2.1
  have hvMax : (j1:ℝ)/16777216<1 := by
    have hh : (j1:ℝ)+64 ≤ 16777216 := by exact_mod_cast hjMax
    linarith
  have huWidth : |u-(value (uniform24Bits i0):ℝ)| ≤ ((i1-i0:Nat):ℝ)/16777216 := by
    rw [uniform24_real i0 hi0,Nat.cast_sub hiOrder,abs_of_nonneg (by linarith : 0 ≤ u-(i0:ℝ)/16777216)]
    linarith [hu.2]
  have hvWidth : |v-(value (uniform24Bits j0):ℝ)| ≤ ((j1-j0:Nat):ℝ)/16777216 := by
    rw [uniform24_real j0 hj0,Nat.cast_sub hjOrder,abs_of_nonneg (by linarith : 0 ≤ v-(j0:ℝ)/16777216)]
    linarith [hv.2]
  have he := anisotropicCapHalf_cell_variation ax ay view.realVector hvz ha hb u v
    (value (uniform24Bits i0)) (value (uniform24Bits j0))
    (((i1-i0:Nat):ℝ)/16777216) (((j1-j0:Nat):ℝ)/16777216)
    c.cap.radialMargin ((j1:ℝ)/16777216)
    ⟨(by positivity : (0:ℝ) ≤ (j0:ℝ)/16777216).trans hv.1,hv.2⟩
    ⟨by exact_mod_cast (uniform24Bits_range j0).1,by rw [uniform24_real j0 hj0];exact div_le_div_of_nonneg_right (by exact_mod_cast hjOrder) (by norm_num)⟩
    hvMax huWidth hvWidth hm.1 hmargin k
  simpa [vndfCellVariationQ,capCellVariationQ] using he

theorem vndfCell_anchor_ideal_error (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (c : DirectionCell2DCertificate) (hc : certifyDirectionCell2D ax ay view i0 i1 j0 j1=some c)
    (u v : ℝ) (hu : (i0:ℝ)/16777216 ≤ u ∧ u ≤ (i1:ℝ)/16777216)
    (hv : (j0:ℝ)/16777216 ≤ v ∧ v ≤ (j1:ℝ)/16777216) (k : Fin 3) :
    |anisotropicCapHalf (value ax) (value ay) view.realVector u v k-
      (verifiedVndfHalfF32 ax ay view (uniform24Bits i0) (uniform24Bits j0)).realVector k| ≤
      (c.error:ℝ)+(vndfCellVariationQ c i0 i1 j0 j1:ℝ) := by
  have hs := certifyDirectionCell2D_sources ax ay view i0 i1 j0 j1 c hc
  have hp : CapCellAccepted (value c.stretched.z.lower) (value c.stretched.z.upper) j0 j1
      c.cap.heightBound c.cap.radialMargin := of_decide_eq_true hs.2.2.2.2.2
  have hf := certifyDirectionCell2D_sound ax ay view i0 i1 j0 j1 c hc i0 j0 le_rfl hs.2.2.1 le_rfl hp.2.2.1 k
  have he := vndfCell_ideal_variation ax ay view i0 i1 j0 j1 c hc u v hu hv k
  have hfa : |anisotropicCapHalf (value ax) (value ay) view.realVector
      (value (uniform24Bits i0)) (value (uniform24Bits j0)) k-
      (verifiedVndfHalfF32 ax ay view (uniform24Bits i0) (uniform24Bits j0)).realVector k| ≤ (c.error:ℝ) := by
    simpa [BitVec3.realVector,abs_sub_comm] using hf
  have hh := (abs_sub_le _ _ _).trans (add_le_add he hfa)
  linarith

theorem vndfCell_error_nonneg (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (c : DirectionCell2DCertificate) (hc : certifyDirectionCell2D ax ay view i0 i1 j0 j1=some c) : 0 ≤ (c.error:ℝ) := by
  have hs := certifyDirectionCell2D_sources ax ay view i0 i1 j0 j1 c hc
  have hp : CapCellAccepted (value c.stretched.z.lower) (value c.stretched.z.upper) j0 j1
      c.cap.heightBound c.cap.radialMargin := of_decide_eq_true hs.2.2.2.2.2
  exact (abs_nonneg _).trans (certifyDirectionCell2D_sound ax ay view i0 i1 j0 j1 c hc i0 j0
    le_rfl hs.2.2.1 le_rfl hp.2.2.1 0)

theorem vndfCell_finite_tube (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (c : DirectionCell2DCertificate) (hc : certifyDirectionCell2D ax ay view i0 i1 j0 j1=some c)
    (i j : Nat) (hi : i0 ≤ i ∧ i ≤ i1) (hj : j0 ≤ j ∧ j ≤ j1) (k : Fin 3) :
    |(verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector k-
      (verifiedVndfHalfF32 ax ay view (uniform24Bits i0) (uniform24Bits j0)).realVector k| ≤
      (vndfCellTubeRadiusQ c i0 i1 j0 j1:ℝ) := by
  have hs := certifyDirectionCell2D_sources ax ay view i0 i1 j0 j1 c hc
  have hp : CapCellAccepted (value c.stretched.z.lower) (value c.stretched.z.upper) j0 j1
      c.cap.heightBound c.cap.radialMargin := of_decide_eq_true hs.2.2.2.2.2
  have iMax : i<16777216 := by omega
  have jMax : j<16777216 := by have hh:=hp.2.2.2.1;omega
  have hu : (i0:ℝ)/16777216 ≤ (value (uniform24Bits i):ℝ) ∧ (value (uniform24Bits i):ℝ) ≤ (i1:ℝ)/16777216 := by
    rw [uniform24_real i iMax]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi.1) (by norm_num),div_le_div_of_nonneg_right (by exact_mod_cast hi.2) (by norm_num)⟩
  have hv : (j0:ℝ)/16777216 ≤ (value (uniform24Bits j):ℝ) ∧ (value (uniform24Bits j):ℝ) ≤ (j1:ℝ)/16777216 := by
    rw [uniform24_real j jMax]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hj.1) (by norm_num),div_le_div_of_nonneg_right (by exact_mod_cast hj.2) (by norm_num)⟩
  have he := certifyDirectionCell2D_sound ax ay view i0 i1 j0 j1 c hc i j hi.1 hi.2 hj.1 hj.2 k
  have ha := vndfCell_anchor_ideal_error ax ay view i0 i1 j0 j1 c hc
    (value (uniform24Bits i)) (value (uniform24Bits j)) hu hv k
  have ht := (abs_sub_le _ _ _).trans (add_le_add he ha)
  simpa [vndfCellTubeRadiusQ,BitVec3.realVector,add_assoc,two_mul] using ht

theorem vndfCell_samples_finite (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (c : DirectionCell2DCertificate) (hc : certifyDirectionCell2D ax ay view i0 i1 j0 j1=some c)
    (i j : Nat) (hi : i0 ≤ i ∧ i ≤ i1) (hj : j0 ≤ j ∧ j ≤ j1) :
    (verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).Finite := by
  have hs := certifyDirectionCell2D_sources ax ay view i0 i1 j0 j1 c hc
  have hp : CapCellAccepted (value c.stretched.z.lower) (value c.stretched.z.upper) j0 j1
      c.cap.heightBound c.cap.radialMargin := of_decide_eq_true hs.2.2.2.2.2
  have hb := hp.2.2.2.1
  exact certifiedVndfHalf_bulk_finite ax ay view c.stretched hs.2.2.2.2.1 hs.1 hs.2.1 i j
    (by omega) (by omega) (by omega)

structure VndfHalfBoxCertificate where
  direction : DirectionCell2DCertificate
  box : HalfCellBox

def certifyVndfHalfBox (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat) : Option VndfHalfBoxCertificate := do
  let c ← certifyDirectionCell2D ax ay view i0 i1 j0 j1
  let anchor := verifiedVndfHalfF32 ax ay view (uniform24Bits i0) (uniform24Bits j0)
  let radius := vndfCellTubeRadiusQ c i0 i1 j0 j1
  let x ← scalarTubeBox anchor.x radius
  let y ← scalarTubeBox anchor.y radius
  let z ← scalarTubeBox anchor.z radius
  some ⟨c,![x,y,z]⟩

theorem certifyVndfHalfBox_real (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (out : VndfHalfBoxCertificate) (h : certifyVndfHalfBox ax ay view i0 i1 j0 j1=some out)
    (u v : ℝ) (hu : (i0:ℝ)/16777216 ≤ u ∧ u ≤ (i1:ℝ)/16777216)
    (hv : (j0:ℝ)/16777216 ≤ v ∧ v ≤ (j1:ℝ)/16777216) :
    ∀ k, (out.box k).Contains (anisotropicCapHalf (value ax) (value ay) view.realVector u v k) := by
  unfold certifyVndfHalfBox at h
  obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have he := fun k => vndfCell_anchor_ideal_error ax ay view i0 i1 j0 j1 c hc u v hu hv k
  have hF := vndfCell_error_nonneg ax ay view i0 i1 j0 j1 c hc
  have ht : ∀ k, |anisotropicCapHalf (value ax) (value ay) view.realVector u v k-
      (verifiedVndfHalfF32 ax ay view (uniform24Bits i0) (uniform24Bits j0)).realVector k| ≤
      (vndfCellTubeRadiusQ c i0 i1 j0 j1:ℝ) := by
    intro k
    have hh := he k
    simp only [vndfCellTubeRadiusQ,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
    linarith
  intro k
  fin_cases k
  · exact scalarTubeBox_sound _ _ x hx _ (ht 0)
  · exact scalarTubeBox_sound _ _ y hy _ (ht 1)
  · exact scalarTubeBox_sound _ _ z hz _ (ht 2)

theorem certifyVndfHalfBox_f32 (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (out : VndfHalfBoxCertificate) (h : certifyVndfHalfBox ax ay view i0 i1 j0 j1=some out)
    (i j : Nat) (hi : i0 ≤ i ∧ i ≤ i1) (hj : j0 ≤ j ∧ j ≤ j1) :
    (verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).Finite ∧
    ∀ k, (out.box k).Contains ((verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector k) := by
  unfold certifyVndfHalfBox at h
  obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have ht := fun k => vndfCell_finite_tube ax ay view i0 i1 j0 j1 c hc i j hi hj k
  refine ⟨vndfCell_samples_finite ax ay view i0 i1 j0 j1 c hc i j hi hj,?_⟩
  intro k
  fin_cases k
  · exact scalarTubeBox_sound _ _ x hx _ (ht 0)
  · exact scalarTubeBox_sound _ _ y hy _ (ht 1)
  · exact scalarTubeBox_sound _ _ z hz _ (ht 2)

structure VndfResponseCellCertificate where
  half : VndfHalfBoxCertificate
  response : HalfResponseCellCertificate

def certifyVndfResponseCell (ax ay eta : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat) :
    Option VndfResponseCellCertificate := do
  let half ← certifyVndfHalfBox ax ay view i0 i1 j0 j1
  let response ← certifyHalfResponseCell half.box view ax ay eta
  some ⟨half,response⟩

noncomputable def vndfCellRealPower (ax ay eta : Bits) (view : BitVec3) (u v : ℝ) : ℝ :=
  let h := anisotropicCapHalf (value ax) (value ay) view.realVector u v
  let env := preparedResponseRealEnv (halfCellIdealScalars ax ay eta view h)
  anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env

def vndfCellFinitePower (ax ay eta : Bits) (view : BitVec3) (i j : Nat) : Bits :=
  anisotropicJointResponseExpr.f32 (anisotropicPowerEnv (halfCellFiniteScalars ax ay eta view
    (verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j))))

theorem certifyVndfResponseCell_real (ax ay eta : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (out : VndfResponseCellCertificate) (h : certifyVndfResponseCell ax ay eta view i0 i1 j0 j1=some out)
    (u v : ℝ) (hu : (i0:ℝ)/16777216 ≤ u ∧ u ≤ (i1:ℝ)/16777216)
    (hv : (j0:ℝ)/16777216 ≤ v ∧ v ≤ (j1:ℝ)/16777216) :
    out.response.response.joint.Contains (vndfCellRealPower ax ay eta view u v) := by
  unfold certifyVndfResponseCell at h
  obtain ⟨half,hh,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨response,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact halfResponseCell_real half.box view ax ay eta response hr _
    (certifyVndfHalfBox_real ax ay view i0 i1 j0 j1 half hh u v hu hv)

theorem certifyVndfResponseCell_f32 (ax ay eta : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (out : VndfResponseCellCertificate) (h : certifyVndfResponseCell ax ay eta view i0 i1 j0 j1=some out)
    (i j : Nat) (hi : i0 ≤ i ∧ i ≤ i1) (hj : j0 ≤ j ∧ j ≤ j1) :
    exponent (vndfCellFinitePower ax ay eta view i j)<255 ∧
    out.response.response.joint.Contains (value (vndfCellFinitePower ax ay eta view i j):ℝ) := by
  unfold certifyVndfResponseCell at h
  obtain ⟨half,hh,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨response,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hs := certifyVndfHalfBox_f32 ax ay view i0 i1 j0 j1 half hh i j hi hj
  exact halfResponseCell_f32 half.box view ax ay eta response hr _ hs.1 hs.2

end MtlxSpec.Certified
