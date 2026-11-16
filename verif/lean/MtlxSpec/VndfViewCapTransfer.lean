import MtlxSpec.VndfStretchedView

/-! Propagation from the certified rounded view to the exact stretched-view cap.
SPEC: MaterialX.PBRSpec.md L319-350 -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable def exactStretchedView (ax ay : Bits) (view : BitVec3) : MtlxSpec.Transport.Vec :=
  stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))

noncomputable def exactViewCapHeight (ax ay : Bits) (view : BitVec3) (j : Nat) : ℝ :=
  MtlxSpec.Transport.capZ (exactStretchedView ax ay view 2) (value (uniform24Bits j))

theorem capZ_view_lipschitz (s t u : ℝ) (hu0 : 0≤u) (hu1 : u≤1) :
    |MtlxSpec.Transport.capZ s u-MtlxSpec.Transport.capZ t u|≤|s-t| := by
  have hid : MtlxSpec.Transport.capZ s u-MtlxSpec.Transport.capZ t u= -u*(s-t) := by
    unfold MtlxSpec.Transport.capZ
    ring
  rw [hid,abs_mul,abs_neg,abs_of_nonneg hu0]
  exact (mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)).trans_eq (one_mul _)

theorem certifiedStretchedZ_properties (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) :
    (0<exactStretchedView ax ay view 2 ∧ exactStretchedView ax ay view 2≤1) ∧
    UnitF32 (stretchedViewF32 ax ay view).z ∧
    |(value (stretchedViewF32 ax ay view).z:ℝ)-exactStretchedView ax ay view 2|≤1/1048576 := by
  obtain ⟨hi,_,_,_,_,_⟩ := certifyStretchedView_sources ax ay view out h
  obtain ⟨hv,hLen,hZ,hZhi,hx,hy,hz⟩ := certifyStretchedView_sound ax ay view out h
  have hvz : (0:ℝ)<(value view.z:ℝ) := by exact_mod_cast hi.2.2.2.2.2
  have he : exactStretchedView ax ay view=
      MtlxSpec.Transport.normalizedReal (MtlxSpec.Transport.anisoAxes (value ax) (value ay)
        ![(value view.x:ℝ),(value view.y:ℝ),(value view.z:ℝ)]) := stretchedViewExpr_input_real ax ay view
  have hraw : 0<(MtlxSpec.Transport.anisoAxes (value ax) (value ay)
      ![(value view.x:ℝ),(value view.y:ℝ),(value view.z:ℝ)]) 2 := by simpa using hvz
  have hp := MtlxSpec.Transport.normalizedReal_z_pos _ hraw
  have hunit := MtlxSpec.Transport.normalizedReal_unit _ (MtlxSpec.Transport.dot_self_pos_of_z _ hraw)
  refine ⟨⟨?_,?_⟩,⟨hv.2.2,hZ.le,hZhi⟩,hz⟩
  · rw [he];exact hp
  · rw [he];exact MtlxSpec.Transport.view_z_le_one _ hunit

theorem exactViewCapHeight_range (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (j : Nat) :
    -1≤exactViewCapHeight ax ay view j ∧ exactViewCapHeight ax ay view j≤1 := by
  have hs := (certifiedStretchedZ_properties ax ay view out h).1
  have hu := uniform24Bits_range j
  have hu0 : (0:ℝ)≤(value (uniform24Bits j):ℝ) := by exact_mod_cast hu.1
  have hu1 : (value (uniform24Bits j):ℝ)<1 := by exact_mod_cast hu.2
  have hb := MtlxSpec.Transport.capZ_bounds _ _ hs.1 hs.2 hu0 hu1
  exact ⟨hb.2.2,hb.2.1⟩

theorem certifiedCapHeight_error (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (j : Nat) (hj : j<16777216) :
    |(value (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j)):ℝ)-
      exactViewCapHeight ax ay view j|≤7/4194304 := by
  have hs := certifiedStretchedZ_properties ax ay view out h
  have he := capHeightF32_grid_real _ j hs.2.1.1 hs.2.1.2.1 hs.2.1.2.2 hj
  have hu := uniform24Bits_range j
  have hv := capZ_view_lipschitz (value (stretchedViewF32 ax ay view).z) (exactStretchedView ax ay view 2)
    (value (uniform24Bits j)) (by exact_mod_cast hu.1) (by exact_mod_cast hu.2.le)
  have ht := abs_sub_le (value (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j)):ℝ)
    (MtlxSpec.Transport.capZ (value (stretchedViewF32 ax ay view).z) (value (uniform24Bits j)))
    (exactViewCapHeight ax ay view j)
  dsimp only [exactViewCapHeight] at ht ⊢
  linarith [hs.2.2]

theorem certifiedCapRadial_square_error (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (j : Nat) (hj : j<16777216) :
    |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)^2-
      (Real.sqrt (1-(exactViewCapHeight ax ay view j)^2))^2|≤29/4194304 := by
  have hs := (certifiedStretchedZ_properties ax ay view out h).2.1
  have hz := capHeightF32_grid _ j hs.1 hs.2.1 hs.2.2 hj
  have ht := exactViewCapHeight_range ax ay view out h j
  have he := capRadial_ideal_square_error _ _ (7/4194304) hz.1 hz.2.1 hz.2.2.1 ht.1 ht.2
    (certifiedCapHeight_error ax ay view out h j hj)
  norm_num at he ⊢
  exact he

theorem certifiedCapRadial_error (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (j : Nat) (hj : j<16777216) :
    |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)-
      Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)|≤1/256 := by
  have hs := (certifiedStretchedZ_properties ax ay view out h).2.1
  have hr := capRadialF32_grid_unit _ j hs.1 hs.2.1 hs.2.2 hj
  have he := nonnegative_square_error _ _ _ (by exact_mod_cast hr.2.1) (sqrt_nonneg _)
    (certifiedCapRadial_square_error ax ay view out h j hj)
  nlinarith [abs_nonneg ((value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)-
    Real.sqrt (1-(exactViewCapHeight ax ay view j)^2))]

theorem certifiedCapRadial_error_away (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (j : Nat) (hj : j<16777216) (m : ℝ) (hm : 0<m)
    (haway : m≤Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)) :
    |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)-
      Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)|≤(29/4194304)/m := by
  have hs := (certifiedStretchedZ_properties ax ay view out h).2.1
  have hr := capRadialF32_grid_unit _ j hs.1 hs.2.1 hs.2.2 hj
  have hn : (0:ℝ)≤(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ) := by exact_mod_cast hr.2.1
  exact nonnegative_root_error_away _ _ _ m hn (sqrt_nonneg _) hm (by linarith)
    (certifiedCapRadial_square_error ax ay view out h j hj)

noncomputable def exactViewCapPoint (ax ay : Bits) (view : BitVec3) (i j : Nat) : MtlxSpec.Transport.Vec :=
  MtlxSpec.Transport.capPoint (2*π*(value (uniform24Bits i):ℝ)) (exactViewCapHeight ax ay view j)

theorem exactViewCapPoint_sampler (ax ay : Bits) (view : BitVec3) (i j : Nat) :
    exactViewCapPoint ax ay view i j=MtlxSpec.Transport.capSample (exactStretchedView ax ay view)
      (value (uniform24Bits i)) (value (uniform24Bits j)) := rfl

theorem certifiedCapPoint_error (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (i j : Nat) (hi : i<16777216) (hj : j<16777216)
    (Er : ℝ) (her : |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)-
      Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)|≤Er) :
    CapPointError (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))
      (exactViewCapPoint ax ay view i j) (Er+31/16777216) (7/4194304) := by
  let sz := (stretchedViewF32 ax ay view).z
  let r := capRadialF32 (capHeightF32 sz (uniform24Bits j))
  let trig := VerifiedTrig.sincos (capPhaseF32 (uniform24Bits i))
  have hs := (certifiedStretchedZ_properties ax ay view out h).2.1
  have hr := capRadialF32_grid_unit sz j hs.1 hs.2.1 hs.2.2 hj
  have ht := capPhase_verified_trig i hi
  have hb := VerifiedTrig.sincos_component_bound _ (capPhaseF32_grid i hi).1
  have hc : |value trig.cosBits|≤2 := by
    apply (Rat.cast_le (K := ℝ)).mp
    have he : |(value trig.cosBits:ℝ)|≤2 := hb.2.trans (by norm_num)
    simpa only [Rat.cast_abs,Rat.cast_ofNat] using he
  have hsin : |value trig.sinBits|≤2 := by
    apply (Rat.cast_le (K := ℝ)).mp
    have he : |(value trig.sinBits:ℝ)|≤2 := hb.1.trans (by norm_num)
    simpa only [Rat.cast_abs,Rat.cast_ofNat] using he
  have hx := radius_trig_product_error r trig.cosBits _ _ Er (7/4194304) hr ht.2.1 hc
    (abs_cos_le_one _) her ht.2.2.2
  have hy := radius_trig_product_error r trig.sinBits _ _ Er (7/4194304) hr ht.1 hsin
    (abs_sin_le_one _) her ht.2.2.1
  have hz := capHeightF32_grid sz j hs.1 hs.2.1 hs.2.2 hj
  refine ⟨⟨hx.1,hy.1,hz.1⟩,?_,?_,?_⟩
  · rw [show Er+31/16777216=Er+7/4194304+3/16777216 by ring]
    simpa [capPointF32,exactViewCapPoint,MtlxSpec.Transport.capPoint,r,trig,sz] using hx.2
  · rw [show Er+31/16777216=Er+7/4194304+3/16777216 by ring]
    simpa [capPointF32,exactViewCapPoint,MtlxSpec.Transport.capPoint,r,trig,sz] using hy.2
  · exact certifiedCapHeight_error ax ay view out h j hj

theorem certifiedCapPoint_global (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (i j : Nat) (hi : i<16777216) (hj : j<16777216) :
    CapPointError (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))
      (exactViewCapPoint ax ay view i j) (1/256+31/16777216) (7/4194304) :=
  certifiedCapPoint_error ax ay view out h i j hi hj _ (certifiedCapRadial_error ax ay view out h j hj)

theorem certifiedCapPoint_away (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (i j : Nat) (hi : i<16777216) (hj : j<16777216)
    (m : ℝ) (hm : 0<m) (haway : m≤Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)) :
    CapPointError (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))
      (exactViewCapPoint ax ay view i j) ((29/4194304)/m+31/16777216) (7/4194304) :=
  certifiedCapPoint_error ax ay view out h i j hi hj _ (certifiedCapRadial_error_away ax ay view out h j hj m hm haway)

end MtlxSpec.Certified
