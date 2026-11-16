import MtlxSpec.VndfCellRationalBound

/-! Azimuth-cell enclosures and signed raw-component length margins.
SPEC: MaterialX.PBRSpec.md L319-350
These geometric bounds do not establish a BSDF or albedo certificate.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def azimuthCellErrorQ (i0 i1 : Nat) : Rat := 7/4194304+7*((i1-i0:Nat):Rat)/16777216

def azimuthCellCosLowerQ (i0 i1 : Nat) : Rat :=
  value (VerifiedTrig.sincos (capPhaseF32 (uniform24Bits i0))).cosBits-azimuthCellErrorQ i0 i1

def azimuthCellCosUpperQ (i0 i1 : Nat) : Rat :=
  value (VerifiedTrig.sincos (capPhaseF32 (uniform24Bits i0))).cosBits+azimuthCellErrorQ i0 i1

private theorem grid_phase_distance (i0 i1 i : Nat) (hi0 : i0 ≤ i) (hi1 : i ≤ i1)
    (hiMax : i1<16777216) :
    |2*π*(value (uniform24Bits i0):ℝ)-2*π*(value (uniform24Bits i):ℝ)| ≤ 
      7*((i1-i0:Nat):ℝ)/16777216 := by
  have hgrid (j : Nat) (hj : j<16777216) : (value (uniform24Bits j):ℝ)=(j:ℝ)/16777216 := by
    rw [(uniform24Bits_spec j).2,Nat.mod_eq_of_lt hj]
    push_cast
    rfl
  rw [hgrid i0 (by omega),hgrid i (by omega)]
  have hi0r : (i0:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi0
  have hi1r : (i:ℝ) ≤ (i1:ℝ) := by exact_mod_cast hi1
  have hp : 0<π := Real.pi_pos
  have hpi : π<22/7 := Real.pi_lt_d4.trans (by norm_num)
  rw [abs_of_nonpos (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hi0r)] : 2*π*((i0:ℝ)/16777216)-2*π*((i:ℝ)/16777216) ≤ 0)]
  rw [Nat.cast_sub (by omega : i0 ≤ i1)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 7-2*π) (sub_nonneg.mpr hi1r),
    mul_nonneg (by linarith : 0 ≤ 7-2*π) (sub_nonneg.mpr hi0r)]

theorem azimuthCell_cos_bounds (i0 i1 i : Nat) (hi0 : i0 ≤ i) (hi1 : i ≤ i1)
    (hiMax : i1<16777216) :
    (azimuthCellCosLowerQ i0 i1:ℝ) ≤ cos (2*π*(value (uniform24Bits i):ℝ)) ∧
    cos (2*π*(value (uniform24Bits i):ℝ)) ≤ (azimuthCellCosUpperQ i0 i1:ℝ) := by
  have ht := (capPhase_verified_trig i0 (by omega)).2.2.2
  have hd := (abs_cos_sub_cos_le (2*π*(value (uniform24Bits i0):ℝ))
    (2*π*(value (uniform24Bits i):ℝ))).trans (grid_phase_distance i0 i1 i hi0 hi1 hiMax)
  have he := (abs_sub_le (value (VerifiedTrig.sincos (capPhaseF32 (uniform24Bits i0))).cosBits:ℝ)
    (cos (2*π*(value (uniform24Bits i0):ℝ))) (cos (2*π*(value (uniform24Bits i):ℝ)))).trans (add_le_add ht hd)
  have hb := abs_le.mp he
  constructor <;> push_cast [azimuthCellCosLowerQ,azimuthCellCosUpperQ,azimuthCellErrorQ] <;> linarith [hb.1,hb.2]

theorem unit_radius_product_bounds (r c lo hi : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlo : lo ≤ c) (hhi : c ≤ hi) : min 0 lo ≤ r*c ∧ r*c ≤ max 0 hi := by
  constructor
  · by_cases hc : 0 ≤ c
    · exact (min_le_left _ _).trans (mul_nonneg hr0 hc)
    · have hm : c ≤ r*c := by nlinarith
      exact (min_le_right _ _).trans (hlo.trans hm)
  · by_cases hc : c ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hr0 hc).trans (le_max_left _ _)
    · have hm : r*c ≤ c := by nlinarith
      exact hm.trans (hhi.trans (le_max_right _ _))

theorem raw_x_length_margin (raw : BitVec3) (L : ℝ) (hx : L ≤ (value raw.x:ℝ)) :
    L ≤ Real.sqrt raw.normSquared := by
  have hs : (value raw.x:ℝ)^2 ≤ raw.normSquared := by
    unfold BitVec3.normSquared
    nlinarith [sq_nonneg (value raw.y:ℝ),sq_nonneg (value raw.z:ℝ)]
  have ht := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq_eq_abs] at ht
  exact hx.trans ((le_abs_self _).trans ht)

theorem raw_component_margin (raw : BitVec3) (alpha r c S Sl cl E : ℝ)
    (ha : 0 ≤ alpha) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc : cl ≤ c) (hS : Sl ≤ S)
    (he : |(value raw.x:ℝ)-alpha*(r*c+S)| ≤ E) :
    alpha*(min 0 cl+Sl)-E ≤ Real.sqrt raw.normSquared := by
  apply raw_x_length_margin
  have hp := (unit_radius_product_bounds r c cl c hr0 hr1 hc le_rfl).1
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hp hS) ha
  linarith [(abs_le.mp he).1]

def azimuthRawXMarginQ (ax : Bits) (Slo Er : Rat) (i0 i1 : Nat) : Rat :=
  value ax*(min 0 (azimuthCellCosLowerQ i0 i1)+Slo)-
    (value ax*(Er+52/16777216)+9/16777216)

theorem stretchedViewCertificate_exact_x (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) :
    (value out.x.lower:ℝ) ≤ exactStretchedView ax ay view 0 := by
  obtain ⟨hi,_,hx,_,_,_⟩ := certifyStretchedView_sources ax ay view out h
  have hf := stretchedViewInput_finite ax ay view hi.1 hi.2.1 hi.2.2.1
  have sx := exactProgramBounds_sound _ _ hf _ hx
  exact sx.2.1.2.1

theorem certifiedRaw_azimuth_x_margin (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (hv : certifyStretchedView ax ay view=some out) (hax : value ax ≤ 1) (hay : value ay ≤ 1)
    (i0 i1 i j : Nat) (hi0 : i0 ≤ i) (hi1 : i ≤ i1) (hiMax : i1<16777216) (hj : j<16777216)
    (Er : Rat) (hEr : 0 ≤ Er) (hErHi : Er ≤ 1/256)
    (her : |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)-
      Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)| ≤ (Er:ℝ)) :
    (azimuthRawXMarginQ ax (value out.x.lower) Er i0 i1:ℝ) ≤ Real.sqrt
      (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
        (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).normSquared := by
  have hs := (certifyStretchedView_sources ax ay view out hv).1
  have ha : (0:ℝ) ≤ (value ax:ℝ) := by exact_mod_cast hs.2.2.2.1.le
  have hEr0 : (0:ℝ) ≤ (Er:ℝ) := by exact_mod_cast hEr
  have hEr1 : (Er:ℝ) ≤ 1/256 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hErHi
    norm_num at hh ⊢
    exact hh
  have he := (certifiedRawViewCap_radial_error ax ay view out hv hax hay i j (by omega) hj
    Er hEr0 hEr1 her).2.1
  have hc := (azimuthCell_cos_bounds i0 i1 i hi0 hi1 hiMax).1
  have hz := exactViewCapHeight_range ax ay view out hv j
  have hsq : 0 ≤ 1-(exactViewCapHeight ax ay view j)^2 := by nlinarith [hz.1,hz.2]
  have hr : Real.sqrt (1-(exactViewCapHeight ax ay view j)^2) ≤ 1 := by
    have hh := Real.sq_sqrt hsq
    nlinarith [Real.sqrt_nonneg (1-(exactViewCapHeight ax ay view j)^2),sq_nonneg (exactViewCapHeight ax ay view j)]
  have h := raw_component_margin _ (value ax)
    (Real.sqrt (1-(exactViewCapHeight ax ay view j)^2))
    (cos (2*π*(value (uniform24Bits i):ℝ))) (exactStretchedView ax ay view 0)
    (value out.x.lower) (azimuthCellCosLowerQ i0 i1)
    ((value ax:ℝ)*((Er:ℝ)+52/16777216)+9/16777216)
    ha (Real.sqrt_nonneg _) hr hc (stretchedViewCertificate_exact_x ax ay view out hv)
    (by simpa [rawViewCapReference,exactViewCapPoint,MtlxSpec.Transport.capPoint,BitVec3.realVector] using he)
  simpa [azimuthRawXMarginQ] using h

end MtlxSpec.Certified
