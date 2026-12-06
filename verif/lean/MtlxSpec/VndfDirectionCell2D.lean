import MtlxSpec.VndfAzimuthCell

/-! Executable direction certificates using both grid dimensions.
SPEC: MaterialX.PBRSpec.md L319-350
This certifies sampler geometry, not BSDF response or albedo.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def directionCellLength2DQ (ax : Bits) (viewXLower m : Rat) (i0 i1 j1 : Nat) : Rat :=
  max (capCellLengthQ j1) (azimuthRawXMarginQ ax viewXLower (capCellRadialErrorQ m) i0 i1)

def directionCellError2DQ (ax ay : Bits) (viewXLower m : Rat) (i0 i1 j1 : Nat) : Rat :=
  1/65536+2*capCellRawL1Q ax ay m/directionCellLength2DQ ax viewXLower m i0 i1 j1

theorem checkedCell2D_direction (ax ay : Bits) (view : BitVec3) (v : StretchedViewCertificate)
    (hv : certifyStretchedView ax ay view=some v) (hax : value ax ≤ 1) (hay : value ay ≤ 1)
    (i0 i1 j0 j1 : Nat) (Z m : Rat)
    (hc : checkCapCell (value v.z.lower) (value v.z.upper) j0 j1 Z m=true)
    (hiMax : i1<16777216) (i j : Nat) (hi0 : i0 ≤ i) (hi1 : i ≤ i1)
    (hj0 : j0 ≤ j) (hj1 : j ≤ j1) (k : Fin 3) :
    |(verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector k-
      MtlxSpec.Transport.anisotropicCapHalf (value ax) (value ay)
        ![(value view.x:ℝ),(value view.y:ℝ),(value view.z:ℝ)]
        (value (uniform24Bits i)) (value (uniform24Bits j)) k| ≤
      (directionCellError2DQ ax ay (value v.x.lower) m i0 i1 j1:ℝ) := by
  have hs := (certifyStretchedView_sources ax ay view v hv).1
  have ha : CapCellAccepted (value v.z.lower) (value v.z.upper) j0 j1 Z m := of_decide_eq_true hc
  have hbulk := ha.2.2.2.1
  have hi : i<16777216 := by omega
  have hj : j<16777216 := by omega
  have hjb : j+64 ≤ 16777216 := by omega
  have hm := checkedCapCell_sampler_margins ax ay view v hv j0 j1 Z m hc i j hj0 hj1
  have her := checkedCapCell_radial_error ax ay view v hv j0 j1 Z m hc i j hj0 hj1
  have hEr0 : (0:Rat) ≤ capCellRadialErrorQ m := by
    exact le_min (by norm_num) (div_nonneg (by norm_num) ha.2.2.2.2.1.le)
  have hEr1 : capCellRadialErrorQ m ≤ (1:Rat)/256 := min_le_left _ _
  have hEr0r : (0:ℝ) ≤ (capCellRadialErrorQ m:ℝ) := by exact_mod_cast hEr0
  have hEr1r : (capCellRadialErrorQ m:ℝ) ≤ 1/256 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hEr1
    norm_num at hh ⊢
    exact hh
  have hx := certifiedRaw_azimuth_x_margin ax ay view v hv hax hay i0 i1 i j hi0 hi1 hiMax hj
    (capCellRadialErrorQ m) hEr0 hEr1 her
  have hL : 0<(directionCellLength2DQ ax (value v.x.lower) m i0 i1 j1:ℝ) := by
    simp only [directionCellLength2DQ,Rat.cast_max]
    exact hm.2.2.1.trans_le (le_max_left _ _)
  have hmargin : (directionCellLength2DQ ax (value v.x.lower) m i0 i1 j1:ℝ) ≤ Real.sqrt
      (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
        (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).normSquared := by
    simp only [directionCellLength2DQ,Rat.cast_max]
    exact max_le hm.2.2.2 hx
  have he := certifiedVndfHalf_cell_direction_error ax ay view v hv hax hay i j hi hj hjb
    (capCellRadialErrorQ m) hEr0r hEr1r her k
  have hd := cell_direction_margin (vndfCellRawErrorSquared ax ay (capCellRadialErrorQ m)) _ _ hL hmargin
  have hl1 := capCellRawL1Q_bounds ax ay m hs.2.2.2.1.le hs.2.2.2.2.1.le ha.2.2.2.2.1
  have hq := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 (by norm_num : (0:ℝ) ≤ 2)) hL.le
  have hcast : (directionCellError2DQ ax ay (value v.x.lower) m i0 i1 j1:ℝ)=
      1/65536+2*(capCellRawL1Q ax ay m:ℝ)/(directionCellLength2DQ ax (value v.x.lower) m i0 i1 j1:ℝ) := by
    simp [directionCellError2DQ]
  rw [hcast]
  exact (he.trans hd).trans (add_le_add_right hq _)

structure DirectionCell2DCertificate where
  stretched : StretchedViewCertificate
  cap : CapCellCertificate
  error : Rat

def certifyDirectionCell2D (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat) :
    Option DirectionCell2DCertificate := do
  if value ax ≤ 1 ∧ value ay ≤ 1 ∧ i0 ≤ i1 ∧ i1<16777216 then do
    let v ← certifyStretchedView ax ay view
    let c ← certifyCapCell (value v.z.lower) (value v.z.upper) j0 j1
    some ⟨v,c,directionCellError2DQ ax ay (value v.x.lower) c.radialMargin i0 i1 j1⟩
  else none

theorem certifyDirectionCell2D_sound (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (out : DirectionCell2DCertificate) (h : certifyDirectionCell2D ax ay view i0 i1 j0 j1=some out)
    (i j : Nat) (hi0 : i0 ≤ i) (hi1 : i ≤ i1) (hj0 : j0 ≤ j) (hj1 : j ≤ j1) (k : Fin 3) :
    |(verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector k-
      MtlxSpec.Transport.anisotropicCapHalf (value ax) (value ay)
        ![(value view.x:ℝ),(value view.y:ℝ),(value view.z:ℝ)]
        (value (uniform24Bits i)) (value (uniform24Bits j)) k| ≤ (out.error:ℝ) := by
  unfold certifyDirectionCell2D at h
  split_ifs at h with ha
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact checkedCell2D_direction ax ay view v hv ha.1 ha.2.1 i0 i1 j0 j1
    c.heightBound c.radialMargin (certifyCapCell_sound _ _ _ _ _ hc) ha.2.2.2 i j hi0 hi1 hj0 hj1 k

theorem directionCell2D_never_widens (ax ay : Bits) (Slo m : Rat) (i0 i1 j1 : Nat)
    (hax : 0 ≤ value ax) (hay : 0 ≤ value ay) (hm : 0<m) (hL : 0<capCellLengthQ j1) :
    directionCellError2DQ ax ay Slo m i0 i1 j1 ≤ capCellDirectionErrorQ ax ay m j1 := by
  have hEr : (0:Rat) ≤ capCellRadialErrorQ m :=
    le_min (by norm_num) (div_nonneg (by norm_num) hm.le)
  have hraw : (0:Rat) ≤ capCellRawL1Q ax ay m := by
    unfold capCellRawL1Q
    positivity
  unfold directionCellError2DQ capCellDirectionErrorQ
  exact add_le_add_right (div_le_div_of_nonneg_left
    (show (0:Rat) ≤ 2*capCellRawL1Q ax ay m from mul_nonneg (by norm_num) hraw)
    hL (le_max_left _ _)) _

theorem certifyDirectionCell2D_sources (ax ay : Bits) (view : BitVec3) (i0 i1 j0 j1 : Nat)
    (out : DirectionCell2DCertificate) (h : certifyDirectionCell2D ax ay view i0 i1 j0 j1=some out) :
    value ax ≤ 1 ∧ value ay ≤ 1 ∧ i0 ≤ i1 ∧ i1<16777216 ∧
    certifyStretchedView ax ay view=some out.stretched ∧
    checkCapCell (value out.stretched.z.lower) (value out.stretched.z.upper) j0 j1 out.cap.heightBound out.cap.radialMargin=true := by
  unfold certifyDirectionCell2D at h
  split_ifs at h with ha
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hv,certifyCapCell_sound _ _ _ _ _ hc⟩

end MtlxSpec.Certified
