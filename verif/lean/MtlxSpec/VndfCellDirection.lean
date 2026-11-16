import MtlxSpec.VndfDirectionPerturbation

/-! Cell-sensitive radial-to-direction transfer.
SPEC: MaterialX.PBRSpec.md L319-350
Margins remain explicit obligations for the cell enclosure producer.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem certifiedRawViewCap_radial_error (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (hax : value ax≤1) (hay : value ay≤1)
    (i j : Nat) (hi : i<16777216) (hj : j<16777216)
    (Er : ℝ) (hEr : 0 ≤ Er) (hErHi : Er ≤ 1/256)
    (her : |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)-
      Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)|≤Er) :
    RawViewCapError
      (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
        (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j)))
      (rawViewCapReference ax ay (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j))
      ((value ax:ℝ)*(Er+52/16777216)+9/16777216)
      ((value ay:ℝ)*(Er+52/16777216)+9/16777216) (Er+52/16777216) := by
  obtain ⟨hinput,_,_,_,_,_⟩ := certifyStretchedView_sources ax ay view out h
  obtain ⟨hv,hLen,hZ,hZhi,hx,hy,hz⟩ := certifyStretchedView_sound ax ay view out h
  obtain ⟨hc,hcx,hcy,hcz⟩ := certifiedCapPoint_error ax ay view out h i j hi hj Er her
  let E : ℝ := Er+31/16777216
  have hve : ∀ (k : Nat) (hk : k<3), |(value (vecComponent (stretchedViewF32 ax ay view) k):ℝ)-
      exactStretchedView ax ay view ⟨k,hk⟩|≤1/1048576 := by
    intro k hk
    interval_cases k
    · simpa [vecComponent,exactStretchedView] using hx
    · simpa [vecComponent,exactStretchedView] using hy
    · simpa [vecComponent,exactStretchedView] using hz
  have hce : ∀ (k : Nat) (hk : k<3), |(value (vecComponent
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j)) k):ℝ)-
      exactViewCapPoint ax ay view i j ⟨k,hk⟩|≤E := by
    intro k hk
    interval_cases k
    · exact hcx
    · exact hcy
    · exact hcz.trans (by dsimp [E];linarith)
  have hvb := component_error_implies_bound _ _ _ hve
    (unitVector_component_bound _ (exactStretchedView_unit_of_certificate ax ay view out h)) (by norm_num)
  have hcb := component_error_implies_bound _ _ _ hce
    (unitVector_component_bound _ (exactViewCapPoint_unit_of_certificate ax ay view out h i j)) (by dsimp [E];linarith)
  have he := rawViewCapF32_error ax ay _ _ _ _ (1/1048576) E
    ⟨hinput.1,hinput.2.2.2.1.le,hax⟩ ⟨hinput.2.1,hinput.2.2.2.2.1.le,hay⟩ hv hc hvb hcb hve hce
  unfold RawViewCapError
  have heq : E+1/1048576+5/16777216=Er+52/16777216 := by dsimp [E];ring
  rwa [heq] at he

noncomputable def vndfCellRawErrorSquared (ax ay : Bits) (Er : ℝ) : ℝ :=
  ((value ax:ℝ)*(Er+52/16777216)+9/16777216)^2+
  ((value ay:ℝ)*(Er+52/16777216)+9/16777216)^2+(49/16777216)^2

theorem certifiedVndfHalf_cell_direction_error (ax ay : Binary32.Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (hax : Binary32.value ax≤1) (hay : Binary32.value ay≤1)
    (i j : Nat) (hi : i<16777216) (hj : j<16777216) (hbulk : j+64≤16777216)
    (Er : ℝ) (hEr : 0 ≤ Er) (hErHi : Er ≤ 1/256)
    (her : |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)-
      Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)|≤Er) (k : Fin 3) :
    let raw := rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))
    |(verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector k-
      MtlxSpec.Transport.anisotropicCapHalf (Binary32.value ax) (Binary32.value ay)
        ![(Binary32.value view.x:ℝ),(Binary32.value view.y:ℝ),(Binary32.value view.z:ℝ)]
        (Binary32.value (uniform24Bits i)) (Binary32.value (uniform24Bits j)) k|≤
      1/65536+2*Real.sqrt (vndfCellRawErrorSquared ax ay Er)/Real.sqrt raw.normSquared := by
  have hb := certifiedRawViewCap_bounds ax ay view out h hax hay i j hi hj
  have hlo := certifiedRawViewCap_bulk_z_lower ax ay view out h i j hj hbulk
  have hn := bulkRaw_normalize_finite _ hb.1 (hb.2 0 (by omega)) (hb.2 1 (by omega)) (hb.2 2 (by omega)) hlo
  obtain ⟨_,ex,ey,_⟩ := certifiedRawViewCap_radial_error ax ay view out h hax hay i j hi hj Er hEr hErHi her
  have ez := certifiedRawViewCap_z_error ax ay view out h i j hj
  have hs := (certifiedStretchedZ_properties ax ay view out h).1
  have hu := uniform24Bits_range j
  have hcap := MtlxSpec.Transport.capZ_bounds (exactStretchedView ax ay view 2) (Binary32.value (uniform24Bits j))
    hs.1 hs.2 (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)
  have hzref : 0<rawViewCapReference ax ay (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j) 2 := by
    change 0<max 0 (exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2)
    have hh : 0<exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2 := by
      dsimp only [exactViewCapHeight]
      linarith [hcap.1]
    exact hh.trans_le (le_max_right _ _)
  have href := MtlxSpec.Transport.dot_self_pos_of_z _ hzref
  have he := bulkRaw_ideal_direction_error _ _ hb.1 (hb.2 0 (by omega)) (hb.2 1 (by omega)) (hb.2 2 (by omega))
    hlo href _ _ _ ex ey ez k
  rw [rawViewCapReference_sampler] at he
  dsimp only [verifiedVndfHalfF32]
  rw [hn.2]
  exact he


theorem certifiedCapRadial_error_min (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (j : Nat) (hj : j<16777216)
    (m : ℝ) (hm : 0<m) (haway : m≤Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)) :
    |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)-
      Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)|≤min (1/256) ((29/4194304)/m) :=
  le_min (certifiedCapRadial_error ax ay view out h j hj)
    (certifiedCapRadial_error_away ax ay view out h j hj m hm haway)

theorem cell_direction_margin (errorSquared lengthSquared L : ℝ) (hL : 0<L)
    (hmargin : L≤Real.sqrt lengthSquared) :
    1/65536+2*Real.sqrt errorSquared/Real.sqrt lengthSquared ≤
      1/65536+2*Real.sqrt errorSquared/L := by
  exact add_le_add_right (div_le_div_of_nonneg_left
    (show 0 ≤ 2*Real.sqrt errorSquared from mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hL hmargin) _

theorem capZ_cell_radial_margin (s u0 u1 u Z m : ℝ) (hs : 0≤s)
    (hu0 : u0≤u) (hu1 : u≤u1)
    (h0 : |MtlxSpec.Transport.capZ s u0|≤Z)
    (h1 : |MtlxSpec.Transport.capZ s u1|≤Z)
    (hmsq : m^2≤1-Z^2) :
    m≤Real.sqrt (1-(MtlxSpec.Transport.capZ s u)^2) := by
  have hlo : MtlxSpec.Transport.capZ s u1 ≤ MtlxSpec.Transport.capZ s u := by
    unfold MtlxSpec.Transport.capZ
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) hs]
  have hhi : MtlxSpec.Transport.capZ s u ≤ MtlxSpec.Transport.capZ s u0 := by
    unfold MtlxSpec.Transport.capZ
    nlinarith [mul_nonneg (sub_nonneg.mpr hu0) hs]
  have hZ : 0≤Z := (abs_nonneg _).trans h0
  have habs : |MtlxSpec.Transport.capZ s u|≤Z := by
    exact abs_le.mpr ⟨(abs_le.mp h1).1.trans hlo,hhi.trans (abs_le.mp h0).2⟩
  have hsq : (MtlxSpec.Transport.capZ s u)^2≤Z^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (MtlxSpec.Transport.capZ s u)) hZ).mpr habs
    simpa only [sq_abs] using hh
  have hnonneg : 0≤1-(MtlxSpec.Transport.capZ s u)^2 := by nlinarith [sq_nonneg m]
  have hsqrt := Real.sq_sqrt hnonneg
  nlinarith [Real.sqrt_nonneg (1-(MtlxSpec.Transport.capZ s u)^2)]

theorem certifiedRaw_cell_z_lower (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (i j jMax : Nat)
    (hj : j<16777216) (hjMax : j≤jMax) :
    (16777216-(jMax:ℝ)-49)/16777216 ≤
      (value (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
        (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).z:ℝ) := by
  have hs := (certifiedStretchedZ_properties ax ay view out h).1
  have hu := uniform24Bits_range j
  have hu1 : (value (uniform24Bits j):ℝ)<1 := by exact_mod_cast hu.2
  have hgrid : (value (uniform24Bits j):ℝ)=(j:ℝ)/16777216 := by
    rw [(uniform24Bits_spec j).2,Nat.mod_eq_of_lt hj]
    push_cast
    rfl
  have hjr : (j:ℝ)≤(jMax:ℝ) := by exact_mod_cast hjMax
  have href : 1-(value (uniform24Bits j):ℝ)≤rawViewCapReference ax ay
      (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j) 2 := by
    change 1-(value (uniform24Bits j):ℝ)≤max 0 (exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2)
    have he : exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2=
        (1+exactStretchedView ax ay view 2)*(1-(value (uniform24Bits j):ℝ)) := by
      unfold exactViewCapHeight MtlxSpec.Transport.capZ
      ring
    have hm : 1-(value (uniform24Bits j):ℝ)≤exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2 := by
      rw [he]
      nlinarith [mul_nonneg hs.1.le (by linarith : 0≤1-(value (uniform24Bits j):ℝ))]
    exact hm.trans (le_max_right _ _)
  have he := abs_le.mp (certifiedRawViewCap_z_error ax ay view out h i j hj)
  rw [hgrid] at href
  linarith [he.1]

theorem raw_z_length_margin (raw : BitVec3) (L : ℝ) 
    (hz : L≤(value raw.z:ℝ)) : L≤Real.sqrt raw.normSquared := by
  have hs : (value raw.z:ℝ)^2≤raw.normSquared := by
    unfold BitVec3.normSquared
    nlinarith [sq_nonneg (value raw.x:ℝ),sq_nonneg (value raw.y:ℝ)]
  have hsq := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq_eq_abs] at hsq
  exact hz.trans ((le_abs_self _).trans hsq)

end MtlxSpec.Certified
