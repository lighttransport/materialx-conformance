import MtlxSpec.VndfCellDirection

/-! Executable rational cap-cell margin validation.
SPEC: MaterialX.PBRSpec.md L319-350
This validates geometric margins, not an albedo or BSDF response certificate.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def capHeightQ (s u : Rat) : Rat := (1-u)*(1+s)-s

def CapCellAccepted (sl sh : Rat) (j0 j1 : Nat) (Z m : Rat) : Prop :=
  0≤sl ∧ sl≤sh ∧ j0≤j1 ∧ j1+64≤16777216 ∧ 0<m ∧ m^2≤1-Z^2 ∧
  |capHeightQ sl ((j0:Rat)/16777216)|≤Z ∧
  |capHeightQ sh ((j0:Rat)/16777216)|≤Z ∧
  |capHeightQ sl ((j1:Rat)/16777216)|≤Z ∧
  |capHeightQ sh ((j1:Rat)/16777216)|≤Z

instance (sl sh : Rat) (j0 j1 : Nat) (Z m : Rat) :
    Decidable (CapCellAccepted sl sh j0 j1 Z m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def checkCapCell (sl sh : Rat) (j0 j1 : Nat) (Z m : Rat) : Bool :=
  decide (CapCellAccepted sl sh j0 j1 Z m)

theorem capZ_view_interval_bound (sl sh s u Z : ℝ) (hsl : sl≤s) (hsh : s≤sh)
    (hu : 0≤u) (hlo : |MtlxSpec.Transport.capZ sl u|≤Z)
    (hhi : |MtlxSpec.Transport.capZ sh u|≤Z) :
    |MtlxSpec.Transport.capZ s u|≤Z := by
  have hl := (abs_le.mp hhi).1
  have hh := (abs_le.mp hlo).2
  apply abs_le.mpr
  unfold MtlxSpec.Transport.capZ at *
  constructor <;> nlinarith [mul_nonneg hu (sub_nonneg.mpr hsl),mul_nonneg hu (sub_nonneg.mpr hsh)]

theorem checkCapCell_radial_sound (sl sh : Rat) (j0 j1 : Nat) (Z m : Rat)
    (h : checkCapCell sl sh j0 j1 Z m=true) (s : ℝ)
    (hsl : (sl:ℝ)≤s) (hsh : s≤(sh:ℝ)) (u : ℝ)
    (hu0 : (j0:ℝ)/16777216≤u) (hu1 : u≤(j1:ℝ)/16777216) :
    0<(m:ℝ) ∧ (m:ℝ)≤Real.sqrt (1-(MtlxSpec.Transport.capZ s u)^2) := by
  have hc : CapCellAccepted sl sh j0 j1 Z m := of_decide_eq_true h
  obtain ⟨hsl0,_,_,_,hm,hmsq,h00,h10,h01,h11⟩ := hc
  have hs : 0≤s := (by exact_mod_cast hsl0 : (0:ℝ)≤(sl:ℝ)).trans hsl
  have hq (a : Rat) (j : Nat) :
      (capHeightQ a ((j:Rat)/16777216):ℝ)=MtlxSpec.Transport.capZ (a:ℝ) ((j:ℝ)/16777216) := by
    simp [capHeightQ,MtlxSpec.Transport.capZ]
  have endpoint (j : Nat) (hl : |capHeightQ sl ((j:Rat)/16777216)|≤Z)
      (hh : |capHeightQ sh ((j:Rat)/16777216)|≤Z) :
      |MtlxSpec.Transport.capZ s ((j:ℝ)/16777216)|≤(Z:ℝ) := by
    have hlr : |MtlxSpec.Transport.capZ (sl:ℝ) ((j:ℝ)/16777216)|≤(Z:ℝ) := by
      have ht := (Rat.cast_le (K := ℝ)).mpr hl
      simpa only [Rat.cast_abs,hq] using ht
    have hhr : |MtlxSpec.Transport.capZ (sh:ℝ) ((j:ℝ)/16777216)|≤(Z:ℝ) := by
      have ht := (Rat.cast_le (K := ℝ)).mpr hh
      simpa only [Rat.cast_abs,hq] using ht
    exact capZ_view_interval_bound _ _ _ _ _ hsl hsh (by positivity) hlr hhr
  have hmsqr : (m:ℝ)^2≤1-(Z:ℝ)^2 := by exact_mod_cast hmsq
  exact ⟨by exact_mod_cast hm,capZ_cell_radial_margin _ _ _ _ _ _ hs hu0 hu1
    (endpoint j0 h00 h10) (endpoint j1 h01 h11) hmsqr⟩

theorem stretchedViewCertificate_exact_z (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) :
    (value out.z.lower:ℝ)≤exactStretchedView ax ay view 2 ∧
      exactStretchedView ax ay view 2≤(value out.z.upper:ℝ) := by
  obtain ⟨hi,_,_,_,hz,_⟩ := certifyStretchedView_sources ax ay view out h
  have hf := stretchedViewInput_finite ax ay view hi.1 hi.2.1 hi.2.2.1
  have sz := exactProgramBounds_sound _ _ hf _ hz
  exact ⟨sz.2.1.2.1,sz.2.1.2.2⟩

def capCellLengthQ (j1 : Nat) : Rat := (16777216-(j1:Rat)-49)/16777216

def capCellRadialErrorQ (m : Rat) : Rat := min (1/256) ((29/4194304)/m)

theorem checkedCapCell_sampler_margins (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (hv : certifyStretchedView ax ay view=some out) (j0 j1 : Nat) (Z m : Rat)
    (hc : checkCapCell (value out.z.lower) (value out.z.upper) j0 j1 Z m=true)
    (i j : Nat) (hj0 : j0≤j) (hj1 : j≤j1) :
    0<(m:ℝ) ∧ (m:ℝ)≤Real.sqrt (1-(exactViewCapHeight ax ay view j)^2) ∧
    0<(capCellLengthQ j1:ℝ) ∧
    (capCellLengthQ j1:ℝ)≤Real.sqrt
      (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
        (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).normSquared := by
  have ha : CapCellAccepted (value out.z.lower) (value out.z.upper) j0 j1 Z m := of_decide_eq_true hc
  have hbulk := ha.2.2.2.1
  have hj : j<16777216 := by omega
  have hz := stretchedViewCertificate_exact_z ax ay view out hv
  have hgrid : (value (uniform24Bits j):ℝ)=(j:ℝ)/16777216 := by
    rw [(uniform24Bits_spec j).2,Nat.mod_eq_of_lt hj]
    push_cast
    rfl
  have hm := checkCapCell_radial_sound _ _ j0 j1 Z m hc _ hz.1 hz.2
    (value (uniform24Bits j)) (by rw [hgrid];exact div_le_div_of_nonneg_right (by exact_mod_cast hj0) (by norm_num))
    (by rw [hgrid];exact div_le_div_of_nonneg_right (by exact_mod_cast hj1) (by norm_num))
  have hjr : (j1:ℝ)+64≤16777216 := by exact_mod_cast hbulk
  have hL : (capCellLengthQ j1:ℝ)=(16777216-(j1:ℝ)-49)/16777216 := by simp [capCellLengthQ]
  refine ⟨hm.1,hm.2,?_,?_⟩
  · rw [hL]
    linarith
  · apply raw_z_length_margin
    rw [hL]
    exact certifiedRaw_cell_z_lower ax ay view out hv i j j1 hj hj1

theorem checkedCapCell_radial_error (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (hv : certifyStretchedView ax ay view=some out) (j0 j1 : Nat) (Z m : Rat)
    (hc : checkCapCell (value out.z.lower) (value out.z.upper) j0 j1 Z m=true)
    (i j : Nat) (hj0 : j0≤j) (hj1 : j≤j1) :
    |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)-
      Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)|≤(capCellRadialErrorQ m:ℝ) := by
  have hm := checkedCapCell_sampler_margins ax ay view out hv j0 j1 Z m hc i j hj0 hj1
  have ha : CapCellAccepted (value out.z.lower) (value out.z.upper) j0 j1 Z m := of_decide_eq_true hc
  have hj : j<16777216 := by have ht := ha.2.2.2.1;omega
  have he := certifiedCapRadial_error_min ax ay view out hv j hj m hm.1 hm.2.1
  simpa [capCellRadialErrorQ] using he

structure CapCellCertificate where
  heightBound : Rat
  radialMargin : Rat
  deriving Repr

def capCellHeightBound (sl sh : Rat) (j0 j1 : Nat) : Rat :=
  max (max |capHeightQ sl ((j0:Rat)/16777216)| |capHeightQ sh ((j0:Rat)/16777216)|)
      (max |capHeightQ sl ((j1:Rat)/16777216)| |capHeightQ sh ((j1:Rat)/16777216)|)

def searchCapCell (sl sh : Rat) (j0 j1 : Nat) (Z : Rat) : List Rat → Option CapCellCertificate
  | [] => none
  | m::ms => if checkCapCell sl sh j0 j1 Z m then some ⟨Z,m⟩ else searchCapCell sl sh j0 j1 Z ms

def certifyCapCell (sl sh : Rat) (j0 j1 : Nat) : Option CapCellCertificate :=
  searchCapCell sl sh j0 j1 (capCellHeightBound sl sh j0 j1)
    ((List.range 13).map fun k => (1:Rat)/(2:Rat)^k)

theorem searchCapCell_sound (sl sh : Rat) (j0 j1 : Nat) (Z : Rat) (ms : List Rat)
    (out : CapCellCertificate) (h : searchCapCell sl sh j0 j1 Z ms=some out) :
    checkCapCell sl sh j0 j1 out.heightBound out.radialMargin=true := by
  induction ms with
  | nil => simp [searchCapCell] at h
  | cons m ms ih =>
    simp only [searchCapCell] at h
    split_ifs at h with hm
    · cases Option.some.inj h
      exact hm
    · exact ih h

theorem certifyCapCell_sound (sl sh : Rat) (j0 j1 : Nat) (out : CapCellCertificate)
    (h : certifyCapCell sl sh j0 j1=some out) :
    checkCapCell sl sh j0 j1 out.heightBound out.radialMargin=true :=
  searchCapCell_sound _ _ _ _ _ _ _ h

theorem checkedCapCell_half_direction (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (hv : certifyStretchedView ax ay view=some out) (hax : value ax≤1) (hay : value ay≤1)
    (j0 j1 : Nat) (Z m : Rat)
    (hc : checkCapCell (value out.z.lower) (value out.z.upper) j0 j1 Z m=true)
    (i j : Nat) (hi : i<16777216) (hj0 : j0≤j) (hj1 : j≤j1) (k : Fin 3) :
    |(verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector k-
      MtlxSpec.Transport.anisotropicCapHalf (value ax) (value ay)
        ![(value view.x:ℝ),(value view.y:ℝ),(value view.z:ℝ)]
        (value (uniform24Bits i)) (value (uniform24Bits j)) k|≤
      1/65536+2*Real.sqrt (vndfCellRawErrorSquared ax ay (capCellRadialErrorQ m))/
        (capCellLengthQ j1:ℝ) := by
  have hm := checkedCapCell_sampler_margins ax ay view out hv j0 j1 Z m hc i j hj0 hj1
  have ha : CapCellAccepted (value out.z.lower) (value out.z.upper) j0 j1 Z m := of_decide_eq_true hc
  have hbulk := ha.2.2.2.1
  have hj : j<16777216 := by omega
  have hjb : j+64≤16777216 := by omega
  have hEr0 : (0:ℝ)≤(capCellRadialErrorQ m:ℝ) := by
    simp only [capCellRadialErrorQ,Rat.cast_min,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
    exact le_min (by norm_num) (div_nonneg (by norm_num) hm.1.le)
  have hEr1 : (capCellRadialErrorQ m:ℝ)≤1/256 := by
    simp only [capCellRadialErrorQ,Rat.cast_min,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
    exact min_le_left _ _
  have her := checkedCapCell_radial_error ax ay view out hv j0 j1 Z m hc i j hj0 hj1
  have he := certifiedVndfHalf_cell_direction_error ax ay view out hv hax hay i j hi hj hjb
    (capCellRadialErrorQ m) hEr0 hEr1 her k
  exact he.trans (cell_direction_margin _ _ _ hm.2.2.1 hm.2.2.2)

end MtlxSpec.Certified
