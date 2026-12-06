import MtlxSpec.VndfViewCapTransfer

/-! Strict cap/view addition and anisotropic stretch-back error.
SPEC: MaterialX.PBRSpec.md L319-350 -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem capView_add_error (x y : Bits) (x0 y0 Ex Ey : ℝ)
    (hx : exponent x<255) (hy : exponent y<255) (hxb : |value x|≤2) (hyb : |value y|≤2)
    (hex : |(value x:ℝ)-x0|≤Ex) (hey : |(value y:ℝ)-y0|≤Ey) :
    exponent (add x y).bits<255 ∧ |value (add x y).bits|≤5 ∧
      |(value (add x y).bits:ℝ)-(x0+y0)|≤Ex+Ey+5/16777216 := by
  have hq : |value x+value y|≤4 := (abs_add_le _ _).trans (by linarith)
  have he := roundRat_small_error (value x+value y) 4 (sign x && sign y) (by norm_num) (by norm_num) hq
  rw [← add_of_finite x y hx hy] at he
  have hsmall : |value (add x y).bits-(value x+value y)|≤(5:Rat)/16777216 := he.2.trans (by norm_num)
  have ha := abs_add_le (value (add x y).bits-(value x+value y)) (value x+value y)
  have hb : |value (add x y).bits|≤5 := by
    rw [sub_add_cancel] at ha
    linarith
  have her : |(value (add x y).bits:ℝ)-((value x:ℝ)+(value y:ℝ))|≤5/16777216 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hsmall
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using hc
  have hsum : |((value x:ℝ)+(value y:ℝ))-(x0+y0)|≤Ex+Ey := by
    have hid : ((value x:ℝ)+(value y:ℝ))-(x0+y0)=((value x:ℝ)-x0)+((value y:ℝ)-y0) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hex hey)
  refine ⟨he.1,hb,?_⟩
  have h := abs_sub_le (value (add x y).bits:ℝ) ((value x:ℝ)+(value y:ℝ)) (x0+y0)
  linarith

theorem capView_stretch_error (alpha sum : Bits) (target E : ℝ)
    (ha : UnitF32 alpha) (hs : exponent sum<255) (hsb : |value sum|≤5)
    (he : |(value sum:ℝ)-target|≤E) :
    exponent (mul alpha sum).bits<255 ∧
      |(value (mul alpha sum).bits:ℝ)-(value alpha:ℝ)*target|≤(value alpha:ℝ)*E+9/16777216 := by
  have hab : |value alpha|≤1 := by rw [abs_of_nonneg ha.2.1];exact ha.2.2
  have hq : |value alpha*value sum|≤8 := by
    rw [abs_mul]
    exact ((mul_le_mul hab hsb (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)).trans (by norm_num)
  have hp := mul_small_error alpha sum 8 ha.1 hs (by norm_num) (by norm_num) hq
  have hsmall : |value (mul alpha sum).bits-value alpha*value sum|≤(9:Rat)/16777216 := hp.2.trans (by norm_num)
  have her : |(value (mul alpha sum).bits:ℝ)-(value alpha:ℝ)*(value sum:ℝ)|≤9/16777216 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hsmall
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hc
  have ha0 : (0:ℝ)≤(value alpha:ℝ) := by exact_mod_cast ha.2.1
  have hm : |(value alpha:ℝ)*(value sum:ℝ)-(value alpha:ℝ)*target|≤(value alpha:ℝ)*E := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ha0]
    exact mul_le_mul_of_nonneg_left he ha0
  refine ⟨hp.1,?_⟩
  have h := abs_sub_le (value (mul alpha sum).bits:ℝ) ((value alpha:ℝ)*(value sum:ℝ)) ((value alpha:ℝ)*target)
  linarith

def nonnegativeClampF32 (x : Bits) : Bits := if f32LEZero x then 0 else x

theorem nonnegativeClampF32_sound (x : Bits) (hf : exponent x<255) :
    exponent (nonnegativeClampF32 x)<255 ∧ (value (nonnegativeClampF32 x):ℝ)=max 0 (value x:ℝ) := by
  unfold nonnegativeClampF32
  rw [f32LEZero_finite x hf]
  split_ifs with h
  · simp at h
    have hr : (value x:ℝ)≤0 := by exact_mod_cast h
    constructor
    · norm_num [exponent,magnitude]
    · have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
      simp [hz,max_eq_left hr]
  · simp at h
    exact ⟨hf,by rw [max_eq_right (show (0:ℝ)≤(value x:ℝ) by exact_mod_cast h.le)]⟩

def rawViewCapF32 (ax ay : Bits) (view cap : BitVec3) : BitVec3 :=
  ⟨(mul ax (add cap.x view.x).bits).bits,(mul ay (add cap.y view.y).bits).bits,
    nonnegativeClampF32 (add cap.z view.z).bits⟩

noncomputable def rawViewCapReference (ax ay : Bits) (view cap : MtlxSpec.Transport.Vec) : MtlxSpec.Transport.Vec :=
  ![(value ax:ℝ)*(cap 0+view 0),(value ay:ℝ)*(cap 1+view 1),max 0 (cap 2+view 2)]

theorem rawViewCapF32_error (ax ay : Bits) (view cap : BitVec3)
    (V C : MtlxSpec.Transport.Vec) (Ev Ec : ℝ) (hax : UnitF32 ax) (hay : UnitF32 ay)
    (hv : view.Finite) (hc : cap.Finite)
    (hvb : ∀ i<3, |value (vecComponent view i)|≤2) (hcb : ∀ i<3, |value (vecComponent cap i)|≤2)
    (hve : ∀ (i : Nat) (hi : i<3), |(value (vecComponent view i):ℝ)-V ⟨i,hi⟩|≤Ev)
    (hce : ∀ (i : Nat) (hi : i<3), |(value (vecComponent cap i):ℝ)-C ⟨i,hi⟩|≤Ec) :
    (rawViewCapF32 ax ay view cap).Finite ∧
    |(value (rawViewCapF32 ax ay view cap).x:ℝ)-rawViewCapReference ax ay V C 0|≤(value ax:ℝ)*(Ec+Ev+5/16777216)+9/16777216 ∧
    |(value (rawViewCapF32 ax ay view cap).y:ℝ)-rawViewCapReference ax ay V C 1|≤(value ay:ℝ)*(Ec+Ev+5/16777216)+9/16777216 ∧
    |(value (rawViewCapF32 ax ay view cap).z:ℝ)-rawViewCapReference ax ay V C 2|≤Ec+Ev+5/16777216 := by
  have hx := capView_add_error cap.x view.x (C 0) (V 0) Ec Ev hc.1 hv.1 (hcb 0 (by omega)) (hvb 0 (by omega)) (hce 0 (by omega)) (hve 0 (by omega))
  have hy := capView_add_error cap.y view.y (C 1) (V 1) Ec Ev hc.2.1 hv.2.1 (hcb 1 (by omega)) (hvb 1 (by omega)) (hce 1 (by omega)) (hve 1 (by omega))
  have hz := capView_add_error cap.z view.z (C 2) (V 2) Ec Ev hc.2.2 hv.2.2 (hcb 2 (by omega)) (hvb 2 (by omega)) (hce 2 (by omega)) (hve 2 (by omega))
  have sx := capView_stretch_error ax _ _ _ hax hx.1 hx.2.1 hx.2.2
  have sy := capView_stretch_error ay _ _ _ hay hy.1 hy.2.1 hy.2.2
  have sz := nonnegativeClampF32_sound _ hz.1
  refine ⟨⟨sx.1,sy.1,sz.1⟩,sx.2,sy.2,?_⟩
  change |(value (nonnegativeClampF32 (add cap.z view.z).bits):ℝ)-max 0 (C 2+V 2)|≤_
  rw [sz.2]
  exact (maxZero_lipschitz _ _).trans hz.2.2

theorem unitVector_component_bound (v : MtlxSpec.Transport.Vec) (hv : MtlxSpec.Transport.dot v v=1)
    (i : Fin 3) : |v i|≤1 := by
  unfold MtlxSpec.Transport.dot at hv
  fin_cases i <;> dsimp at * <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

theorem component_error_implies_bound (v : BitVec3) (reference : MtlxSpec.Transport.Vec) (E : ℝ)
    (he : ∀ (i : Nat) (hi : i<3), |(value (vecComponent v i):ℝ)-reference ⟨i,hi⟩|≤E)
    (href : ∀ i, |reference i|≤1) (hE : E≤1) : ∀ i<3, |value (vecComponent v i)|≤2 := by
  intro i hi
  apply (Rat.cast_le (K := ℝ)).mp
  have h : |(value (vecComponent v i):ℝ)|≤2 := by
    have ha := abs_add_le ((value (vecComponent v i):ℝ)-reference ⟨i,hi⟩) (reference ⟨i,hi⟩)
    rw [sub_add_cancel] at ha
    linarith [he i hi,href ⟨i,hi⟩]
  simpa only [Rat.cast_abs,Rat.cast_ofNat] using h

theorem exactStretchedView_unit_of_certificate (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) :
    MtlxSpec.Transport.dot (exactStretchedView ax ay view) (exactStretchedView ax ay view)=1 := by
  obtain ⟨hi,_,_,_,_,_⟩ := certifyStretchedView_sources ax ay view out h
  have hz : (0:ℝ)<(value view.z:ℝ) := by exact_mod_cast hi.2.2.2.2.2
  unfold exactStretchedView
  rw [stretchedViewExpr_input_real]
  exact MtlxSpec.Transport.stretchedView_unit _ _ _ hz

theorem exactViewCapPoint_unit_of_certificate (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (i j : Nat) :
    MtlxSpec.Transport.dot (exactViewCapPoint ax ay view i j) (exactViewCapPoint ax ay view i j)=1 := by
  have ht := exactViewCapHeight_range ax ay view out h j
  exact MtlxSpec.Transport.capPoint_unit _ _ ht.1 ht.2

def RawViewCapError (out : BitVec3) (reference : MtlxSpec.Transport.Vec) (ex ey ez : ℝ) : Prop :=
  out.Finite ∧ |(value out.x:ℝ)-reference 0|≤ex ∧
    |(value out.y:ℝ)-reference 1|≤ey ∧ |(value out.z:ℝ)-reference 2|≤ez

theorem certifiedRawViewCap_global (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (hax : value ax≤1) (hay : value ay≤1)
    (i j : Nat) (hi : i<16777216) (hj : j<16777216) :
    RawViewCapError
      (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
        (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j)))
      (rawViewCapReference ax ay (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j))
      ((value ax:ℝ)*(1/256+52/16777216)+9/16777216)
      ((value ay:ℝ)*(1/256+52/16777216)+9/16777216) (1/256+52/16777216) := by
  obtain ⟨hinput,_,_,_,_,_⟩ := certifyStretchedView_sources ax ay view out h
  obtain ⟨hv,hLen,hZ,hZhi,hx,hy,hz⟩ := certifyStretchedView_sound ax ay view out h
  obtain ⟨hc,hcx,hcy,hcz⟩ := certifiedCapPoint_global ax ay view out h i j hi hj
  let E : ℝ := 1/256+31/16777216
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
    · exact hcz.trans (by dsimp [E];norm_num)
  have hvb := component_error_implies_bound _ _ _ hve
    (unitVector_component_bound _ (exactStretchedView_unit_of_certificate ax ay view out h)) (by norm_num)
  have hcb := component_error_implies_bound _ _ _ hce
    (unitVector_component_bound _ (exactViewCapPoint_unit_of_certificate ax ay view out h i j)) (by dsimp [E];norm_num)
  have he := rawViewCapF32_error ax ay _ _ _ _ (1/1048576) E
    ⟨hinput.1,hinput.2.2.2.1.le,hax⟩ ⟨hinput.2.1,hinput.2.2.2.2.1.le,hay⟩ hv hc hvb hcb hve hce
  unfold RawViewCapError
  have heq : E+1/1048576+5/16777216=1/256+52/16777216 := by dsimp [E];ring
  rwa [heq] at he


theorem rawViewCapReference_sampler (ax ay : Bits) (view : BitVec3) (i j : Nat) :
    rawViewCapReference ax ay (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j)=
      MtlxSpec.Transport.anisotropicCapRaw (value ax) (value ay)
        ![(value view.x:ℝ),(value view.y:ℝ),(value view.z:ℝ)]
        (value (uniform24Bits i)) (value (uniform24Bits j)) := by
  rw [exactViewCapPoint_sampler]
  unfold exactStretchedView
  rw [stretchedViewExpr_input_real]
  funext k
  fin_cases k <;> simp [rawViewCapReference,MtlxSpec.Transport.anisotropicCapRaw,
    MtlxSpec.Transport.capRaw,max_comm]


theorem certifiedRawViewCap_z_error (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (i j : Nat) (hj : j<16777216) :
    |(value (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).z:ℝ)-
      rawViewCapReference ax ay (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j) 2|≤49/16777216 := by
  have hs := certifiedStretchedZ_properties ax ay view out h
  have hz := capHeightF32_grid _ j hs.2.1.1 hs.2.1.2.1 hs.2.1.2.2 hj
  have hbC : |value (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))|≤2 :=
    abs_le.mpr ⟨by linarith [hz.2.1],hz.2.2.1⟩
  have hbS : |value (stretchedViewF32 ax ay view).z|≤2 := abs_le.mpr ⟨by linarith [hs.2.1.2.1],by linarith [hs.2.1.2.2]⟩
  have he := capView_add_error _ _ (exactViewCapHeight ax ay view j) (exactStretchedView ax ay view 2)
    (7/4194304) (1/1048576) hz.1 hs.2.1.1 hbC hbS (certifiedCapHeight_error ax ay view out h j hj) hs.2.2
  have hc := nonnegativeClampF32_sound _ he.1
  change |(value (nonnegativeClampF32 (add (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))
    (stretchedViewF32 ax ay view).z).bits):ℝ)-max 0 (exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2)|≤_
  rw [hc.2]
  exact (maxZero_lipschitz _ _).trans (he.2.2.trans (by norm_num))


theorem certifiedRawViewCap_bulk_positive_z (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (i j : Nat) (hj : j<16777216)
    (hbulk : j+64≤16777216) :
    0<value (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).z := by
  have hs := (certifiedStretchedZ_properties ax ay view out h).1
  have hu := uniform24Bits_range j
  have hu1 : (value (uniform24Bits j):ℝ)<1 := by exact_mod_cast hu.2
  have hgrid : (value (uniform24Bits j):ℝ)=(j:ℝ)/16777216 := by
    rw [(uniform24Bits_spec j).2,Nat.mod_eq_of_lt hj]
    push_cast
    rfl
  have hjr : (j:ℝ)+64≤16777216 := by exact_mod_cast hbulk
  have hmargin : (64:ℝ)/16777216≤1-(value (uniform24Bits j):ℝ) := by rw [hgrid];linarith
  have href : (64:ℝ)/16777216≤rawViewCapReference ax ay
      (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j) 2 := by
    change (64:ℝ)/16777216≤max 0 (exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2)
    have he : exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2=
        (1+exactStretchedView ax ay view 2)*(1-(value (uniform24Bits j):ℝ)) := by
      unfold exactViewCapHeight MtlxSpec.Transport.capZ
      ring
    have hm : (64:ℝ)/16777216≤exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2 := by
      rw [he]
      nlinarith
    exact hm.trans (le_max_right _ _)
  have he := abs_le.mp (certifiedRawViewCap_z_error ax ay view out h i j hj)
  have hp : (0:ℝ)<(value (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).z:ℝ) := by linarith [he.1]
  exact_mod_cast hp

end MtlxSpec.Certified
