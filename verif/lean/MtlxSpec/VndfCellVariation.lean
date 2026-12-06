import MtlxSpec.PreparedResponseTubes

/-! Real geometric variation across cap cells, before finite execution errors.
SPEC: MaterialX.PBRSpec.md L319-350
Positive radial and raw-length margins are explicit obligations.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem cap_radius_variation (z a dz m : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) (ha : -1 ≤ a ∧ a ≤ 1)
    (hd : |z-a| ≤ dz) (hm : 0<m) (hmargin : m ≤ Real.sqrt (1-a^2)) :
    |Real.sqrt (1-z^2)-Real.sqrt (1-a^2)| ≤ 2*dz/m := by
  have hzq : 0 ≤ 1-z^2 := by nlinarith
  have haq : 0 ≤ 1-a^2 := by nlinarith
  have hsum : |z+a| ≤ 2 := by apply abs_le.mpr;constructor <;> linarith
  have hprod := mul_le_mul hd hsum (abs_nonneg (z+a)) ((abs_nonneg _).trans hd)
  have hsq : |z^2-a^2| ≤ 2*dz := by
    rw [show z^2-a^2=(z-a)*(z+a) by ring,abs_mul]
    nlinarith
  apply nonnegative_root_error_away _ _ _ m (sqrt_nonneg _) (sqrt_nonneg _) hm
  · linarith [sqrt_nonneg (1-z^2)]
  · rw [Real.sq_sqrt hzq,Real.sq_sqrt haq]
    simpa [abs_sub_comm] using hsq

theorem radius_unit (z : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) : Real.sqrt (1-z^2) ≤ 1 := by
  have hq : 0 ≤ 1-z^2 := by nlinarith
  have hs := Real.sq_sqrt hq
  nlinarith [sqrt_nonneg (1-z^2),sq_nonneg z]

theorem radius_trig_variation (r a c b Er Et : ℝ)
    (hr : |r-a| ≤ Er) (ha : |a| ≤ 1) (hc : |c| ≤ 1) (ht : |c-b| ≤ Et) :
    |r*c-a*b| ≤ Er+Et := by
  have hp := mul_le_mul hr hc (abs_nonneg c) ((abs_nonneg _).trans hr)
  have hq := mul_le_mul ha ht (abs_nonneg (c-b)) (by norm_num : (0:ℝ) ≤ 1)
  have hid : r*c-a*b=(r-a)*c+a*(c-b) := by ring
  rw [hid]
  have hh := abs_add_le ((r-a)*c) (a*(c-b))
  rw [abs_mul,abs_mul] at hh
  nlinarith

theorem capPoint_cell_variation (phi phi0 z z0 dz dphi m : ℝ)
    (hz : -1 ≤ z ∧ z ≤ 1) (hz0 : -1 ≤ z0 ∧ z0 ≤ 1)
    (hdz : |z-z0| ≤ dz) (hdphi : |phi-phi0| ≤ dphi)
    (hm : 0<m) (hmargin : m ≤ Real.sqrt (1-z0^2)) :
    ∀ k, |capPoint phi z k-capPoint phi0 z0 k| ≤ max (2*dz/m+dphi) dz := by
  have hr := cap_radius_variation z z0 dz m hz hz0 hdz hm hmargin
  have hb : |Real.sqrt (1-z0^2)| ≤ 1 := by rw [abs_of_nonneg (sqrt_nonneg _)];exact radius_unit z0 hz0
  have hx := radius_trig_variation _ _ _ _ _ _ hr hb (abs_cos_le_one phi)
    ((abs_cos_sub_cos_le phi phi0).trans hdphi)
  have hy := radius_trig_variation _ _ _ _ _ _ hr hb (abs_sin_le_one phi)
    ((abs_sin_sub_sin_le phi phi0).trans hdphi)
  intro k
  fin_cases k
  · exact hx.trans (le_max_left _ _)
  · exact hy.trans (le_max_left _ _)
  · exact hdz.trans (le_max_right _ _)

theorem capZ_height_variation (s v a dv : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (hd : |v-a| ≤ dv) :
    |capZ s v-capZ s a| ≤ 2*dv := by
  have hid : capZ s v-capZ s a= -(1+s)*(v-a) := by unfold capZ;ring
  rw [hid,abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 1+s)]
  have he := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 1+s)
  have dv0 : 0 ≤ dv := (abs_nonneg _).trans hd
  nlinarith

theorem phase_variation (u a du : ℝ) (hd : |u-a| ≤ du) : |2*π*u-2*π*a| ≤ 7*du := by
  have hp : 0<π := Real.pi_pos
  have hpi : π<3.15 := Real.pi_lt_d2
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)]
  have he := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*π)
  have du0 : 0 ≤ du := (abs_nonneg _).trans hd
  nlinarith

def capCellVariationQ (du dv m : Rat) : Rat := max (4*dv/m+7*du) (2*dv)

theorem capSample_cell_variation (s : Vec) (hs : dot s s=1) (hsz : 0<s 2)
    (u v ua va du dv m : ℝ) (hv : 0 ≤ v ∧ v<1) (hva : 0 ≤ va ∧ va<1)
    (hdu : |u-ua| ≤ du) (hdv : |v-va| ≤ dv) (hm : 0<m)
    (hmargin : m ≤ Real.sqrt (1-(capZ (s 2) va)^2)) :
    ∀ k, |capSample s u v k-capSample s ua va k| ≤ max (4*dv/m+7*du) (2*dv) := by
  have hs1 := view_z_le_one s hs
  have hz := capZ_bounds (s 2) v hsz hs1 hv.1 hv.2
  have hza := capZ_bounds (s 2) va hsz hs1 hva.1 hva.2
  have hd := capZ_height_variation (s 2) v va dv ⟨hsz.le,hs1⟩ hdv
  have hp := phase_variation u ua du hdu
  have he := capPoint_cell_variation (2*π*u) (2*π*ua) (capZ (s 2) v) (capZ (s 2) va)
    (2*dv) (7*du) m ⟨hz.2.2,hz.2.1⟩ ⟨hza.2.2,hza.2.1⟩ hd hp hm hmargin
  simpa only [capSample,show 2*(2*dv)/m=4*dv/m by ring] using he

theorem rawViewCapReference_variation (ax ay : Bits) (s c a : Vec) (E : ℝ)
    (hax : 0 ≤ value ax ∧ value ax ≤ 1) (hay : 0 ≤ value ay ∧ value ay ≤ 1)
    (he : ∀ k, |c k-a k| ≤ E) :
    ∀ k, |rawViewCapReference ax ay s c k-rawViewCapReference ax ay s a k| ≤ E := by
  have hE : 0 ≤ E := (abs_nonneg _).trans (he 0)
  have mul_error (alpha : Bits) (ha : 0 ≤ value alpha ∧ value alpha ≤ 1) (k : Fin 3) :
      |(value alpha:ℝ)*(c k+s k)-(value alpha:ℝ)*(a k+s k)| ≤ E := by
    have h0 : (0:ℝ) ≤ (value alpha:ℝ) := by exact_mod_cast ha.1
    have h1 : (value alpha:ℝ) ≤ 1 := by exact_mod_cast ha.2
    rw [show (value alpha:ℝ)*(c k+s k)-(value alpha:ℝ)*(a k+s k)=(value alpha:ℝ)*(c k-a k) by ring,
      abs_mul,abs_of_nonneg h0]
    have hh := mul_le_mul_of_nonneg_left (he k) h0
    nlinarith
  intro k
  fin_cases k
  · exact mul_error ax hax 0
  · exact mul_error ay hay 1
  · have hh := maxZero_lipschitz (c 2+s 2) (a 2+s 2)
    have ht : |(c 2+s 2)-(a 2+s 2)| ≤ E := by simpa using he 2
    exact hh.trans ht

theorem real_raw_z_length_margin (raw : Vec) (L : ℝ) (hz : L ≤ raw 2) :
    L ≤ Real.sqrt (dot raw raw) := by
  have hs : (raw 2)^2 ≤ dot raw raw := by unfold dot;nlinarith [sq_nonneg (raw 0),sq_nonneg (raw 1)]
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq_eq_abs] at hh
  exact hz.trans ((le_abs_self _).trans hh)

theorem capRawReference_length_margin (ax ay : Bits) (s : Vec) (u v vmax : ℝ)
    (hs : 0 ≤ s 2) (hv : v ≤ vmax) (hvmax : vmax<1) :
    0<dot (rawViewCapReference ax ay s (capSample s u v)) (rawViewCapReference ax ay s (capSample s u v)) ∧
    1-vmax ≤ Real.sqrt (dot (rawViewCapReference ax ay s (capSample s u v))
      (rawViewCapReference ax ay s (capSample s u v))) := by
  have hz : 1-vmax ≤ rawViewCapReference ax ay s (capSample s u v) 2 := by
    change 1-vmax ≤ max 0 (capZ (s 2) v+s 2)
    have he : capZ (s 2) v+s 2=(1+s 2)*(1-v) := by unfold capZ;ring
    have hh : 1-vmax ≤ capZ (s 2) v+s 2 := by
      rw [he]
      nlinarith [mul_nonneg hs (by linarith : 0 ≤ 1-v)]
    exact hh.trans (le_max_right _ _)
  have hp : 0<rawViewCapReference ax ay s (capSample s u v) 2 := by linarith
  exact ⟨dot_self_pos_of_z _ hp,real_raw_z_length_margin _ _ hz⟩

theorem normalizedCap_cell_variation (ax ay : Bits) (s : Vec) (hs : dot s s=1) (hsz : 0<s 2)
    (hax : 0 ≤ value ax ∧ value ax ≤ 1) (hay : 0 ≤ value ay ∧ value ay ≤ 1)
    (u v ua va du dv m vmax : ℝ) (hv : 0 ≤ v ∧ v ≤ vmax) (hva : 0 ≤ va ∧ va ≤ vmax)
    (hvmax : vmax<1) (hdu : |u-ua| ≤ du) (hdv : |v-va| ≤ dv)
    (hm : 0<m) (hmargin : m ≤ Real.sqrt (1-(capZ (s 2) va)^2)) (k : Fin 3) :
    |normalizedReal (rawViewCapReference ax ay s (capSample s u v)) k-
      normalizedReal (rawViewCapReference ax ay s (capSample s ua va)) k| ≤
      6*max (4*dv/m+7*du) (2*dv)/(1-vmax) := by
  have he := capSample_cell_variation s hs hsz u v ua va du dv m
    ⟨hv.1,hv.2.trans_lt hvmax⟩ ⟨hva.1,hva.2.trans_lt hvmax⟩ hdu hdv hm hmargin
  have hraw := rawViewCapReference_variation ax ay s _ _ _ hax hay he
  have hlen := capRawReference_length_margin ax ay s u v vmax hsz.le hv.2 hvmax
  have halen := capRawReference_length_margin ax ay s ua va vmax hsz.le hva.2 hvmax
  exact normalized_component_error_margin _ _ _ _ hlen.1 halen.1 hraw (by linarith) hlen.2 k

theorem finite_half_cell_tube (actual anchor ideal idealAnchor : Vec) (F G : ℝ)
    (he : ∀ k, |actual k-ideal k| ≤ F) (ha : ∀ k, |anchor k-idealAnchor k| ≤ F)
    (hv : ∀ k, |ideal k-idealAnchor k| ≤ G) :
    ∀ k, |actual k-anchor k| ≤ 2*F+G := by
  intro k
  have h1 := abs_sub_le (actual k) (ideal k) (anchor k)
  have h2 := abs_sub_le (ideal k) (idealAnchor k) (anchor k)
  have h3 : |idealAnchor k-anchor k| ≤ F := by simpa only [abs_sub_comm] using ha k
  linarith [he k,hv k]

theorem normalizedReference_eq_anisotropicCapHalf (ax ay : Bits) (view : Vec) (u v : ℝ) :
    normalizedReal (rawViewCapReference ax ay (normalizedReal (anisoAxes (value ax) (value ay) view))
      (capSample (normalizedReal (anisoAxes (value ax) (value ay) view)) u v))=
      anisotropicCapHalf (value ax) (value ay) view u v := by
  have hr : rawViewCapReference ax ay (normalizedReal (anisoAxes (value ax) (value ay) view))
      (capSample (normalizedReal (anisoAxes (value ax) (value ay) view)) u v)=
      anisotropicCapRaw (value ax) (value ay) view u v := by
    funext k
    fin_cases k <;> simp [rawViewCapReference,anisotropicCapRaw,capRaw,max_comm]
  rw [hr]
  rfl

theorem anisotropicCapHalf_cell_variation (ax ay : Bits) (view : Vec) (hvz : 0<view 2)
    (hax : 0 ≤ value ax ∧ value ax ≤ 1) (hay : 0 ≤ value ay ∧ value ay ≤ 1)
    (u v ua va du dv m vmax : ℝ) (hv : 0 ≤ v ∧ v ≤ vmax) (hva : 0 ≤ va ∧ va ≤ vmax)
    (hvmax : vmax<1) (hdu : |u-ua| ≤ du) (hdv : |v-va| ≤ dv)
    (hm : 0<m) (hmargin : m ≤ Real.sqrt
      (1-(capZ (normalizedReal (anisoAxes (value ax) (value ay) view) 2) va)^2)) (k : Fin 3) :
    |anisotropicCapHalf (value ax) (value ay) view u v k-
      anisotropicCapHalf (value ax) (value ay) view ua va k| ≤
      6*max (4*dv/m+7*du) (2*dv)/(1-vmax) := by
  have he := normalizedCap_cell_variation ax ay _ (stretchedView_unit _ _ view hvz)
    (stretchedView_z_pos _ _ view hvz) hax hay u v ua va du dv m vmax hv hva hvmax hdu hdv hm hmargin k
  simpa only [normalizedReference_eq_anisotropicCapHalf] using he

end MtlxSpec.Certified
