import MtlxSpec.VndfNormalizeDirection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Normalization perturbation with an explicit input-length margin.
SPEC: MaterialX.PBRSpec.md L319-350 -/
namespace MtlxSpec.Certified
open Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem normalize_normed_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (hu : 0<‖u‖) (hv : 0<‖v‖) :
    ‖‖u‖⁻¹ • u-‖v‖⁻¹ • v‖≤2*‖u-v‖/‖u‖ := by
  have hid : ‖u‖⁻¹ • u-‖v‖⁻¹ • v=‖u‖⁻¹ • (u-v)+(‖u‖⁻¹-‖v‖⁻¹) • v := by module
  have hi : |‖u‖⁻¹-‖v‖⁻¹| *‖v‖=|‖v‖-‖u‖|/‖u‖ := by
    have hh : ‖u‖⁻¹-‖v‖⁻¹=(‖v‖-‖u‖)/(‖u‖*‖v‖) := by field_simp
    rw [hh,abs_div,abs_mul,abs_of_pos hu,abs_of_pos hv]
    field_simp
  have hn : |‖v‖-‖u‖|≤‖u-v‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le u v
  calc
    _ ≤ ‖‖u‖⁻¹ • (u-v)‖+‖(‖u‖⁻¹-‖v‖⁻¹) • v‖ := by rw [hid];exact norm_add_le _ _
    _ = ‖u-v‖/‖u‖+|‖v‖-‖u‖|/‖u‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_inv,abs_of_pos hu,hi]
      ring
    _ ≤ ‖u-v‖/‖u‖+‖u-v‖/‖u‖ := by
      have hh := div_le_div_of_nonneg_right hn hu.le
      linarith
    _ = _ := by ring

noncomputable def euclideanVec (v : MtlxSpec.Transport.Vec) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v

theorem euclideanVec_norm (v : MtlxSpec.Transport.Vec) :
    ‖euclideanVec v‖=Real.sqrt (MtlxSpec.Transport.dot v v) := by
  rw [EuclideanSpace.norm_eq]
  simp [euclideanVec,Fin.sum_univ_three,MtlxSpec.Transport.dot,Real.norm_eq_abs,pow_two]

theorem normalizedReal_perturbation (u v : MtlxSpec.Transport.Vec)
    (hu : 0<MtlxSpec.Transport.dot u u) (hv : 0<MtlxSpec.Transport.dot v v) (k : Fin 3) :
    |MtlxSpec.Transport.normalizedReal u k-MtlxSpec.Transport.normalizedReal v k|≤
      2*Real.sqrt (MtlxSpec.Transport.dot (u-v) (u-v))/Real.sqrt (MtlxSpec.Transport.dot u u) := by
  have hup : 0<‖euclideanVec u‖ := by rw [euclideanVec_norm];exact Real.sqrt_pos.mpr hu
  have hvp : 0<‖euclideanVec v‖ := by rw [euclideanVec_norm];exact Real.sqrt_pos.mpr hv
  have he := normalize_normed_perturbation (euclideanVec u) (euclideanVec v) hup hvp
  have hp := PiLp.norm_apply_le (‖euclideanVec u‖⁻¹ • euclideanVec u-‖euclideanVec v‖⁻¹ • euclideanVec v) k
  have hp' : |‖euclideanVec u‖⁻¹*u k-‖euclideanVec v‖⁻¹*v k|≤
      ‖‖euclideanVec u‖⁻¹ • euclideanVec u-‖euclideanVec v‖⁻¹ • euclideanVec v‖ := by
    simpa [euclideanVec,Real.norm_eq_abs] using hp
  have hd : euclideanVec u-euclideanVec v=euclideanVec (u-v) := by ext i;rfl
  rw [hd] at he
  simp only [euclideanVec_norm] at he
  simp only [euclideanVec_norm] at hp'
  have ht := hp'.trans he
  simpa [MtlxSpec.Transport.normalizedReal,div_eq_mul_inv,mul_comm] using ht

theorem raw_error_norm_bound (u v : MtlxSpec.Transport.Vec) (ex ey ez : ℝ)
    (hx : |u 0-v 0|≤ex) (hy : |u 1-v 1|≤ey) (hz : |u 2-v 2|≤ez) :
    Real.sqrt (MtlxSpec.Transport.dot (u-v) (u-v))≤Real.sqrt (ex^2+ey^2+ez^2) := by
  have hx0 := (abs_nonneg _).trans hx
  have hy0 := (abs_nonneg _).trans hy
  have hz0 := (abs_nonneg _).trans hz
  apply Real.sqrt_le_sqrt
  unfold MtlxSpec.Transport.dot
  simp only [Pi.sub_apply]
  have hxx := (sq_le_sq₀ (abs_nonneg (u 0-v 0)) hx0).mpr hx
  have hyy := (sq_le_sq₀ (abs_nonneg (u 1-v 1)) hy0).mpr hy
  have hzz := (sq_le_sq₀ (abs_nonneg (u 2-v 2)) hz0).mpr hz
  rw [sq_abs] at hxx hyy hzz
  nlinarith


theorem bulkRaw_ideal_direction_error (raw : BitVec3) (ideal : MtlxSpec.Transport.Vec)
    (hf : raw.Finite) (hx : |Binary32.value raw.x|≤8) (hy : |Binary32.value raw.y|≤8) (hz : |Binary32.value raw.z|≤8)
    (hlo : (1:Rat)/2097152≤Binary32.value raw.z) (hideal : 0<MtlxSpec.Transport.dot ideal ideal)
    (ex ey ez : ℝ) (hex : |raw.realVector 0-ideal 0|≤ex)
    (hey : |raw.realVector 1-ideal 1|≤ey) (hez : |raw.realVector 2-ideal 2|≤ez) (k : Fin 3) :
    |raw.normalizeF32.realVector k-MtlxSpec.Transport.normalizedReal ideal k|≤
      1/65536+2*Real.sqrt (ex^2+ey^2+ez^2)/Real.sqrt raw.normSquared := by
  have hzlo : (0:ℝ)<(Binary32.value raw.z:ℝ) := by
    have hp : (0:Rat)<Binary32.value raw.z := by linarith
    exact_mod_cast hp
  have hraw := MtlxSpec.Transport.dot_self_pos_of_z raw.realVector hzlo
  have hdot : MtlxSpec.Transport.dot raw.realVector raw.realVector=raw.normSquared := by
    simp [MtlxSpec.Transport.dot,BitVec3.realVector,BitVec3.normSquared,pow_two]
  have hfloat := bulkRaw_normalization_component_error raw hf hx hy hz hlo k
  have hpert := normalizedReal_perturbation raw.realVector ideal hraw hideal k
  rw [hdot] at hpert
  have hbox := raw_error_norm_bound raw.realVector ideal ex ey ez hex hey hez
  have hnum := mul_le_mul_of_nonneg_left hbox (by norm_num : (0:ℝ)≤2)
  have hdiv := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg raw.normSquared)
  have h := abs_sub_le (raw.normalizeF32.realVector k) (MtlxSpec.Transport.normalizedReal raw.realVector k)
    (MtlxSpec.Transport.normalizedReal ideal k)
  linarith

noncomputable def vndfRawDirectionErrorSquared (ax ay : Binary32.Bits) : ℝ :=
  ((Binary32.value ax:ℝ)*(1/256+52/16777216)+9/16777216)^2+
  ((Binary32.value ay:ℝ)*(1/256+52/16777216)+9/16777216)^2+(49/16777216)^2

theorem certifiedVndfHalf_bulk_direction_error (ax ay : Binary32.Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (hax : Binary32.value ax≤1) (hay : Binary32.value ay≤1)
    (i j : Nat) (hi : i<16777216) (hj : j<16777216) (hbulk : j+64≤16777216) (k : Fin 3) :
    let raw := rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))
    |(verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector k-
      MtlxSpec.Transport.anisotropicCapHalf (Binary32.value ax) (Binary32.value ay)
        ![(Binary32.value view.x:ℝ),(Binary32.value view.y:ℝ),(Binary32.value view.z:ℝ)]
        (Binary32.value (uniform24Bits i)) (Binary32.value (uniform24Bits j)) k|≤
      1/65536+2*Real.sqrt (vndfRawDirectionErrorSquared ax ay)/Real.sqrt raw.normSquared := by
  have hb := certifiedRawViewCap_bounds ax ay view out h hax hay i j hi hj
  have hlo := certifiedRawViewCap_bulk_z_lower ax ay view out h i j hj hbulk
  have hn := bulkRaw_normalize_finite _ hb.1 (hb.2 0 (by omega)) (hb.2 1 (by omega)) (hb.2 2 (by omega)) hlo
  obtain ⟨_,ex,ey,_⟩ := certifiedRawViewCap_global ax ay view out h hax hay i j hi hj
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

end MtlxSpec.Certified
