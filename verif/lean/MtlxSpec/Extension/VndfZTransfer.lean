import MtlxSpec.VndfCellDirection
import MtlxSpec.VndfDirectionPerturbation

/-!
EXT-SUPPORT: EXT-001 — z-component transfer of the binary32 VNDF half-vector.

For a view along the normal the incidence cosine is the *z-component* of the half-vector.  The generic
direction transfer `|ĥ_f − ĥ_i| ≤ 2‖Δ‖/‖u‖` charges the large radial error `α·Er` additively; for the z
component the sharper

    |ũ_z/‖ũ‖ − v_z/‖v‖| ≤ (|ũ_z − v_z| + |v̂_z|·‖ũ − v‖)/‖ũ‖

multiplies it by the (small) ideal cosine `|v̂_z|`, so only the raw z error stays additive.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem zcomp_normalized_perturbation (u v : MtlxSpec.Transport.Vec)
    (hu : 0<MtlxSpec.Transport.dot u u) (hv : 0<MtlxSpec.Transport.dot v v) :
    |MtlxSpec.Transport.normalizedReal u 2-MtlxSpec.Transport.normalizedReal v 2|≤
      (|u 2-v 2|+|MtlxSpec.Transport.normalizedReal v 2| *
        Real.sqrt (MtlxSpec.Transport.dot (u-v) (u-v)))/Real.sqrt (MtlxSpec.Transport.dot u u) := by
  set a := Real.sqrt (MtlxSpec.Transport.dot u u) with ha
  set b := Real.sqrt (MtlxSpec.Transport.dot v v) with hb
  have ha0 : 0<a := Real.sqrt_pos.mpr hu
  have hb0 : 0<b := Real.sqrt_pos.mpr hv
  have hid : MtlxSpec.Transport.normalizedReal u 2-MtlxSpec.Transport.normalizedReal v 2=
      (u 2-v 2)/a+(MtlxSpec.Transport.normalizedReal v 2)*((b-a)/a) := by
    have hnu : MtlxSpec.Transport.normalizedReal u 2=u 2/a := rfl
    have hnv : MtlxSpec.Transport.normalizedReal v 2=v 2/b := rfl
    rw [hnu,hnv]
    field_simp
    ring
  have hnorm : |b-a|≤Real.sqrt (MtlxSpec.Transport.dot (u-v) (u-v)) := by
    have h1 := abs_norm_sub_norm_le (euclideanVec v) (euclideanVec u)
    have hd : euclideanVec v-euclideanVec u=euclideanVec (v-u) := by ext i;rfl
    rw [hd,euclideanVec_norm,euclideanVec_norm,euclideanVec_norm] at h1
    have hsw : MtlxSpec.Transport.dot (v-u) (v-u)=MtlxSpec.Transport.dot (u-v) (u-v) := by
      simp [MtlxSpec.Transport.dot]; ring
    rw [hsw] at h1
    exact h1
  rw [hid]
  calc |(u 2-v 2)/a+(MtlxSpec.Transport.normalizedReal v 2)*((b-a)/a)|
      ≤ |(u 2-v 2)/a|+|(MtlxSpec.Transport.normalizedReal v 2)*((b-a)/a)| := abs_add_le _ _
    _ = |u 2-v 2|/a+|MtlxSpec.Transport.normalizedReal v 2| *(|b-a|/a) := by
        rw [abs_div,abs_mul,abs_div,abs_of_pos ha0]
    _ ≤ |u 2-v 2|/a+|MtlxSpec.Transport.normalizedReal v 2| *
          (Real.sqrt (MtlxSpec.Transport.dot (u-v) (u-v))/a) := by
        gcongr
    _ = _ := by ring

theorem bulkRaw_ideal_z_error (raw : BitVec3) (ideal : MtlxSpec.Transport.Vec)
    (hf : raw.Finite) (hx : |Binary32.value raw.x|≤8) (hy : |Binary32.value raw.y|≤8) (hz : |Binary32.value raw.z|≤8)
    (hlo : (1:Rat)/2097152≤Binary32.value raw.z) (hideal : 0<MtlxSpec.Transport.dot ideal ideal)
    (ex ey ez : ℝ) (hex : |raw.realVector 0-ideal 0|≤ex)
    (hey : |raw.realVector 1-ideal 1|≤ey) (hez : |raw.realVector 2-ideal 2|≤ez) :
    |raw.normalizeF32.realVector 2-MtlxSpec.Transport.normalizedReal ideal 2|≤
      1/65536+(ez+|MtlxSpec.Transport.normalizedReal ideal 2| *Real.sqrt (ex^2+ey^2+ez^2))/
        Real.sqrt raw.normSquared := by
  have hzlo : (0:ℝ)<(Binary32.value raw.z:ℝ) := by
    have hp : (0:Rat)<Binary32.value raw.z := by linarith
    exact_mod_cast hp
  have hraw := MtlxSpec.Transport.dot_self_pos_of_z raw.realVector hzlo
  have hdot : MtlxSpec.Transport.dot raw.realVector raw.realVector=raw.normSquared := by
    simp [MtlxSpec.Transport.dot,BitVec3.realVector,BitVec3.normSquared,pow_two]
  have hfloat := bulkRaw_normalization_component_error raw hf hx hy hz hlo 2
  have hpert := zcomp_normalized_perturbation raw.realVector ideal hraw hideal
  rw [hdot] at hpert
  have hbox := raw_error_norm_bound raw.realVector ideal ex ey ez hex hey hez
  have hnum : |raw.realVector 2-ideal 2|+|MtlxSpec.Transport.normalizedReal ideal 2| *
      Real.sqrt (MtlxSpec.Transport.dot (raw.realVector-ideal) (raw.realVector-ideal)) ≤
      ez+|MtlxSpec.Transport.normalizedReal ideal 2| *Real.sqrt (ex^2+ey^2+ez^2) :=
    add_le_add hez (mul_le_mul_of_nonneg_left hbox (abs_nonneg _))
  have hdiv := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg raw.normSquared)
  have h := abs_sub_le (raw.normalizeF32.realVector 2) (MtlxSpec.Transport.normalizedReal raw.realVector 2)
    (MtlxSpec.Transport.normalizedReal ideal 2)
  linarith


theorem certifiedVndfHalf_z_error (ax ay : Binary32.Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (hax : Binary32.value ax≤1) (hay : Binary32.value ay≤1)
    (i j : Nat) (hi : i<16777216) (hj : j<16777216) (hbulk : j+64≤16777216)
    (Er : ℝ) (hEr : 0 ≤ Er) (hErHi : Er ≤ 1/256)
    (her : |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z (uniform24Bits j))):ℝ)-
      Real.sqrt (1-(exactViewCapHeight ax ay view j)^2)|≤Er) :
    let raw := rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))
    |(verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector 2-
      MtlxSpec.Transport.anisotropicCapHalf (Binary32.value ax) (Binary32.value ay)
        ![(Binary32.value view.x:ℝ),(Binary32.value view.y:ℝ),(Binary32.value view.z:ℝ)]
        (Binary32.value (uniform24Bits i)) (Binary32.value (uniform24Bits j)) 2|≤
      1/65536+(49/16777216+|MtlxSpec.Transport.anisotropicCapHalf (Binary32.value ax) (Binary32.value ay)
        ![(Binary32.value view.x:ℝ),(Binary32.value view.y:ℝ),(Binary32.value view.z:ℝ)]
        (Binary32.value (uniform24Bits i)) (Binary32.value (uniform24Bits j)) 2| *
        Real.sqrt (vndfCellRawErrorSquared ax ay Er))/Real.sqrt raw.normSquared := by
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
  have he := bulkRaw_ideal_z_error _ _ hb.1 (hb.2 0 (by omega)) (hb.2 1 (by omega)) (hb.2 2 (by omega))
    hlo href _ _ _ ex ey ez
  rw [rawViewCapReference_sampler] at he
  dsimp only [verifiedVndfHalfF32]
  rw [hn.2]
  exact he

end MtlxSpec.Certified
