import MtlxSpec.OutgoingSlopeTransport
import MtlxSpec.AlbedoFresnelFloor
import MtlxSpec.AlbedoMeasureIdentity

/-! SPEC: MaterialX.PBRSpec.md L319-350, L572-590
The real outgoing single-scatter kernels integrate to visible-normal albedo.
-/

namespace MtlxSpec.Transport
open MeasureTheory
open MtlxSpec.Certified Binary32
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def outgoingTransmissionPower (alpha eta : ℝ) (view : Vec)
    (p : ℝ × ℝ) : ℝ :=
  let outgoing : Vec := fun i => -slopeHalf p i
  let half := reconstructTransmissionHalf eta view outgoing
  let fresnel := MtlxSpec.nativeDielectricPowerFresnel eta (dot view half)
  let mask := MtlxSpec.Certified.anisotropicMask alpha alpha (view 0) (view 1) (view 2)
    (outgoing 0) (outgoing 1) (-(outgoing 2))
  transmissionKernel (anisotropicVisibleHalfDensity alpha alpha view half) fresnel mask
    (nativeRefractionJacobian eta view half) (-(outgoing 2)) * (-(outgoing 2))

theorem outgoingTransmissionPower_pullback (alpha eta : ℝ) (view : Vec)
    (he : 0 < eta) (he1 : eta ≠ 1) (hv : dot view view = 1)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hregular : ∀ q ∈ s, dot (slopeHalf q) (slopeHalf q) = 1 ∧ 0 < slopeHalf q 2 ∧
      0 < 1 - eta^2 * (1 - (dot view (slopeHalf q))^2) ∧
      transmitted eta view (slopeHalf q) 2 < 0)
    (ha : 0 < alpha) (hvz : 0 < view 2)
    (hvisible : ∀ q ∈ s, 0 < dot view (slopeHalf q)) :
    ∫⁻ p in transmissionOutgoingSlope eta view '' s,
      ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal (outgoingTransmissionPower alpha eta view p) =
    ∫⁻ q in s, ENNReal.ofReal
      (MtlxSpec.anisotropicVisibleDensity alpha alpha (view 0) (view 1) (view 2) q *
        (1 - MtlxSpec.nativeDielectricPowerFresnel eta (dot view (slopeHalf q))) *
        MtlxSpec.Certified.anisotropicMask alpha alpha (view 0) (view 1) (view 2)
          (transmitted eta view (slopeHalf q) 0) (transmitted eta view (slopeHalf q) 1)
          (-(transmitted eta view (slopeHalf q) 2))) := by
  rw [transmissionOutgoingSlope_solidAngle eta view he he1 hv s hs hregular]
  apply setLIntegral_congr_fun hs
  intro q hq
  obtain ⟨hu, hz, hd, hout⟩ := hregular q hq
  let half := slopeHalf q
  let outgoing := transmitted eta view half
  let area := (snellScale eta (dot view half))^2 / snellRoot eta (dot view half)
  have hw := transmitted_unit eta view half hv hu hd.le
  have hn : dot (fun i => -outgoing i) (fun i => -outgoing i) = 1 := by
    calc
      _ = dot outgoing outgoing := by unfold dot; ring
      _ = 1 := hw
  have hchart : slopeHalf (transmissionOutgoingSlope eta view q) = fun i => -outgoing i :=
    slopeHalf_halfSlope _ hn (neg_pos.mpr hout)
  dsimp only
  unfold outgoingTransmissionPower
  rw [hchart]
  simp only [neg_neg]
  rw [reconstructTransmissionHalf_transmitted eta view half he he1 hu hz hd.le]
  have harea : nativeRefractionJacobian eta view half * area = 1 :=
    nativeJacobian_normal_derivative eta view half he he1 hu hd
  have hdensity := visibleSlopeDensity_chart alpha alpha view half ha ha hvz hz (hvisible q hq)
  rw [show halfSlope half = q from halfSlope_slopeHalf q] at hdensity
  have hareapos : 0 ≤ area * (half 2)^3 :=
    mul_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hz.le _)
  change ENNReal.ofReal (area * (half 2)^3) * _ = _
  rw [← ENNReal.ofReal_mul hareapos, hdensity]
  congr 1
  calc
    _ = (transmissionKernel _ _ _ _ _ * (-outgoing 2) * area) * (half 2)^3 := by ring
    _ = _ := by
      rw [transmissionKernel_pullback _ _ _ _ _ area (neg_ne_zero.mpr hout.ne) harea]
      ring

noncomputable def visibleTransmissionHalfPower (alpha eta : ℝ) (view half : Vec) : ℝ :=
  let outgoing := normalizedReal (transmitted eta view half)
  (1 - MtlxSpec.nativeDielectricPowerFresnel eta (dot view half)) *
    MtlxSpec.Certified.anisotropicMask alpha alpha (view 0) (view 1) (view 2)
      (outgoing 0) (outgoing 1) (-(outgoing 2))

noncomputable def visibleTransmissionSlopePower (alpha eta : ℝ) (view : Vec)
    (q : ℝ × ℝ) : ℝ :=
  MtlxSpec.anisotropicVisibleDensity alpha alpha (view 0) (view 1) (view 2) q *
    visibleTransmissionHalfPower alpha eta view (slopeHalf q)

theorem visibleTransmissionSlopePower_zero_off (alpha eta : ℝ) (view : Vec)
    (hv : dot view view = 1) (q : ℝ × ℝ) (hq : q ∉ regularTransmissionSlopes eta view) :
    visibleTransmissionSlopePower alpha eta view q = 0 := by
  have hz : 0 < slopeHalf q 2 := normalizedReal_z_pos _ (by simp)
  have hu : dot (slopeHalf q) (slopeHalf q) = 1 :=
    normalizedReal_unit _ (dot_self_pos_of_z _ (by simp))
  by_cases hc : 0 < dot view (slopeHalf q)
  · by_cases hg : 0 < 1 - eta^2 * (1 - (dot view (slopeHalf q))^2)
    · have hout : 0 ≤ transmitted eta view (slopeHalf q) 2 := by
        by_contra! h
        exact hq ⟨hc, hg, h⟩
      simp [visibleTransmissionSlopePower, visibleTransmissionHalfPower,
        normalizedReal_transmitted_eq eta view (slopeHalf q) hv hu hg.le,
        MtlxSpec.Certified.anisotropicMask, neg_nonpos.mpr hout]
    · simp [visibleTransmissionSlopePower, visibleTransmissionHalfPower,
        tir_fresnel eta _ (le_of_not_gt hg)]
  · have hside : view 2 + view 0 * q.1 + view 1 * q.2 ≤ 0 := by
      have hn := mt (visibleSlope_iff view _ hz).mpr hc
      simpa only [halfSlope_slopeHalf] using le_of_not_gt hn
    simp [visibleTransmissionSlopePower, MtlxSpec.anisotropicVisibleDensity,
      max_eq_left hside]

theorem outgoingTransmissionPower_global (alpha eta : ℝ) (view : Vec)
    (he : 0 < eta) (he1 : eta ≠ 1) (hv : dot view view = 1)
    (ha : 0 < alpha) (hvz : 0 < view 2) :
    ∫⁻ p in transmissionOutgoingSlope eta view '' regularTransmissionSlopes eta view,
      ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal (outgoingTransmissionPower alpha eta view p) =
    ∫⁻ q, ENNReal.ofReal (visibleTransmissionSlopePower alpha eta view q) := by
  let s := regularTransmissionSlopes eta view
  have hs : MeasurableSet s := regularTransmissionSlopes_measurable eta view
  have hregular q (hq : q ∈ s) :
      dot (slopeHalf q) (slopeHalf q) = 1 ∧ 0 < slopeHalf q 2 ∧
      0 < 1 - eta^2 * (1 - (dot view (slopeHalf q))^2) ∧
      transmitted eta view (slopeHalf q) 2 < 0 :=
    ⟨normalizedReal_unit _ (dot_self_pos_of_z _ (by simp)),
      normalizedReal_z_pos _ (by simp), hq.2⟩
  have hvisible q (hq : q ∈ s) : 0 < dot view (slopeHalf q) := hq.1
  rw [outgoingTransmissionPower_pullback alpha eta view he he1 hv s hs hregular ha hvz hvisible]
  let g := fun q => ENNReal.ofReal (visibleTransmissionSlopePower alpha eta view q)
  have hzero : ∫⁻ q in sᶜ, g q = 0 := by
    calc
      _ = ∫⁻ q in sᶜ, (0 : ℝ≥0∞) := by
        apply setLIntegral_congr_fun hs.compl
        intro q hq
        simp [g, visibleTransmissionSlopePower_zero_off alpha eta view hv q hq]
      _ = _ := by simp
  rw [← lintegral_add_compl g hs, hzero, add_zero]
  apply setLIntegral_congr_fun hs
  intro q hq
  obtain ⟨hu, _, hd, _⟩ := hregular q hq
  simp only [g, visibleTransmissionSlopePower, visibleTransmissionHalfPower, mul_assoc,
    normalizedReal_transmitted_eq eta view (slopeHalf q) hv hu hd.le]

theorem outgoingTransmissionPower_vndf (alpha eta : ℝ) (view : Vec)
    (he : 0 < eta) (he1 : eta ≠ 1) (hv : dot view view = 1)
    (ha : 0 < alpha) (hvz : 0 < view 2) :
    ∫⁻ p in transmissionOutgoingSlope eta view '' regularTransmissionSlopes eta view,
      ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal (outgoingTransmissionPower alpha eta view p) =
    ∫⁻ uv, ENNReal.ofReal
      (visibleTransmissionHalfPower alpha eta view
        (anisotropicCapHalf alpha alpha view uv.1 uv.2)) ∂capInputMeasure := by
  rw [outgoingTransmissionPower_global alpha eta view he he1 hv ha hvz]
  simp only [visibleTransmissionSlopePower,
    ENNReal.ofReal_mul (MtlxSpec.anisotropicVisibleDensity_nonneg _ _ _ _ _ ha ha hvz _)]
  rw [vndf_actual_global_integral alpha alpha view ha ha hvz, capInputMeasure_eq_interior]
  apply setLIntegral_congr_fun vndfUvDomain_measurable
  intro uv huv
  have hh := anisotropicCapHalf_visible alpha alpha view hvz uv.1 uv.2 huv.2.1.le huv.2.2
  simp only [slopeHalf_halfSlope _ hh.1 hh.2.1]

noncomputable def outgoingReflectionPower (alpha eta : ℝ) (view : Vec) (p : ℝ × ℝ) : ℝ :=
  let outgoing := slopeHalf p
  let half := capHalf view outgoing
  let scaled := inverseAnisoAxes alpha alpha half
  let d := 1 / (Real.pi * alpha * alpha * (dot scaled scaled)^2)
  let lv := MtlxSpec.anisotropicSmithLambda alpha alpha (view 0) (view 1) (view 2)
  let ll := MtlxSpec.anisotropicSmithLambda alpha alpha (outgoing 0) (outgoing 1) (outgoing 2)
  reflectionKernel d (MtlxSpec.nativeDielectricPowerFresnel eta (dot view half))
    (1 / (1 + lv + ll)) (view 2) (outgoing 2) * outgoing 2

noncomputable def visibleReflectionHalfPower (alpha eta : ℝ) (view half : Vec) : ℝ :=
  let outgoing := reflected view half
  MtlxSpec.nativeDielectricPowerFresnel eta (dot view half) *
    MtlxSpec.Certified.anisotropicMask alpha alpha (view 0) (view 1) (view 2)
      (outgoing 0) (outgoing 1) (outgoing 2)

theorem outgoingReflectionPower_mul_area (alpha eta : ℝ) (view half : Vec)
    (hv : dot view view = 1) (hvz : 0 < view 2) (hh : visibleHalfDomain view half)
    (hout : 0 < reflected view half 2) :
    outgoingReflectionPower alpha eta view (halfSlope (reflected view half)) *
      (4 * dot view half) =
    anisotropicVisibleHalfDensity alpha alpha view half *
      visibleReflectionHalfPower alpha eta view half := by
  let w := reflected view half
  let lv := MtlxSpec.anisotropicSmithLambda alpha alpha (view 0) (view 1) (view 2)
  let ll := MtlxSpec.anisotropicSmithLambda alpha alpha (w 0) (w 1) (w 2)
  let g1 := 1 / (1 + lv)
  let g2 := 1 / (1 + lv + ll)
  have hlv : 0 ≤ lv := MtlxSpec.anisotropicSmithLambda_nonneg _ _ _ _ _ hvz
  have hll : 0 ≤ ll := MtlxSpec.anisotropicSmithLambda_nonneg _ _ _ _ _ hout
  have h1 : 0 < 1 + lv := by linarith
  have h2 : 0 < 1 + lv + ll := by linarith
  have hg1 : g1 ≠ 0 := div_ne_zero one_ne_zero h1.ne'
  have hmask : g2 / g1 = MtlxSpec.smithVisibleFraction lv ll := by
    unfold g2 g1 MtlxSpec.smithVisibleFraction
    field_simp [h1.ne', h2.ne']
  unfold outgoingReflectionPower visibleReflectionHalfPower
  rw [slopeHalf_halfSlope w (reflected_unit view half hv hh.1) hout]
  dsimp only
  rw [show capHalf view w = half from reflected_capHalf_inverse view half hh]
  rw [reflectionKernel_pullback _ _ g1 _ _ _ _ hvz.ne' hout.ne' hg1, hmask,
    anisotropicVisibleHalfDensity_smith alpha alpha view half hvz,
    max_eq_right hh.2.2.le, MtlxSpec.Certified.anisotropicMask_smithVisibleFraction _ _ _ _ _ _ _ _ hvz hout]
  ring

noncomputable def visibleReflectionSlopePower (alpha eta : ℝ) (view : Vec)
    (q : ℝ × ℝ) : ℝ :=
  MtlxSpec.anisotropicVisibleDensity alpha alpha (view 0) (view 1) (view 2) q *
    visibleReflectionHalfPower alpha eta view (slopeHalf q)

theorem visibleReflectionSlopePower_zero_off (alpha eta : ℝ) (view : Vec)
    (q : ℝ × ℝ) (hq : q ∉ regularReflectionSlopes view) :
    visibleReflectionSlopePower alpha eta view q = 0 := by
  have hz : 0 < slopeHalf q 2 := normalizedReal_z_pos _ (by simp)
  by_cases hc : 0 < dot view (slopeHalf q)
  · have ho : reflected view (slopeHalf q) 2 ≤ 0 :=
      le_of_not_gt (fun hp => hq ⟨hc, hp⟩)
    simp [visibleReflectionSlopePower, visibleReflectionHalfPower,
      MtlxSpec.Certified.anisotropicMask, ho]
  · have hside : view 2 + view 0 * q.1 + view 1 * q.2 ≤ 0 := by
      have hn := mt (visibleSlope_iff view _ hz).mpr hc
      simpa only [halfSlope_slopeHalf] using le_of_not_gt hn
    simp [visibleReflectionSlopePower, MtlxSpec.anisotropicVisibleDensity, max_eq_left hside]

theorem outgoingReflectionPower_global (alpha eta : ℝ) (view : Vec)
    (hv : dot view view = 1) (ha : 0 < alpha) (hvz : 0 < view 2) :
    ∫⁻ p, ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal (outgoingReflectionPower alpha eta view p) =
    ∫⁻ q, ENNReal.ofReal (visibleReflectionSlopePower alpha eta view q) := by
  rw [reflectionOutgoingSlope_solidAngle view hv hvz]
  let s := regularReflectionSlopes view
  let g := fun q => ENNReal.ofReal (visibleReflectionSlopePower alpha eta view q)
  have hs : MeasurableSet s := regularReflectionSlopes_measurable view
  have hzero : ∫⁻ q in sᶜ, g q = 0 := by
    calc
      _ = ∫⁻ q in sᶜ, (0 : ℝ≥0∞) := by
        apply setLIntegral_congr_fun hs.compl
        intro q hq
        simp [g, visibleReflectionSlopePower_zero_off alpha eta view q hq]
      _ = _ := by simp
  rw [← lintegral_add_compl g hs, hzero, add_zero]
  apply setLIntegral_congr_fun hs
  intro q hq
  have hq' : 0 < dot view (slopeHalf q) ∧ 0 < reflected view (slopeHalf q) 2 := hq
  have hz : 0 < slopeHalf q 2 := normalizedReal_z_pos _ (by simp)
  have hu : dot (slopeHalf q) (slopeHalf q) = 1 :=
    normalizedReal_unit _ (dot_self_pos_of_z _ (by simp))
  have hpart := outgoingReflectionPower_mul_area alpha eta view (slopeHalf q)
    hv hvz ⟨hu, hz, hq'.1⟩ hq'.2
  have hdensity := visibleSlopeDensity_chart alpha alpha view (slopeHalf q) ha ha hvz hz hq'.1
  rw [halfSlope_slopeHalf] at hdensity
  dsimp only [g, visibleReflectionSlopePower]
  have hpos : 0 ≤ 4 * dot view (slopeHalf q) * (slopeHalf q 2)^3 := by
    positivity [hq'.1, hz]
  rw [← ENNReal.ofReal_mul hpos, hdensity]
  congr 1
  calc
    _ = (outgoingReflectionPower alpha eta view (halfSlope (reflected view (slopeHalf q))) *
        (4 * dot view (slopeHalf q))) * (slopeHalf q 2)^3 := by
      unfold reflectionOutgoingSlope
      ring
    _ = _ := by rw [hpart]; ring

theorem outgoingReflectionPower_vndf (alpha eta : ℝ) (view : Vec)
    (hv : dot view view = 1) (ha : 0 < alpha) (hvz : 0 < view 2) :
    ∫⁻ p, ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal (outgoingReflectionPower alpha eta view p) =
    ∫⁻ uv, ENNReal.ofReal
      (visibleReflectionHalfPower alpha eta view
        (anisotropicCapHalf alpha alpha view uv.1 uv.2)) ∂capInputMeasure := by
  rw [outgoingReflectionPower_global alpha eta view hv ha hvz]
  simp only [visibleReflectionSlopePower,
    ENNReal.ofReal_mul (MtlxSpec.anisotropicVisibleDensity_nonneg _ _ _ _ _ ha ha hvz _)]
  rw [vndf_actual_global_integral alpha alpha view ha ha hvz, capInputMeasure_eq_interior]
  apply setLIntegral_congr_fun vndfUvDomain_measurable
  intro uv huv
  have hh := anisotropicCapHalf_visible alpha alpha view hvz uv.1 uv.2 huv.2.1.le huv.2.2
  simp only [slopeHalf_halfSlope _ hh.1 hh.2.1]

theorem visibleReflectionHalfPower_measurable (alpha eta : ℝ) (view : Vec) :
    Measurable (visibleReflectionHalfPower alpha eta view) := by
  let env (h : Vec) (i : Nat) : ℝ := match i with
    | 0 | 1 => alpha
    | 2 => eta
    | 3 => dot view h
    | 4 => view 0
    | 5 => view 1
    | 6 => view 2
    | 7 => reflected view h 0
    | 8 => reflected view h 1
    | 9 => reflected view h 2
    | _ => 0
  have hpower : visibleReflectionHalfPower alpha eta view = fun h =>
      MtlxSpec.Certified.anisotropicReflectionPowerExpr.real (env h) := by
    funext h
    simp only [anisotropicReflectionPowerExpr, Expr.real, anisotropicFresnelExpr,
      fresnelPowerExpr_real, anisotropicMaskExpr_real]
    rfl
  rw [hpower]
  apply Expr.measurableParametric
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp only [env, reflected, dot] <;> fun_prop

/-- The independently defined outgoing kernels account for the same ideal power
as the installed visible-normal albedo on the regular, non-matched branch. -/
theorem outgoingPower_eq_visibleNormalAlbedo (mu alpha eta : ℝ)
    (hm : 0 < mu) (hm1 : mu ≤ 1) (ha : 0 < alpha) (he : 0 < eta) (he1 : eta ≠ 1) :
    (∫⁻ p, ENNReal.ofReal ((slopeHalf p 2)^3) *
      ENNReal.ofReal (outgoingReflectionPower alpha eta (Certified.albedoView mu) p)) +
    (∫⁻ p in transmissionOutgoingSlope eta (Certified.albedoView mu) ''
        regularTransmissionSlopes eta (Certified.albedoView mu),
      ENNReal.ofReal ((slopeHalf p 2)^3) *
        ENNReal.ofReal (outgoingTransmissionPower alpha eta (Certified.albedoView mu) p)) =
    ENNReal.ofReal (Certified.visibleNormalAlbedo mu alpha eta) := by
  let view := Certified.albedoView mu
  let half (uv : ℝ × ℝ) := anisotropicCapHalf alpha alpha view uv.1 uv.2
  let r : (ℝ × ℝ) → ℝ≥0∞ := fun uv => ENNReal.ofReal (visibleReflectionHalfPower alpha eta view (half uv))
  let t : (ℝ × ℝ) → ℝ≥0∞ := fun uv => ENNReal.ofReal (visibleTransmissionHalfPower alpha eta view (half uv))
  have hv : dot view view = 1 := Certified.albedoView_unit mu hm.le hm1
  have hmview : 0 < view 2 := hm
  rw [outgoingReflectionPower_vndf alpha eta view hv ha hmview,
    outgoingTransmissionPower_vndf alpha eta view he he1 hv ha hmview]
  change (∫⁻ uv, r uv ∂capInputMeasure) + (∫⁻ uv, t uv ∂capInputMeasure) = _
  have hr : Measurable r :=
    ((visibleReflectionHalfPower_measurable alpha eta view).comp
      (anisotropicCapHalf_measurable alpha alpha view)).ennreal_ofReal
  rw [← lintegral_add_left hr t]
  rw [Certified.visibleNormalAlbedo_eq_uv mu alpha eta hm ha he.le,
    ← Certified.capInputMeasure_integral_eq_uv _ (Certified.uniformAlbedoResponse_integrable mu alpha eta hm he.le)]
  have hin := Certified.uniformAlbedoResponse_integrable mu alpha eta hm he.le
  rw [ofReal_integral_eq_lintegral_ofReal hin]
  · rw [capInputMeasure_eq_interior]
    apply setLIntegral_congr_fun vndfUvDomain_measurable
    intro uv huv
    have hh := anisotropicCapHalf_visible alpha alpha view hmview uv.1 uv.2 huv.2.1.le huv.2.2
    have hf := MtlxSpec.nativeDielectricPowerFresnel_range eta (dot view (half uv)) he.le hh.2.2.le
    have hmask := Certified.anisotropicMask_range
    have hR : 0 ≤ visibleReflectionHalfPower alpha eta view (half uv) :=
      mul_nonneg hf.1 (hmask _ _ _ _ _ _ _ _ hmview).1
    have hT : 0 ≤ visibleTransmissionHalfPower alpha eta view (half uv) :=
      mul_nonneg (sub_nonneg.mpr hf.2) (hmask _ _ _ _ _ _ _ _ hmview).1
    dsimp only
    rw [Certified.uniformAlbedoResponse_eq_physical]
    exact (ENNReal.ofReal_add hR hT).symm
  · rw [capInputMeasure_eq_interior]
    filter_upwards [ae_restrict_mem vndfUvDomain_measurable] with uv huv
    exact (Certified.uniformAlbedoResponse_unit mu alpha eta uv.1 uv.2 hm he.le
      huv.2.1.le huv.2.2.le).1

private theorem matched_fresnel_zero (c : ℝ) (hc : 0 < c) :
    MtlxSpec.nativeDielectricPowerFresnel 1 c = 0 := by
  unfold MtlxSpec.nativeDielectricPowerFresnel
  rw [show (1 : ℝ) - 1^2 * (1 - c^2) = c^2 by ring]
  simp [not_le.mpr (sq_pos_of_pos hc), Real.sqrt_sq hc.le, MtlxSpec.interfacePower]

/-- The continuous reflection lobe vanishes at matched index. -/
theorem matched_outgoingReflectionPower_zero (alpha : ℝ) (view : Vec)
    (hv : dot view view = 1) (hvz : 0 < view 2) (p : ℝ × ℝ) :
    outgoingReflectionPower alpha 1 view p = 0 := by
  have hz : 0 < slopeHalf p 2 := normalizedReal_z_pos _ (by simp)
  have hu : dot (slopeHalf p) (slopeHalf p) = 1 :=
    normalizedReal_unit _ (dot_self_pos_of_z _ (by simp))
  have hh := capHalf_mem_visible view (slopeHalf p) hv ⟨hu, by linarith⟩
  unfold outgoingReflectionPower reflectionKernel
  dsimp only
  rw [matched_fresnel_zero _ hh.2.2]
  simp

/-- SPEC: MaterialX.PBRSpec.md L572-590
Matched-index transmission is an outgoing atom in direction `-view`. -/
noncomputable def matchedTransmissionPower (alpha : ℝ) (view : Vec) : ℝ :=
  Certified.anisotropicMask alpha alpha (view 0) (view 1) (view 2)
    (-view 0) (-view 1) (view 2)

/-- SPEC: MaterialX.PBRSpec.md L572-590
Outgoing power measure for the matched-index branch. -/
noncomputable def matchedTransmissionMeasure (alpha : ℝ) (view : Vec) : Measure Vec :=
  ENNReal.ofReal (matchedTransmissionPower alpha view) • Measure.dirac (fun i => -view i)

theorem matchedTransmissionPower_eq_visibleNormalAlbedo (mu alpha : ℝ)
    (hm : 0 < mu) (hm1 : mu ≤ 1) (ha : 0 < alpha) :
    matchedTransmissionPower alpha (Certified.albedoView mu) =
      Certified.visibleNormalAlbedo mu alpha 1 := by
  let view := Certified.albedoView mu
  have hv : dot view view = 1 := Certified.albedoView_unit mu hm.le hm1
  have hmview : 0 < view 2 := hm
  have hi := Certified.uniformAlbedoResponse_integrable mu alpha 1 hm (by norm_num)
  rw [Certified.visibleNormalAlbedo_eq_uv mu alpha 1 hm ha (by norm_num),
    ← Certified.capInputMeasure_integral_eq_uv _ hi]
  have hp : ∀ᵐ uv ∂capInputMeasure, Certified.uniformAlbedoResponse mu alpha 1 uv.1 uv.2 =
      matchedTransmissionPower alpha view := by
    rw [capInputMeasure_eq_interior]
    filter_upwards [ae_restrict_mem vndfUvDomain_measurable] with uv huv
    let half := anisotropicCapHalf alpha alpha view uv.1 uv.2
    have hh := anisotropicCapHalf_visible alpha alpha view hmview uv.1 uv.2 huv.2.1.le huv.2.2
    have hnorm : normalizedReal (transmitted 1 view half) = transmitted 1 view half := by
      apply normalizedReal_transmitted_eq 1 view half hv hh.1
      nlinarith [sq_nonneg (dot view half)]
    rw [Certified.uniformAlbedoResponse_eq_physical]
    change visibleReflectionHalfPower alpha 1 view half +
      visibleTransmissionHalfPower alpha 1 view half = _
    have hf : MtlxSpec.nativeDielectricPowerFresnel 1 (dot view half) = 0 :=
      matched_fresnel_zero _ hh.2.2
    unfold visibleReflectionHalfPower visibleTransmissionHalfPower
    dsimp only
    rw [hf, hnorm, transmitted_matched_index view half hh.2.2.le]
    simp [matchedTransmissionPower]
  rw [integral_congr_ae hp]
  let := capInputMeasure_probability
  simp [view]

theorem matchedTransmissionMeasure_mass (mu alpha : ℝ)
    (hm : 0 < mu) (hm1 : mu ≤ 1) (ha : 0 < alpha) :
    matchedTransmissionMeasure alpha (Certified.albedoView mu) Set.univ =
      ENNReal.ofReal (Certified.visibleNormalAlbedo mu alpha 1) := by
  simp [matchedTransmissionMeasure, matchedTransmissionPower_eq_visibleNormalAlbedo mu alpha hm hm1 ha]

end MtlxSpec.Transport
