import MtlxSpec.AlbedoUniformBudget
import MtlxSpec.AlbedoUniformPartition
import MtlxSpec.AnisotropicMaskHomogeneity
import MtlxSpec.VndfMeasureTransport

/-! The ideal response's visible-normal measure and UV integral agree.
SPEC: MaterialX.PBRSpec.md L319-350
This connects the checked cap integral to VNDF-weighted joint single-scatter
power. Native finite instructions and outgoing solid-angle transport are separate.
-/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable def albedoHalfEnv (mu alpha eta : ℝ) (half : Vec) (i : Nat) : ℝ :=
  match i with
  | 0 => mu
  | 1 => alpha
  | 2 => eta
  | 3 => half 0
  | 4 => half 1
  | 5 => half 2
  | _ => eta

/-- Ideal joint Fresnel/Smith power for a visible microfacet normal. The
transmitted direction is normalized, as in the ideal native sampler. -/
noncomputable def physicalAlbedoHalfResponse (mu alpha eta : ℝ) (half : Vec) : ℝ :=
  let view := albedoView mu
  let reflection := reflected view half
  let transmission := normalizedReal (transmitted eta view half)
  let f := MtlxSpec.nativeDielectricPowerFresnel eta (dot view half)
  f * anisotropicMask alpha alpha (view 0) (view 1) (view 2)
      (reflection 0) (reflection 1) (reflection 2) +
    (1-f) * anisotropicMask alpha alpha (view 0) (view 1) (view 2)
      (transmission 0) (transmission 1) (-(transmission 2))

theorem physicalAlbedoHalfResponse_expr (mu alpha eta : ℝ) (half : Vec) :
    physicalAlbedoHalfResponse mu alpha eta half =
      albedoPreparedJointExpr.real (albedoHalfEnv mu alpha eta half) := by
  rw [albedoPreparedJointExpr_real]
  unfold physicalAlbedoHalfResponse
  dsimp only
  rw [anisotropicMask_normalized]
  have hh : albedoStageHalf (albedoHalfEnv mu alpha eta half) = half := by
    funext k
    fin_cases k <;> rfl
  simp only [preparedPhysicalAlbedoResponse,albedoPhysicalScalars]
  simp only [albedoHalfEnv,hh]

theorem uniformAlbedoResponse_eq_physical (mu alpha eta u v : ℝ) :
    uniformAlbedoResponse mu alpha eta u v = physicalAlbedoHalfResponse mu alpha eta
      (anisotropicCapHalf alpha alpha (albedoView mu) u v) := by
  rw [physicalAlbedoHalfResponse_expr,albedoPreparedJointExpr_real]
  unfold uniformAlbedoResponse
  congr 2
  funext n
  unfold albedoStageEnv albedoHalfEnv
  rcases n with _ | _ | _ | _ | _ | _ | n <;> rfl

theorem physicalAlbedoHalfResponse_measurable (mu alpha eta : ℝ) :
    Measurable (physicalAlbedoHalfResponse mu alpha eta) := by
  change Measurable (fun half : Vec => physicalAlbedoHalfResponse mu alpha eta half)
  simp_rw [physicalAlbedoHalfResponse_expr]
  apply Expr.measurableParametric
  intro n
  rcases n with _ | _ | _ | _ | _ | _ | n
  all_goals first | exact measurable_const | exact measurable_pi_apply 0 |
    exact measurable_pi_apply 1 | exact measurable_pi_apply 2

theorem uniformAlbedoResponse_integrable (mu alpha eta : ℝ) (hm : 0 < mu) (he : 0 ≤ eta) :
    Integrable (fun p : ℝ × ℝ => uniformAlbedoResponse mu alpha eta p.1 p.2) capInputMeasure := by
  letI := capInputMeasure_probability
  apply (integrable_const (1:ℝ)).mono' (uniformAlbedoResponse_measurable mu alpha eta).aestronglyMeasurable
  change ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1), _
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with p hp
  have hb := uniformAlbedoResponse_unit mu alpha eta p.1 p.2 hm he hp.2.1 hp.2.2.le
  simpa only [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2

/-- The half-open sampler domain and the closed-endpoint iterated integral
have the same measure; their boundary differences are null. -/
theorem capInputMeasure_integral_eq_uv (f : ℝ × ℝ → ℝ) (hf : Integrable f capInputMeasure) :
    (∫ p, f p ∂capInputMeasure) = uvRectangleIntegral (fun u v => f (u,v)) 0 1 0 1 := by
  unfold capInputMeasure at hf ⊢
  rw [← Measure.prod_restrict] at hf ⊢
  rw [integral_prod f hf]
  simp_rw [integral_Ico_eq_integral_Ioc]
  simp only [uvRectangleIntegral,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

/-- Ideal joint single-scatter power integrated against the physical
visible-normal distribution, independent of any UV partition certificate. -/
noncomputable def visibleNormalAlbedo (mu alpha eta : ℝ) : ℝ :=
  ∫ h, physicalAlbedoHalfResponse mu alpha eta h
    ∂(MtlxSpec.anisotropicVisibleMeasure alpha alpha
      (albedoView mu 0) (albedoView mu 1) (albedoView mu 2)).map slopeHalf

theorem visibleNormalAlbedo_eq_uv (mu alpha eta : ℝ) (hm : 0 < mu) (ha : 0 < alpha) (he : 0 ≤ eta) :
    visibleNormalAlbedo mu alpha eta = uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) 0 1 0 1 := by
  unfold visibleNormalAlbedo
  rw [← vndf_actual_half_measure alpha alpha (albedoView mu) ha ha hm]
  unfold anisotropicCapSampleMeasure
  rw [integral_map (anisotropicCapHalf_measurable alpha alpha (albedoView mu)).aemeasurable
    (physicalAlbedoHalfResponse_measurable mu alpha eta).aestronglyMeasurable]
  simp_rw [← uniformAlbedoResponse_eq_physical]
  exact capInputMeasure_integral_eq_uv _ (uniformAlbedoResponse_integrable mu alpha eta hm he)

/-- The independent single-scatter budget is established for this defined
physical VNDF albedo, rather than supplied as an extra numerical oracle. -/
theorem visibleNormalAlbedo_unit (mu alpha eta : ℝ) (hm : 0 < mu) (ha : 0 < alpha) (he : 0 ≤ eta) :
    0 ≤ visibleNormalAlbedo mu alpha eta ∧ visibleNormalAlbedo mu alpha eta ≤ 1 := by
  rw [visibleNormalAlbedo_eq_uv mu alpha eta hm ha he]
  have hb : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      0 ≤ uniformAlbedoResponse mu alpha eta u v ∧ uniformAlbedoResponse mu alpha eta u v ≤ 1 := by
    intro u hu v hv
    exact uniformAlbedoResponse_unit mu alpha eta u v hm he hv.1 hv.2
  have hi := rectangle_integrable_of_measurable_bounded _ (uniformAlbedoResponse_measurable mu alpha eta)
    0 1 0 1 0 1 (by norm_num) (by norm_num) hb
  simpa using uvRectangleIntegral_fallback (uniformAlbedoResponse mu alpha eta)
    0 1 0 1 (by norm_num) (by norm_num) hi.1 hi.2 hb

/-- Checked numerical acceptance now bounds the VNDF-weighted physical power.
This theorem introduces no assumed integration/parameter-coverage identity. -/
theorem checkSafeUniformAlbedoIntegral_visible_sound (params : AlbedoParameterBox)
    (tree : UvPartition) (upper : Rat) (h : checkSafeUniformAlbedoIntegral params tree upper = true)
    (mu alpha eta : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hm0 : 0 < mu) (ha0 : 0 < alpha) (he0 : 0 ≤ eta) :
    visibleNormalAlbedo mu alpha eta ≤ (upper : ℝ) := by
  rw [visibleNormalAlbedo_eq_uv mu alpha eta hm0 ha0 he0]
  exact checkSafeUniformAlbedoIntegral_sound params tree upper h mu alpha eta hm ha he

end MtlxSpec.Certified
