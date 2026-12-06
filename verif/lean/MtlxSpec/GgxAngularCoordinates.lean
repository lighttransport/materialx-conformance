import MtlxSpec.GgxHalfMeasure
import MtlxSpec.MicrofacetTransport

/-!
# Angular coordinate adapters for normal-view GGX
SPEC: MaterialX.PBRSpec.md L284-347
The cosine change of variables supplies the spherical sin(theta) measure.
Reflection maps its accepted half-vector interval onto the incident hemisphere.
These ideal-real adapters do not supply native finite-arithmetic reserves.
-/
namespace MtlxSpec.Certified
open Real Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem hemisphere_cosine_integral (f : ℝ → ℝ) :
    (∫ theta in (0:ℝ)..π/2, f (cos theta)*sin theta)=∫ c in (0:ℝ)..1, f c := by
  have h := integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0:ℝ)) (b := π/2) (f := cos) (f' := fun theta => -sin theta) (g := f)
    continuous_cos.continuousOn
    (fun theta ht => hasDerivAt_cos theta)
    (by
      intro theta ht
      have hp : 0 ≤ π/2 := by positivity
      simp only [min_eq_left hp,max_eq_right hp] at ht
      exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2,pi_pos])))
  simp only [cos_zero,cos_pi_div_two,Function.comp_apply,mul_neg,integral_neg] at h
  rw [intervalIntegral.integral_symm (a := (0:ℝ)) (b := 1)] at h
  linarith

theorem projectedGgx_spherical_transport (alpha : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (power : ℝ → ℝ) :
    (∫ theta in (0:ℝ)..π/2, power (cos theta)*projectedGgxDensity alpha (cos theta)*sin theta)=
      ∫ t in (0:ℝ)..1, 2*t*power (normalGgxHalfCos alpha t) := by
  rw [hemisphere_cosine_integral (fun c => power c*projectedGgxDensity alpha c)]
  exact projectedGgx_integral_transport alpha ha ha1 power

noncomputable def reflectionThreshold : ℝ := sqrt (1/2)

theorem reflectionThreshold_range : 0 ≤ reflectionThreshold ∧ reflectionThreshold ≤ 1 := by
  unfold reflectionThreshold
  constructor
  · exact sqrt_nonneg _
  · apply (sqrt_le_iff).2
    norm_num

theorem reflectionThreshold_sq : reflectionThreshold^2=1/2 := by
  exact sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)

theorem reflection_cosine_integral (f : ℝ → ℝ) :
    (∫ r in (0:ℝ)..1, f r)=
      ∫ c in reflectionThreshold..1, f (2*c^2-1)*(4*c) := by
  have h := integral_comp_mul_deriv_of_deriv_nonneg
    (a := reflectionThreshold) (b := (1:ℝ)) (f := fun c : ℝ => 2*c^2-1) (f' := fun c => 4*c)
    (g := f) ((continuous_id.pow 2).const_mul 2 |>.sub continuous_const).continuousOn
    (by
      intro c hc
      convert (((hasDerivAt_id c).pow 2).const_mul 2).sub_const 1 using 1 <;>
        first | rfl | simp [id_eq]; ring)
    (by
      intro c hc
      simp only [min_eq_left reflectionThreshold_range.2,max_eq_right reflectionThreshold_range.2] at hc
      linarith [reflectionThreshold_range.1,hc.1])
  rw [reflectionThreshold_sq] at h
  norm_num at h
  exact h.symm

noncomputable def reflectionHalfCosine (r : ℝ) : ℝ := sqrt ((1+r)/2)

theorem reflectionHalfCosine_inverse (c : ℝ) (hc : 0 ≤ c) :
    reflectionHalfCosine (2*c^2-1)=c := by
  have h : (1+(2*c^2-1))/2=c^2 := by ring
  rw [reflectionHalfCosine,h,sqrt_sq hc]

theorem reflection_threshold_support (c : ℝ) (hc : 0 ≤ c) :
    0 < 2*c^2-1 ↔ reflectionThreshold < c := by
  have hs := reflectionThreshold_sq
  have hp := reflectionThreshold_range.1
  constructor <;> intro h <;> nlinarith

theorem spherical_isotropic_ndf_density (alpha theta phi : ℝ) (ha : 0 < alpha) :
    2*π*cos theta*ggxD alpha alpha (sin theta*cos phi) (sin theta*sin phi) (cos theta)=
      projectedGgxDensity alpha (cos theta) := by
  apply projectedGgxDensity_ndf
  · exact ha
  · calc _ = sin theta^2*(cos phi^2+sin phi^2)+cos theta^2 := by ring
         _ = 1 := by rw [cos_sq_add_sin_sq]; simpa using sin_sq_add_cos_sq theta

theorem ggx_half_solid_angle_integral (alpha : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (power : ℝ → ℝ) :
    (∫ theta in (0:ℝ)..π/2, ∫ phi in (0:ℝ)..2*π,
      power (cos theta)*ggxD alpha alpha (sin theta*cos phi) (sin theta*sin phi) (cos theta)*
        cos theta*sin theta)=
      ∫ t in (0:ℝ)..1, 2*t*power (normalGgxHalfCos alpha t) := by
  have hinner (theta : ℝ) :
      (∫ phi in (0:ℝ)..2*π,
        power (cos theta)*ggxD alpha alpha (sin theta*cos phi) (sin theta*sin phi) (cos theta)*
          cos theta*sin theta)=power (cos theta)*projectedGgxDensity alpha (cos theta)*sin theta := by
    have hp (phi : ℝ) :
        power (cos theta)*ggxD alpha alpha (sin theta*cos phi) (sin theta*sin phi) (cos theta)*
          cos theta*sin theta=
        power (cos theta)*projectedGgxDensity alpha (cos theta)*sin theta/(2*π) := by
      have hn := spherical_isotropic_ndf_density alpha theta phi ha
      field_simp [pi_ne_zero]
      linear_combination power (cos theta)*sin theta*hn
    calc _ = ∫ phi in (0:ℝ)..2*π,
          power (cos theta)*projectedGgxDensity alpha (cos theta)*sin theta/(2*π) := by
            apply integral_congr
            intro phi hphi
            exact hp phi
         _ = _ := by rw [integral_const]; simp only [sub_zero,smul_eq_mul]; field_simp
  calc _ = ∫ theta in (0:ℝ)..π/2,
        power (cos theta)*projectedGgxDensity alpha (cos theta)*sin theta := by
          apply integral_congr
          intro theta htheta
          exact hinner theta
       _ = _ := projectedGgx_spherical_transport alpha ha ha1 power

noncomputable def normalReflectionAngularDensity (alpha : ℝ) (power : ℝ → ℝ) (r : ℝ) : ℝ :=
  let c := reflectionHalfCosine r
  power c*projectedGgxDensity alpha c/(4*c)

theorem normalReflectionAngular_pullback (alpha : ℝ) (power : ℝ → ℝ) (c : ℝ)
    (hc : 0 < c) :
    normalReflectionAngularDensity alpha power (2*c^2-1)*(4*c)=power c*projectedGgxDensity alpha c := by
  unfold normalReflectionAngularDensity
  rw [reflectionHalfCosine_inverse c hc.le]
  field_simp

theorem normalReflectionAngular_integral (alpha : ℝ) (power : ℝ → ℝ) :
    (∫ r in (0:ℝ)..1, normalReflectionAngularDensity alpha power r)=
      ∫ c in reflectionThreshold..1, power c*projectedGgxDensity alpha c := by
  rw [reflection_cosine_integral]
  apply integral_congr
  intro c hc
  have hpos : 0 < reflectionThreshold := sqrt_pos.mpr (by norm_num : (0:ℝ) < 1/2)
  have hcc : reflectionThreshold ≤ c := by
    have hmem : c ∈ Icc reflectionThreshold 1 := by simpa [uIcc_of_le reflectionThreshold_range.2] using hc
    exact hmem.1
  exact normalReflectionAngular_pullback alpha power c (lt_of_lt_of_le hpos hcc)

/-- For nonzero outgoing cosine the pullback density equals the real native
uncoated reflection kernel times the outgoing cosine and integrated azimuth. -/
theorem normalReflectionAngular_kernel (alpha eta r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (ha : 0 < alpha) :
    normalReflectionAngularDensity alpha
      (fun c => nativeDielectricPowerFresnel eta c*lightRtGgxSmithG1 alpha (2*c^2-1)) r=
      2*π*r*Transport.reflectionKernel
        (alpha^2/(π*(1+(alpha^2-1)*(reflectionHalfCosine r)^2)^2))
        (nativeDielectricPowerFresnel eta (reflectionHalfCosine r))
        (lightRtGgxSmithG1 alpha r) 1 r := by
  have hc : 0 < reflectionHalfCosine r := sqrt_pos.mpr (by linarith)
  have hs : (reflectionHalfCosine r)^2=(1+r)/2 := sq_sqrt (by linarith)
  have hcos : 2*(reflectionHalfCosine r)^2-1=r := by rw [hs]; ring
  unfold normalReflectionAngularDensity Transport.reflectionKernel projectedGgxDensity
  dsimp only
  rw [hcos]
  field_simp [hr.ne',hc.ne',pi_ne_zero]
  <;> ring

theorem normalCertificate_half_solid_angle_sound
    (alpha eta : Binary32.Bits) (stops : List Binary32.Bits) (out : IntegralBounds)
    (hc : normalAlbedoCertificate alpha eta stops=some out) :
    out.Contains
      (∫ theta in (0:ℝ)..π/2, ∫ phi in (0:ℝ)..2*π,
        halfJointPower (Binary32.value alpha) (Binary32.value eta) (cos theta)*
          ggxD (Binary32.value alpha) (Binary32.value alpha)
            (sin theta*cos phi) (sin theta*sin phi) (cos theta)*cos theta*sin theta) ∧
      (out.upper:ℝ)-(out.lower:ℝ) ≤ (1:ℝ)/5000 := by
  have hp : 0 < Binary32.value alpha ∧ Binary32.value alpha ≤ 1 := by
    unfold normalAlbedoCertificate at hc
    split_ifs at hc with h
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  rw [ggx_half_solid_angle_integral (Binary32.value alpha)
    (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)]
  simpa only [halfJointPower_composition,normalGgxJointDensity] using
    normalAlbedoCertificate_sound alpha eta stops out hc

end MtlxSpec.Certified
