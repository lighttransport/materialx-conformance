import MtlxSpec.GgxNormalCDF
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Projected GGX half-vector density in the certified radial coordinate
SPEC: MaterialX.PBRSpec.md L319-330
The actual isotropic projected solid-angle density, after azimuth integration,
is transported to 2t dt by c=normalGgxHalfCos(alpha,t). The angular reflection/
refraction support and native finite-error reserve remain separate obligations.
-/
namespace MtlxSpec.Certified
open Real Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

noncomputable def projectedGgxDensity (alpha c : ℝ) : ℝ :=
  2*alpha^2*c/(1+(alpha^2-1)*c^2)^2

noncomputable def normalHalfJacobian (alpha t : ℝ) : ℝ :=
  alpha^2/(sqrt (alpha^2+(1-alpha^2)*t^2))^3

theorem normalHalf_radicand_pos (alpha t : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1) :
    0 < alpha^2+(1-alpha^2)*t^2 := by
  have hp : 0 ≤ 1-alpha^2 := by nlinarith
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (mul_nonneg hp (sq_nonneg t))

theorem normalHalf_denominator (alpha t : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1) :
    1+(alpha^2-1)*(normalGgxHalfCos alpha t)^2=
      alpha^2/(sqrt (alpha^2+(1-alpha^2)*t^2))^2 := by
  have hg := normalHalf_radicand_pos alpha t ha ha1
  have hr := (sqrt_pos.mpr hg).ne'
  have hs := sq_sqrt hg.le
  unfold normalGgxHalfCos
  generalize heq : sqrt (alpha^2+(1-alpha^2)*t^2)=r at *
  field_simp [hr]
  nlinarith [hs]

theorem projectedGgxDensity_pullback (alpha t : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1) :
    projectedGgxDensity alpha (normalGgxHalfCos alpha t)*normalHalfJacobian alpha t=2*t := by
  have hr := (sqrt_pos.mpr (normalHalf_radicand_pos alpha t ha ha1)).ne'
  unfold projectedGgxDensity
  rw [normalHalf_denominator alpha t ha ha1]
  unfold normalGgxHalfCos normalHalfJacobian
  generalize heq : sqrt (alpha^2+(1-alpha^2)*t^2)=r at *
  field_simp [ha.ne',hr]
  <;> ring

theorem normalHalf_hasDerivAt (alpha t : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1) :
    HasDerivAt (normalGgxHalfCos alpha) (normalHalfJacobian alpha t) t := by
  have hg := normalHalf_radicand_pos alpha t ha ha1
  have hr := (sqrt_pos.mpr hg).ne'
  have hs := sq_sqrt hg.le
  have hd : HasDerivAt (fun x : ℝ => alpha^2+(1-alpha^2)*x^2) (2*(1-alpha^2)*t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (1-alpha^2)).const_add (alpha^2) using 1 <;>
      first | rfl | simp [id_eq]; ring
  have hroot := hd.sqrt hg.ne'
  have h := (hasDerivAt_id t).div hroot hr
  convert h using 1
  · rfl
  · simp only [id_eq,one_mul]
    unfold normalHalfJacobian
    field_simp [hr]
    nlinarith [hs]

theorem projectedGgx_integral_transport (alpha : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (power : ℝ → ℝ) :
    (∫ c in (0:ℝ)..1, power c*projectedGgxDensity alpha c)=
      ∫ t in (0:ℝ)..1, 2*t*power (normalGgxHalfCos alpha t) := by
  have h := integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := 1) (f := normalGgxHalfCos alpha) (f' := normalHalfJacobian alpha)
    (g := fun c => power c*projectedGgxDensity alpha c)
    (fun x hx => (normalHalf_hasDerivAt alpha x ha ha1).continuousAt.continuousWithinAt)
    (fun x hx => normalHalf_hasDerivAt alpha x ha ha1)
    (fun x hx => div_nonneg (sq_nonneg _) (pow_nonneg (sqrt_nonneg _) _))
  have h0 : normalGgxHalfCos alpha 0=0 := by simp [normalGgxHalfCos]
  have h1 : normalGgxHalfCos alpha 1=1 := by simp [normalGgxHalfCos]
  rw [h0,h1] at h
  rw [← h]
  apply integral_congr
  intro t ht
  simp only [Function.comp_apply]
  calc _ = power (normalGgxHalfCos alpha t)*
      (projectedGgxDensity alpha (normalGgxHalfCos alpha t)*normalHalfJacobian alpha t) := by ring
       _ = _ := by rw [projectedGgxDensity_pullback alpha t ha ha1]; ring

theorem projectedGgxDensity_ndf (alpha x y c : ℝ) (ha : 0 < alpha)
    (hu : x^2+y^2+c^2=1) :
    2*π*c*ggxD alpha alpha x y c=projectedGgxDensity alpha c := by
  have hB : 0 < 1+(alpha^2-1)*c^2 := by
    have hc : c^2 ≤ 1 := by nlinarith [sq_nonneg x,sq_nonneg y]
    by_cases hc0 : c=0
    · simp [hc0]
    · have hp := mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hc0)
      nlinarith
  have hd : (x/alpha)^2+(y/alpha)^2+c^2=(1+(alpha^2-1)*c^2)/alpha^2 := by
    field_simp [ha.ne']
    nlinarith [hu]
  unfold ggxD projectedGgxDensity
  rw [hd]
  field_simp [ha.ne',pi_ne_zero,hB.ne']
  <;> ring

noncomputable def halfJointPower (alpha eta c : ℝ) : ℝ :=
  let f := nativeDielectricPowerFresnel eta c
  let mr := lightRtGgxSmithG1 alpha (2*c^2-1)
  let mt := if 1-eta^2*(1-c^2) ≤ 0 then 0 else lightRtGgxSmithG1 alpha (normalSnellCos eta c)
  f*mr+(1-f)*mt

theorem halfJointPower_composition (alpha eta t : ℝ) :
    halfJointPower alpha eta (normalGgxHalfCos alpha t)=normalGgxJointPower alpha eta t := rfl

theorem halfJointPower_density_pullback (alpha eta t : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1) :
    (halfJointPower alpha eta (normalGgxHalfCos alpha t)*
        projectedGgxDensity alpha (normalGgxHalfCos alpha t))*normalHalfJacobian alpha t=
      normalGgxJointDensity alpha eta t := by
  calc _ = halfJointPower alpha eta (normalGgxHalfCos alpha t)*
      (projectedGgxDensity alpha (normalGgxHalfCos alpha t)*normalHalfJacobian alpha t) := by ring
       _ = _ := by rw [projectedGgxDensity_pullback alpha t ha ha1,halfJointPower_composition];
                   unfold normalGgxJointDensity; ring

theorem halfJointPower_integrable (alpha eta : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (he : 0 ≤ eta) :
    IntervalIntegrable (fun c => halfJointPower alpha eta c*projectedGgxDensity alpha c)
      MeasureTheory.volume 0 1 := by
  have h := integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a := (0:ℝ)) (b := 1) (f := normalGgxHalfCos alpha) (f' := normalHalfJacobian alpha)
    (g := fun c => halfJointPower alpha eta c*projectedGgxDensity alpha c)
    (fun x hx => (normalHalf_hasDerivAt alpha x ha ha1).continuousAt.continuousWithinAt)
    (fun x hx => normalHalf_hasDerivAt alpha x ha ha1)
    (fun x hx => div_nonneg (sq_nonneg _) (pow_nonneg (sqrt_nonneg _) _))
  have hi : IntervalIntegrable (fun t =>
      ((fun c => halfJointPower alpha eta c*projectedGgxDensity alpha c) ∘ normalGgxHalfCos alpha) t*
        normalHalfJacobian alpha t) MeasureTheory.volume 0 1 := by
    simpa only [Function.comp_apply,halfJointPower_density_pullback alpha eta _ ha ha1] using
      normalDensity_integrable alpha eta 0 1 ha ha1 he (by norm_num) (by norm_num) (by norm_num)
  have hout := h.mp hi
  simpa [normalGgxHalfCos] using hout

theorem halfJointPower_integral_eq (alpha eta : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1) :
    (∫ c in (0:ℝ)..1, halfJointPower alpha eta c*projectedGgxDensity alpha c)=
      ∫ t in (0:ℝ)..1, normalGgxJointDensity alpha eta t := by
  simpa only [halfJointPower_composition,normalGgxJointDensity] using
    projectedGgx_integral_transport alpha ha ha1 (halfJointPower alpha eta)

theorem normalCertificate_projected_sound (alpha eta : Binary32.Bits) (stops : List Binary32.Bits)
    (out : IntegralBounds) (hc : normalAlbedoCertificate alpha eta stops=some out) :
    out.Contains (∫ c in (0:ℝ)..1,
      halfJointPower (Binary32.value alpha) (Binary32.value eta) c*
        projectedGgxDensity (Binary32.value alpha) c) ∧
      (out.upper:ℝ)-(out.lower:ℝ) ≤ (1:ℝ)/5000 := by
  have hp : 0 < Binary32.value alpha ∧ Binary32.value alpha ≤ 1 := by
    unfold normalAlbedoCertificate at hc
    split_ifs at hc with h
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  rw [halfJointPower_integral_eq (Binary32.value alpha) (Binary32.value eta)
    (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)]
  exact normalAlbedoCertificate_sound alpha eta stops out hc

theorem projectedGgxDensity_normalized (alpha : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1) :
    (∫ c in (0:ℝ)..1, projectedGgxDensity alpha c)=1 := by
  have h := projectedGgx_integral_transport alpha ha ha1 (fun _ => 1)
  simp only [one_mul,mul_one] at h
  rw [h,intervalIntegral.integral_const_mul,integral_id]
  norm_num

/-- Normal-view spherical-cap sampler's cosine after anisotropic stretching
with equal axes and normalization; u2=1-t². The zero-length cap endpoint t=0
is excluded from this direction identity and has zero radial measure. -/
noncomputable def normalCapCosine (alpha t : ℝ) : ℝ :=
  (2*t^2)/sqrt (alpha^2*(1-(2*t^2-1)^2)+(2*t^2)^2)

theorem normalCapCosine_eq (alpha t : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (ht : 0 < t) :
    normalCapCosine alpha t=normalGgxHalfCos alpha t := by
  have hg := normalHalf_radicand_pos alpha t ha ha1
  have hr := (sqrt_pos.mpr hg).ne'
  have hnorm : alpha^2*(1-(2*t^2-1)^2)+(2*t^2)^2=
      (2*t)^2*(alpha^2+(1-alpha^2)*t^2) := by ring
  unfold normalCapCosine normalGgxHalfCos
  rw [hnorm,sqrt_mul (sq_nonneg (2*t)),sqrt_sq (by positivity : 0 ≤ 2*t)]
  field_simp [ht.ne',hr]
  <;> ring

theorem normalSmithG1_eq_one (alpha : ℝ) : lightRtGgxSmithG1 alpha 1=1 := by
  unfold lightRtGgxSmithG1
  norm_num

theorem normalVisibleDensity_eq (alpha c : ℝ) :
    (alpha^2/(π*(1+(alpha^2-1)*c^2)^2))*lightRtGgxSmithG1 alpha 1*c/1=
      projectedGgxDensity alpha c/(2*π) := by
  rw [normalSmithG1_eq_one]
  unfold projectedGgxDensity
  field_simp [pi_ne_zero]

theorem capStretchNormSq (alpha t phi : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    (alpha*sqrt (1-(2*t^2-1)^2)*cos phi)^2+
      (alpha*sqrt (1-(2*t^2-1)^2)*sin phi)^2+(2*t^2)^2=
      alpha^2*(1-(2*t^2-1)^2)+(2*t^2)^2 := by
  have hp : 0 ≤ 1-(2*t^2-1)^2 := by
    have h1 : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
    nlinarith [mul_nonneg (sq_nonneg t) h1]
  calc _ = alpha^2*(sqrt (1-(2*t^2-1)^2))^2*(cos phi^2+sin phi^2)+(2*t^2)^2 := by ring
       _ = _ := by rw [cos_sq_add_sin_sq,sq_sqrt hp]; ring

theorem nativeNormalCap_cosine (alpha t phi : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    (2*t^2)/sqrt ((alpha*sqrt (1-(2*t^2-1)^2)*cos phi)^2+
      (alpha*sqrt (1-(2*t^2-1)^2)*sin phi)^2+(2*t^2)^2)=normalGgxHalfCos alpha t := by
  rw [capStretchNormSq alpha t phi ⟨ht.le,ht1⟩]
  exact normalCapCosine_eq alpha t ha ha1 ht

end MtlxSpec.Certified
