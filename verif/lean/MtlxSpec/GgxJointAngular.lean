import MtlxSpec.GgxTransmissionCoordinates

/-!
# Joint normal-view reflection/transmission angular power
SPEC: MaterialX.PBRSpec.md L284-347, L572-590
The two accepted outgoing angular integrals use the same physical Fresnel and
masking branches as the certified half-vector integral. This is an ideal-real,
isotropic, normal-view statement; native roundoff and the eta=1 delta are separate.
-/
namespace MtlxSpec.Certified
open Real Set intervalIntegral MeasureTheory Transport
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

noncomputable def halfReflectionPower (alpha eta c : ℝ) : ℝ :=
  nativeDielectricPowerFresnel eta c*lightRtGgxSmithG1 alpha (2*c^2-1)
noncomputable def halfTransmissionPower (alpha eta c : ℝ) : ℝ :=
  (1-nativeDielectricPowerFresnel eta c)*lightRtGgxSmithG1 alpha (normalSnellCos eta c)

theorem halfJointPower_split (alpha eta c : ℝ) :
    halfJointPower alpha eta c=halfReflectionPower alpha eta c+halfTransmissionPower alpha eta c := by
  unfold halfJointPower halfReflectionPower halfTransmissionPower
  split_ifs with h
  · rw [tir_fresnel eta c h]; ring
  · rfl

private def reflectionPowerExpr : Expr :=
  .mul (fresnelPowerExpr (.var 2) (.var 0))
    (smithMaskExpr (.var 1) (.sub (.mul exprTwo (exprSquare (.var 0))) exprOne))
private def transmissionPowerExpr : Expr :=
  .mul (.sub exprOne (fresnelPowerExpr (.var 2) (.var 0)))
    (smithMaskExpr (.var 1) (normalSnellExpr (.var 2) (.var 0)))

private theorem reflectionPowerExpr_real (env : Nat → ℝ) :
    reflectionPowerExpr.real env=halfReflectionPower (env 1) (env 2) (env 0) := by
  simp only [reflectionPowerExpr,Expr.real,fresnelPowerExpr_real,smithMaskExpr_real,
    exprTwo_real,exprSquare_real,exprOne_real,halfReflectionPower]
private theorem transmissionPowerExpr_real (env : Nat → ℝ) :
    transmissionPowerExpr.real env=halfTransmissionPower (env 1) (env 2) (env 0) := by
  simp only [transmissionPowerExpr,Expr.real,fresnelPowerExpr_real,smithMaskExpr_real,
    normalSnellExpr_real,exprOne_real,halfTransmissionPower]

theorem halfReflectionPower_measurable (alpha eta : ℝ) : Measurable (halfReflectionPower alpha eta) := by
  have h := reflectionPowerExpr.measurable (fun n c => if n=0 then c else if n=1 then alpha else eta)
    (by intro n; split_ifs <;> first | exact measurable_id | exact measurable_const)
  simpa only [reflectionPowerExpr_real,ite_true,Nat.reduceEqDiff,ite_false] using h

theorem halfTransmissionPower_measurable (alpha eta : ℝ) : Measurable (halfTransmissionPower alpha eta) := by
  have h := transmissionPowerExpr.measurable (fun n c => if n=0 then c else if n=1 then alpha else eta)
    (by intro n; split_ifs <;> first | exact measurable_id | exact measurable_const)
  simpa only [transmissionPowerExpr_real,ite_true,Nat.reduceEqDiff,ite_false] using h

theorem projectedGgxDensity_measurable (alpha : ℝ) : Measurable (projectedGgxDensity alpha) := by
  unfold projectedGgxDensity
  fun_prop

theorem halfReflectionPower_nonneg (alpha eta c : ℝ) (he : 0 ≤ eta) (hc : 0 ≤ c ∧ c ≤ 1) :
    0 ≤ halfReflectionPower alpha eta c := by
  exact mul_nonneg (nativeDielectricPowerFresnel_range eta c he hc.1).1
    (lightRtGgxSmithG1_range alpha (2*c^2-1) (by nlinarith [hc.1,hc.2])).1

theorem halfTransmissionPower_nonneg (alpha eta c : ℝ) (he : 0 ≤ eta) (hc : 0 ≤ c ∧ c ≤ 1) :
    0 ≤ halfTransmissionPower alpha eta c := by
  unfold halfTransmissionPower
  by_cases hg : 1-eta^2*(1-c^2) ≤ 0
  · rw [tir_fresnel eta c hg]; simp
  · exact mul_nonneg (sub_nonneg.mpr (nativeDielectricPowerFresnel_range eta c he hc.1).2)
      (lightRtGgxSmithG1_range alpha _ (normalSnellCos_range eta c he hc (lt_of_not_ge hg).le).2).1

theorem projectedGgxDensity_nonneg (alpha c : ℝ) (hc : 0 ≤ c) : 0 ≤ projectedGgxDensity alpha c := by
  unfold projectedGgxDensity
  positivity

theorem half_branches_integrable (alpha eta : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (he : 0 ≤ eta) :
    IntervalIntegrable (fun c => halfReflectionPower alpha eta c*projectedGgxDensity alpha c) volume 0 1 ∧
    IntervalIntegrable (fun c => halfTransmissionPower alpha eta c*projectedGgxDensity alpha c) volume 0 1 := by
  have hj := halfJointPower_integrable alpha eta ha ha1 he
  have hbound (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
      0 ≤ halfReflectionPower alpha eta c ∧ 0 ≤ halfTransmissionPower alpha eta c :=
    ⟨halfReflectionPower_nonneg alpha eta c he hc,halfTransmissionPower_nonneg alpha eta c he hc⟩
  constructor
  · apply hj.mono_fun' ((halfReflectionPower_measurable alpha eta).mul (projectedGgxDensity_measurable alpha)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with c hc
    have hc' : c ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using hc)
    have hd := projectedGgxDensity_nonneg alpha c hc'.1
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hbound c hc').1 hd),halfJointPower_split]
    nlinarith [mul_nonneg (hbound c hc').2 hd]
  · apply hj.mono_fun' ((halfTransmissionPower_measurable alpha eta).mul (projectedGgxDensity_measurable alpha)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with c hc
    have hc' : c ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using hc)
    have hd := projectedGgxDensity_nonneg alpha c hc'.1
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hbound c hc').2 hd),halfJointPower_split]
    nlinarith [mul_nonneg (hbound c hc').1 hd]

theorem reflection_rejected_integral_zero (alpha eta : ℝ) :
    (∫ c in (0:ℝ)..reflectionThreshold, halfReflectionPower alpha eta c*projectedGgxDensity alpha c)=0 := by
  have hf (c : ℝ) (hc : c ∈ uIcc (0:ℝ) reflectionThreshold) :
      halfReflectionPower alpha eta c*projectedGgxDensity alpha c=0 := by
    have hc' : c ∈ Icc (0:ℝ) reflectionThreshold := by
      simpa [uIcc_of_le reflectionThreshold_range.1] using hc
    have hs := reflectionThreshold_sq
    have hr : 2*c^2-1 ≤ 0 := by nlinarith [hc'.1,hc'.2,reflectionThreshold_range.1]
    simp [halfReflectionPower,lightRtGgxSmithG1,hr]
  calc _ = ∫ c in (0:ℝ)..reflectionThreshold, (0:ℝ) := integral_congr hf
       _ = 0 := by simp

theorem transmission_rejected_integral_zero (alpha eta : ℝ) (he : 0 < eta) :
    (∫ c in (0:ℝ)..transmissionHalfMin eta, halfTransmissionPower alpha eta c*projectedGgxDensity alpha c)=0 := by
  by_cases h : eta ≤ 1
  · simp [transmissionHalfMin,h]
  · have hp := sq_pos_of_pos he
    have hb : 1 < eta^2 := by nlinarith [lt_of_not_ge h]
    have hi : 1/eta^2 < 1 := (div_lt_one hp).2 hb
    have hs : (transmissionHalfMin eta)^2=1-1/eta^2 := by
      simp only [transmissionHalfMin,if_neg h]
      exact sq_sqrt (by linarith)
    have hg : 1-eta^2*(1-(transmissionHalfMin eta)^2)=0 := by rw [hs]; field_simp <;> ring
    have hf (c : ℝ) (hc : c ∈ uIcc (0:ℝ) (transmissionHalfMin eta)) :
        halfTransmissionPower alpha eta c*projectedGgxDensity alpha c=0 := by
      have hc' : c ∈ Icc (0:ℝ) (transmissionHalfMin eta) := by
        simpa [uIcc_of_le (transmissionHalfMin_range eta he).1] using hc
      have hsq : c^2 ≤ (transmissionHalfMin eta)^2 := by
        nlinarith [hc'.1,hc'.2,(transmissionHalfMin_range eta he).1]
      have hg' : 1-eta^2*(1-c^2) ≤ 0 := by
        nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hsq)]
      simp [halfTransmissionPower,tir_fresnel eta c hg']
    calc _ = ∫ c in (0:ℝ)..transmissionHalfMin eta, (0:ℝ) := integral_congr hf
         _ = 0 := by simp

private theorem integral_remove_zero_prefix (f : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1)
    (hf : IntervalIntegrable f volume 0 1) (hz : (∫ c in (0:ℝ)..a, f c)=0) :
    (∫ c in a..1, f c)=∫ c in (0:ℝ)..1, f c := by
  have hmem : a ∈ uIcc (0:ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ha
  have hints := (IntervalIntegrable.trans_iff hmem).mp hf
  have hsum := integral_add_adjacent_intervals hints.1 hints.2
  simpa only [hz,zero_add] using hsum

theorem joint_normal_outgoing_integral (alpha eta : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (he : 0 < eta) (he1 : eta ≠ 1) :
    (∫ r in (0:ℝ)..1, normalReflectionAngularDensity alpha (halfReflectionPower alpha eta) r)+
      (∫ z in (0:ℝ)..1, supportedTransmissionAngularDensity alpha eta (halfTransmissionPower alpha eta) z)=
      ∫ t in (0:ℝ)..1, normalGgxJointDensity alpha eta t := by
  have hints := half_branches_integrable alpha eta ha ha1 he.le
  rw [normalReflectionAngular_integral,supportedTransmissionAngular_integral alpha eta _ he he1]
  rw [integral_remove_zero_prefix _ reflectionThreshold reflectionThreshold_range hints.1
    (reflection_rejected_integral_zero alpha eta)]
  rw [integral_remove_zero_prefix _ (transmissionHalfMin eta)
    ⟨(transmissionHalfMin_range eta he).1,(transmissionHalfMin_range eta he).2.le⟩ hints.2
    (transmission_rejected_integral_zero alpha eta he)]
  rw [← integral_add hints.1 hints.2]
  rw [← halfJointPower_integral_eq alpha eta ha ha1]
  apply integral_congr
  intro c hc
  dsimp only
  rw [halfJointPower_split]
  ring

theorem normalCertificate_outgoing_sound (alpha eta : Binary32.Bits) (stops : List Binary32.Bits)
    (out : IntegralBounds) (hc : normalAlbedoCertificate alpha eta stops=some out)
    (he : 0 < Binary32.value eta) (he1 : Binary32.value eta ≠ 1) :
    out.Contains
      ((∫ r in (0:ℝ)..1, normalReflectionAngularDensity (Binary32.value alpha)
          (halfReflectionPower (Binary32.value alpha) (Binary32.value eta)) r)+
       (∫ z in (0:ℝ)..1, supportedTransmissionAngularDensity (Binary32.value alpha) (Binary32.value eta)
          (halfTransmissionPower (Binary32.value alpha) (Binary32.value eta)) z)) ∧
      (out.upper:ℝ)-(out.lower:ℝ) ≤ (1:ℝ)/5000 := by
  have hp : 0 < Binary32.value alpha ∧ Binary32.value alpha ≤ 1 := by
    unfold normalAlbedoCertificate at hc
    split_ifs at hc with h
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  rw [joint_normal_outgoing_integral (Binary32.value alpha) (Binary32.value eta)
    (by exact_mod_cast hp.1) (by exact_mod_cast hp.2) (by exact_mod_cast he) (by exact_mod_cast he1)]
  exact normalAlbedoCertificate_sound alpha eta stops out hc

theorem joint_normal_spherical_outgoing_integral (alpha eta : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (he : 0 < eta) (he1 : eta ≠ 1) :
    (∫ theta in (0:ℝ)..π/2,
      normalReflectionAngularDensity alpha (halfReflectionPower alpha eta) (cos theta)*sin theta)+
    (∫ theta in (0:ℝ)..π/2,
      supportedTransmissionAngularDensity alpha eta (halfTransmissionPower alpha eta) (cos theta)*sin theta)=
      ∫ t in (0:ℝ)..1, normalGgxJointDensity alpha eta t := by
  rw [hemisphere_cosine_integral,hemisphere_cosine_integral]
  exact joint_normal_outgoing_integral alpha eta ha ha1 he he1

theorem normalCertificate_spherical_outgoing_sound
    (alpha eta : Binary32.Bits) (stops : List Binary32.Bits) (out : IntegralBounds)
    (hc : normalAlbedoCertificate alpha eta stops=some out)
    (he : 0 < Binary32.value eta) (he1 : Binary32.value eta ≠ 1) :
    out.Contains
      ((∫ theta in (0:ℝ)..π/2,
        normalReflectionAngularDensity (Binary32.value alpha)
          (halfReflectionPower (Binary32.value alpha) (Binary32.value eta)) (cos theta)*sin theta)+
       (∫ theta in (0:ℝ)..π/2,
        supportedTransmissionAngularDensity (Binary32.value alpha) (Binary32.value eta)
          (halfTransmissionPower (Binary32.value alpha) (Binary32.value eta)) (cos theta)*sin theta)) ∧
      (out.upper:ℝ)-(out.lower:ℝ) ≤ (1:ℝ)/5000 := by
  rw [hemisphere_cosine_integral,hemisphere_cosine_integral]
  exact normalCertificate_outgoing_sound alpha eta stops out hc he he1

end MtlxSpec.Certified
