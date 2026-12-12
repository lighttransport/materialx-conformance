import MtlxSpec.Extension.LightBsdfDensity

/-! EXT-SUPPORT: EXT-003 — concrete thin-wall Fresnel split and thick transmission tint.
Indices follow the visible-normal sampler's incident/transmitted convention. -/
namespace MtlxSpec.LightBsdf
open MeasureTheory Real Transport Certified
open scoped ENNReal
noncomputable section

/-- SPEC: MaterialX.PBRSpec.md L572-590. Retain all reflection and tint transmission only. -/
def retained (η c x : ℝ) : ℝ :=
  let f := nativeDielectricPowerFresnel η (max 0 x)
  f + (1-f)*clamp01 c

theorem retained_unit {η : ℝ} (he : 0 ≤ η) (c x : ℝ) :
    0 ≤ retained η c x ∧ retained η c x ≤ 1 := by
  have hf := nativeDielectricPowerFresnel_range η (max 0 x) he (le_max_left _ _)
  unfold retained
  exact ⟨add_nonneg hf.1 (mul_nonneg (sub_nonneg.mpr hf.2) (clamp01_nonneg _)),
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hf.2) (clamp01_le_one c)]⟩

theorem retained_measurable (η c : ℝ) : Measurable (retained η c) := by
  have hf : Measurable (nativeDielectricPowerFresnel η) := by
    unfold nativeDielectricPowerFresnel interfacePower
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    dsimp
    fun_prop
  unfold retained
  fun_prop

/-- SPEC: MaterialX.PBRSpec.md L572-590. Microfacet split for specular samples,
view Fresnel for the compensation lobes. Thin sheets use 1/n from either side. -/
def splitWall (μ a η c : ℝ) (he : 0 ≤ η) : ThinWall where
  keep q := retained η c (dot (albedoView μ) (anisotropicCapHalf a a (albedoView μ) q.1 q.2))
  keep_unit _ := retained_unit he _ _
  keep_measurable := by
    have hd : Measurable (dot (albedoView μ)) := by unfold dot; fun_prop
    exact (retained_measurable η c).comp (hd.comp (anisotropicCapHalf_measurable _ _ _))
  back := nativeDielectricPowerFresnel η (max 0 μ)
  back_unit := nativeDielectricPowerFresnel_range _ _ he (le_max_left _ _)

theorem split_sample (θ a η c : ℝ) (he : 0 ≤ η) (ht : 0 ≤ θ) (ht1 : θ < π/2)
    (q : ℝ × ℝ) (hq : q ∈ capBand) :
    (thinGlass (splitWall (cos θ) a η c he) a θ ht ht1).response q =
      halfWeight a (albedoView (cos θ)) (retained η c)
        (anisotropicCapHalf a a (albedoView (cos θ)) q.1 q.2) := by
  unfold thinGlass
  dsimp only
  rw [Set.indicator_of_mem hq, reflResponse_eq]
  simp only [sub_self, zero_mul, add_zero, one_mul]
  rfl

theorem thin_integral (θ a η c : ℝ) (ha : 0 < a) (he : 0 ≤ η)
    (ht : 0 ≤ θ) (ht1 : θ < π/2) :
    (∫⁻ p, ENNReal.ofReal ((slopeHalf p 2)^3) *
      ENNReal.ofReal (reflectionPower a (albedoView (cos θ)) (retained η c) p)) =
    ENNReal.ofReal (thinGlass (splitWall (cos θ) a η c he) a θ ht ht1).energy := by
  have hm : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht1⟩
  let l := thinGlass (splitWall (cos θ) a η c he) a θ ht ht1
  rw [reflection_change_variables _ _ _ ha (albedoView_unit _ hm.le (cos_le_one _)) hm,
    EnergyLobe.energy, directionalEnergy, ofReal_integral_eq_lintegral_ofReal
    l.integrable (Filter.Eventually.of_forall l.nonneg)]
  apply lintegral_congr_ae
  filter_upwards [capBand_ae] with q hq
  exact congrArg ENNReal.ofReal (split_sample θ a η c he ht ht1 q hq).symm

/-- SPEC: MaterialX.PBRSpec.md L2059-2070. For thick glass, use a surface tint at
zero depth and Beer transmittance along a medium segment at positive depth. -/
def thickTint (color depth distance : ℝ) : ℝ :=
  if 0 < depth then (clamp01 color) ^ (max distance 0 / depth) else clamp01 color

theorem thickTint_unit (color depth distance : ℝ) :
    0 ≤ thickTint color depth distance ∧ thickTint color depth distance ≤ 1 := by
  unfold thickTint
  split
  · exact ⟨Real.rpow_nonneg (clamp01_nonneg _) _,
      Real.rpow_le_one (clamp01_nonneg _) (clamp01_le_one _) (by positivity)⟩
  · exact ⟨clamp01_nonneg _, clamp01_le_one _⟩

theorem thickTint_zero_length (c d s : ℝ) (hd : 0 < d) (hs : s ≤ 0) :
    thickTint c d s = 1 := by simp [thickTint, hd, max_eq_right hs]

theorem thickTint_at_depth (c d : ℝ) (hd : 0 < d) :
    thickTint c d d = clamp01 c := by simp [thickTint, hd, max_eq_left hd.le, hd.ne']

theorem thickTint_segments (c d s t : ℝ) (hd : 0 < d) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    thickTint c d (s+t) = thickTint c d s * thickTint c d t := by
  simp only [thickTint, ite_eq_left hd, max_eq_left hs, max_eq_left ht,
    max_eq_left (add_nonneg hs ht), add_div]
  exact Real.rpow_add_of_nonneg (clamp01_nonneg _) (by positivity) (by positivity)

/-- SPEC: MaterialX.PBRSpec.md L284-350. Mix reflection only with untinted R+T.
This preserves R and multiplies T alone by the transmitted fraction. -/
def tintedGlass (θ a η : ℝ) (he : 0 ≤ η) (ht : 0 ≤ θ) (ht1 : θ < π/2)
    (c d s : ℝ) : EnergyLobe capInputMeasure :=
  EnergyLobe.mix (thinGlass (splitWall (cos θ) a η 0 he) a θ ht ht1)
    (glassLobe (cos θ) a η (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht1⟩) he)
    (thickTint c d s) (thickTint_unit _ _ _).1 (thickTint_unit _ _ _).2

theorem tintedGlass_response (θ a η : ℝ) (he : 0 ≤ η) (ht : 0 ≤ θ) (ht1 : θ < π/2)
    (c d s : ℝ) (q : ℝ × ℝ) (hq : q ∈ capBand) :
    let v := albedoView (cos θ)
    let h := anisotropicCapHalf a a v q.1 q.2
    (tintedGlass θ a η he ht ht1 c d s).response q =
      visibleReflectionHalfPower a η v h + thickTint c d s * visibleTransmissionHalfPower a η v h := by
  intro v h
  have hm : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht1⟩
  have hc : 0 ≤ dot v h := anisotropicCapHalf_incidence_nonneg a a v hm _ _ hq.1 hq.2
  let t := thickTint c d s
  change (1-t)*(thinGlass _ _ _ _ _).response q + t *
    capBand.indicator (fun p => uniformAlbedoResponse (cos θ) a η p.1 p.2) q = _
  rw [split_sample _ _ _ _ _ _ _ _ hq, Set.indicator_of_mem hq,
    uniformAlbedoResponse_eq_physical]
  have hr : halfWeight a v (retained η 0) h = visibleReflectionHalfPower a η v h := by
    simp [halfWeight, retained, max_eq_right hc, clamp01, visibleReflectionHalfPower]
  change (1-t)*halfWeight a v (retained η 0) h + t *
    (visibleReflectionHalfPower a η v h + visibleTransmissionHalfPower a η v h) = _
  rw [hr]
  unfold t
  ring

end
end MtlxSpec.LightBsdf
