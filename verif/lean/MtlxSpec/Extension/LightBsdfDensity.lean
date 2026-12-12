import MtlxSpec.Extension.LightBsdfAlbedo

/-! EXT-SUPPORT: EXT-003 — transport of the pointwise density to visible-normal samples.
The outgoing chart uses slope coordinates. Its solid-angle Jacobian is cos³. -/
namespace MtlxSpec.LightBsdf
open MeasureTheory Real Transport Certified
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- SPEC: MaterialX.PBRSpec.md L319-350. Accepted reflection weight at a visible normal. -/
def halfWeight (a : ℝ) (v : Vec) (F : ℝ → ℝ) (h : Vec) : ℝ :=
  let w := reflected v h
  F (dot v h) * anisotropicMask a a (v 0) (v 1) (v 2) (w 0) (w 1) (w 2)

/-- SPEC: MaterialX.PBRSpec.md L319-350. Value times cosine in the response vectors.
The visible-normal density is divided by the reflection Jacobian. -/
def reflectionPower (a : ℝ) (v : Vec) (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let h := capHalf v (slopeHalf p)
  halfWeight a v F h * (anisotropicVisibleHalfDensity a a v h / (4*dot v h))

/-- The law can encode Schlick, dielectric reflection or a tinted thin-wall split. -/
theorem reflection_change_variables (a : ℝ) (v : Vec) (F : ℝ → ℝ)
    (ha : 0 < a) (hv : dot v v = 1) (hz : 0 < v 2) :
    (∫⁻ p, ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal (reflectionPower a v F p)) =
    ∫⁻ q, ENNReal.ofReal (halfWeight a v F (anisotropicCapHalf a a v q.1 q.2))
      ∂capInputMeasure := by
  let g := fun q => anisotropicVisibleDensity a a (v 0) (v 1) (v 2) q *
    halfWeight a v F (slopeHalf q)
  trans ∫⁻ q, ENNReal.ofReal (g q)
  · rw [reflectionOutgoingSlope_solidAngle v hv hz]
    have hs := regularReflectionSlopes_measurable v
    have zero : ∫⁻ q in (regularReflectionSlopes v)ᶜ, ENNReal.ofReal (g q) = 0 := by
      trans ∫⁻ _ in (regularReflectionSlopes v)ᶜ, (0 : ℝ≥0∞)
      · apply setLIntegral_congr_fun hs.compl
        intro q hq
        by_cases hc : 0 < dot v (slopeHalf q)
        · have ho : reflected v (slopeHalf q) 2 ≤ 0 := le_of_not_gt (fun h => hq ⟨hc,h⟩)
          simp [g, halfWeight, anisotropicMask, ho]
        · have hside : v 2 + v 0*q.1 + v 1*q.2 ≤ 0 := by
            have h := mt (visibleSlope_iff v (slopeHalf q)
              (normalizedReal_z_pos _ (by simp))).mpr hc
            simpa only [halfSlope_slopeHalf] using le_of_not_gt h
          simp [g, anisotropicVisibleDensity, max_eq_left hside]
      · simp
    rw [← lintegral_add_compl (fun q => ENNReal.ofReal (g q)) hs, zero, add_zero]
    apply setLIntegral_congr_fun hs
    intro q hq
    have hc : 0 < dot v (slopeHalf q) := hq.1
    have ho : 0 < reflected v (slopeHalf q) 2 := hq.2
    have hh : 0 < slopeHalf q 2 := normalizedReal_z_pos _ (by simp)
    have hu : dot (slopeHalf q) (slopeHalf q) = 1 :=
      normalizedReal_unit _ (dot_self_pos_of_z _ (by simp))
    have hd := visibleSlopeDensity_chart a a v (slopeHalf q) ha ha hz hh hc
    rw [halfSlope_slopeHalf] at hd
    have hp : 0 ≤ 4 * dot v (slopeHalf q) * (slopeHalf q 2)^3 := by positivity
    dsimp only [g, reflectionPower, reflectionOutgoingSlope]
    rw [← ENNReal.ofReal_mul hp, hd, slopeHalf_halfSlope _ (reflected_unit _ _ hv hu) ho,
      reflected_capHalf_inverse v _ ⟨hu,hh,hc⟩]
    congr 1
    field_simp
  · simp only [g, ENNReal.ofReal_mul (anisotropicVisibleDensity_nonneg _ _ _ _ _ ha ha hz _)]
    rw [vndf_actual_global_integral a a v ha ha hz, capInputMeasure_eq_interior]
    apply setLIntegral_congr_fun vndfUvDomain_measurable
    intro q hq
    have hh := anisotropicCapHalf_visible a a v hz q.1 q.2 hq.2.1.le hq.2.2
    simp only [slopeHalf_halfSlope _ hh.1 hh.2.1]

theorem ggx_integral (a f θ : ℝ) (ha : 0 < a) (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (ht : 0 ≤ θ) (ht1 : θ < π/2) :
    (∫⁻ p, ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal
      (reflectionPower a (albedoView (cos θ)) (fun c => f+(1-f)*(1-c)^5) p)) =
    ENNReal.ofReal (ggx a f θ ha hf hf1 ht ht1).energy := by
  have hm : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht1⟩
  rw [reflection_change_variables _ _ _ ha (albedoView_unit _ hm.le (cos_le_one _)) hm]
  let l := ggx a f θ ha hf hf1 ht ht1
  rw [EnergyLobe.energy, directionalEnergy, ofReal_integral_eq_lintegral_ofReal
    l.integrable (Filter.Eventually.of_forall l.nonneg)]
  apply lintegral_congr_ae
  filter_upwards [capBand_ae] with q hq
  change _ = ENNReal.ofReal (capBand.indicator (fun p => reflResponse (cos θ) a f p.1 p.2) q)
  rw [Set.indicator_of_mem hq]
  rfl

/-- The two regular glass branches include the respective reflection and Snell
Jacobians. At index one the transmission measure is an atom instead. -/
theorem glass_integral (μ a η : ℝ) (hm : 0 < μ) (hm1 : μ ≤ 1) (ha : 0 < a)
    (he : 0 < η) (hne : η ≠ 1) :
    (∫⁻ p, ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal
      (reflectionPower a (albedoView μ) (nativeDielectricPowerFresnel η) p)) +
    (∫⁻ p in transmissionOutgoingSlope η (albedoView μ) ''
        regularTransmissionSlopes η (albedoView μ),
      ENNReal.ofReal ((slopeHalf p 2)^3) *
        ENNReal.ofReal (outgoingTransmissionPower a η (albedoView μ) p)) =
    ENNReal.ofReal (glassLobe μ a η hm he.le).energy := by
  have hv := albedoView_unit μ hm.le hm1
  rw [glass_energy _ _ _ _ ha, ← outgoingPower_eq_visibleNormalAlbedo μ a η hm hm1 ha he hne,
    reflection_change_variables _ _ _ ha hv hm, outgoingReflectionPower_vndf a η _ hv ha hm]
  rfl

theorem glass_matched (μ a : ℝ) (hm : 0 < μ) (hm1 : μ ≤ 1) (ha : 0 < a) :
    matchedTransmissionPower a (albedoView μ) =
      (glassLobe μ a 1 hm zero_le_one).energy := by
  rw [glass_energy _ _ _ _ ha, matchedTransmissionPower_eq_visibleNormalAlbedo μ a hm hm1 ha]

/-- The generator writes the Jacobian with reciprocal index e = 1/η. -/
theorem eval_jacobian (η : ℝ) (v h : Vec) (he : 0 < η) (hh : dot h h = 1) :
    let e := 1/η
    let c := dot (transmitted η v h) h
    e^2 * (-c) / (dot v h + e*c)^2 = nativeRefractionJacobian η v h := by
  dsimp only
  rw [nativeRefractionJacobian_eq η v h he.ne' hh, transmitted_half_dot η v h hh]
  unfold snellScale
  rw [show dot v h + 1/η * -snellRoot η (dot v h) =
    (η*dot v h - snellRoot η (dot v h))/η by field_simp; ring]
  rw [div_pow, div_pow, neg_neg]
  field_simp

end
end MtlxSpec.LightBsdf
