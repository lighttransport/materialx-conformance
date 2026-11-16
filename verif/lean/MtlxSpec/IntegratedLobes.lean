import MtlxSpec.IntegratedEnergy
import MtlxSpec.EnergyIsotropy
import MtlxSpec.EnergyEONIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace MtlxSpec
open MeasureTheory Real Set
open scoped ENNReal

/-- SPEC: MaterialX.PBRSpec.md L319-330. Projected solid angle on the open incident disc. -/
noncomputable def discMeasure : Measure (ℝ × ℝ) := volume.restrict discU

/-- The isotropic GGX response is measurable, including its zero boundary branches. -/
theorem lobeDiscG_measurable (α f0 f90 a b c : ℝ) :
    Measurable (lobeDiscG α f0 f90 a b c) := by
  unfold lobeDiscG lightRtGgxSpecular lightRtGgxD lightRtGgxSmithG2
    lightRtSchlick TfunG hgt
  apply Measurable.ite
  · exact (MeasurableSet.const (c ≤ 0)).union (measurableSet_le (show Measurable (fun p : ℝ × ℝ => sqrt (1-p.1^2-p.2^2)) by fun_prop) measurable_const)
  · exact measurable_const
  · apply Measurable.div
    · apply Measurable.mul
      · apply Measurable.mul
        · fun_prop
        · apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
          · exact measurable_const
          · fun_prop
      · apply Measurable.ite
        · exact (MeasurableSet.const (c ≤ 0)).union (measurableSet_le (show Measurable (fun p : ℝ × ℝ => sqrt (1-p.1^2-p.2^2)) by fun_prop) measurable_const)
        · exact measurable_const
        · fun_prop
    · fun_prop

theorem lobeDiscG_nonneg (α f0 f90 a b c : ℝ)
    (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h90 : 0 ≤ f90) (h90' : f90 ≤ 1)
    (p : ℝ × ℝ) : 0 ≤ lobeDiscG α f0 f90 a b c p := by
  unfold lobeDiscG lightRtGgxSpecular
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    obtain ⟨hc, hp⟩ := h
    have hF := (lightRtSchlick_bounds f0 f90
      (sqrt (2 * TfunG a b c p) / 2) h0 h0' h90 h90').1
    have hD := lightRtGgxD_nonneg α ((hgt p + c) / sqrt (2 * TfunG a b c p))
    have hG : 0 ≤ lightRtGgxSmithG2 α c (hgt p) := by
      unfold lightRtGgxSmithG2
      rw [if_neg (by push_neg; exact ⟨hc, hp⟩)]
      positivity
    have : 0 < 4 * c * hgt p := by positivity
    exact div_nonneg (mul_nonneg (mul_nonneg hF hD) hG) (by positivity)

/-- The extended-real GGX energy bound also proves Bochner integrability. -/
noncomputable def ggxEnergyLobe (α f0 f90 a b c : ℝ) (hα : 0 < α) (hc : 0 < c)
    (hu : a ^ 2+b ^ 2+c ^ 2=1) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1)
    (h90 : 0 ≤ f90) (h90' : f90 ≤ 1) : EnergyLobe discMeasure := by
  have hn := lobeDiscG_nonneg α f0 f90 a b c h0 h0' h90 h90'
  have he := ggxAlbedoDiscG_le_one α f0 f90 a b c hα hc hu h0 h0' h90 h90'
  have hi : Integrable (lobeDiscG α f0 f90 a b c) discMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable
      (lobeDiscG_measurable α f0 f90 a b c).aestronglyMeasurable
      (Filter.Eventually.of_forall hn)).mp (ne_of_lt (lt_of_le_of_lt he (by simp)))
  refine ⟨lobeDiscG α f0 f90 a b c, hi, hn, ?_⟩
  have hx := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)
  change ENNReal.ofReal (directionalEnergy discMeasure _) = _ at hx
  change (∫⁻ p, ENNReal.ofReal (lobeDiscG α f0 f90 a b c p) ∂discMeasure) ≤ 1 at he
  rw [← hx] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (by simpa using he)


/-- Projected hemisphere area is π, with no normalization convention hidden in the measure. -/
theorem discMeasure_mass : discMeasure Set.univ = ENNReal.ofReal π := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' discU = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_preimage, discU, Set.mem_setOf_eq,
      Complex.measurableEquivRealProd_apply, Metric.mem_ball, dist_zero_right]
    have hn := Complex.sq_norm z
    rw [Complex.normSq_apply] at hn
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    measurableSet_discU.nullMeasurableSet
  rw [hpre, Complex.volume_ball] at h
  have he : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  simp only [discMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  calc volume discU = (NNReal.pi : ℝ≥0∞) := by simpa using h.symm
       _ = ENNReal.ofReal π := he

instance : IsFiniteMeasure discMeasure := ⟨by rw [discMeasure_mass]; simp⟩

/-- SPEC: MaterialX.PBRSpec.md L452-478, L2186-2215. Lambertian BRDF with unit-range reflectance. -/
noncomputable def lambertEnergyLobe (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    EnergyLobe discMeasure where
  response := fun _ => ρ / π
  integrable := integrable_const _
  nonneg := fun _ => div_nonneg hρ0 pi_pos.le
  budget := by
    simp [directionalEnergy, integral_const, Measure.real, discMeasure_mass,
      ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul]
    simpa [mul_div_cancel₀ _ pi_ne_zero] using hρ1

theorem lambertEnergyLobe_energy (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (lambertEnergyLobe ρ hρ0 hρ1).energy = ρ := by
  simp [EnergyLobe.energy, directionalEnergy, lambertEnergyLobe, integral_const,
    Measure.real, discMeasure_mass, ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul]
  field_simp

/-- A concrete GGX-over-Lambert material with exact remaining-energy attenuation. -/
noncomputable def ggxLambertStack (α f0 f90 a b c ρ : ℝ) (hα : 0 < α) (hc : 0 < c)
    (hu : a ^ 2+b ^ 2+c ^ 2=1) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1)
    (h90 : 0 ≤ f90) (h90' : f90 ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    EnergyLobe discMeasure :=
  EnergyLobe.budgetLayer (ggxEnergyLobe α f0 f90 a b c hα hc hu h0 h0' h90 h90')
    (lambertEnergyLobe ρ hρ0 hρ1)

end MtlxSpec
