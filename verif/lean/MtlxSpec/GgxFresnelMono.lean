import MtlxSpec.IntegratedAngular

/-!
# The GGX albedo is monotone in the Fresnel reflectance

SPEC: MaterialX.PBRSpec.md L1111-1165
With `f90 = 1`, raising the normal-incidence reflectance `f0` raises the Schlick factor
pointwise, hence the lobe and its directional albedo. So the albedo at `f0 = 1` (the
"Fresnel-free" albedo) bounds the albedo of every Schlick lobe with the same roughness and view.
-/
namespace MtlxSpec
open MeasureTheory Real Set

theorem lightRtSchlick_mono_f0 (f0 f0' c : ℝ) (h : f0 ≤ f0') :
    lightRtSchlick f0 1 c ≤ lightRtSchlick f0' 1 c := by
  unfold lightRtSchlick
  dsimp only
  set m := max 0 (min 1 (1 - c)) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm1 : m ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hp : m ^ 5 ≤ 1 := pow_le_one₀ hm0 hm1
  nlinarith [pow_nonneg hm0 5]

theorem lobeDiscG_mono_f0 (α f0 f0' a b c : ℝ) (h : f0 ≤ f0') (p : ℝ × ℝ) :
    lobeDiscG α f0 1 a b c p ≤ lobeDiscG α f0' 1 a b c p := by
  unfold lobeDiscG lightRtGgxSpecular
  split_ifs with hd
  · exact le_rfl
  · push_neg at hd
    obtain ⟨hc, hp⟩ := hd
    have hF := lightRtSchlick_mono_f0 f0 f0' (sqrt (2 * TfunG a b c p) / 2) h
    have hD := lightRtGgxD_nonneg α ((hgt p + c) / sqrt (2 * TfunG a b c p))
    have hG : 0 ≤ lightRtGgxSmithG2 α c (hgt p) := by
      unfold lightRtGgxSmithG2
      rw [if_neg (by push_neg; exact ⟨hc, hp⟩)]
      positivity
    have hden : 0 < 4 * c * hgt p := by positivity
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hD) hG

/-- The energy of the angular GGX lobe is the integral of its kernel. -/
theorem angularGgxEnergyLobe_energy (α f0 f90 a b c : ℝ) (hα : 0 < α) (hc : 0 < c)
    (hu : a^2+b^2+c^2=1) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h90 : 0 ≤ f90) (h90' : f90 ≤ 1) :
    (angularGgxEnergyLobe α f0 f90 a b c hα hc hu h0 h0' h90 h90').energy =
      ∫ p, angularGgxKernel α f0 f90 a b c p ∂polarMeasure.prod azimuthMeasure :=
  angularMarginal_energy _ (angularGgxKernel_integrable α f0 f90 a b c hα hc hu h0 h0' h90 h90')

/-- **Monotone in `f0`.** A larger normal-incidence reflectance gives a larger albedo. -/
theorem angularGgxEnergyLobe_energy_mono (α f0 f0' a b c : ℝ) (hα : 0 < α) (hc : 0 < c)
    (hu : a^2+b^2+c^2=1) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h1 : 0 ≤ f0') (h1' : f0' ≤ 1)
    (h : f0 ≤ f0') :
    (angularGgxEnergyLobe α f0 1 a b c hα hc hu h0 h0' zero_le_one le_rfl).energy ≤
      (angularGgxEnergyLobe α f0' 1 a b c hα hc hu h1 h1' zero_le_one le_rfl).energy := by
  rw [angularGgxEnergyLobe_energy, angularGgxEnergyLobe_energy]
  apply integral_mono_ae
    (angularGgxKernel_integrable α f0 1 a b c hα hc hu h0 h0' zero_le_one le_rfl)
    (angularGgxKernel_integrable α f0' 1 a b c hα hc hu h1 h1' zero_le_one le_rfl)
  rw [polarMeasure, azimuthMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact mul_le_mul_of_nonneg_left (lobeDiscG_mono_f0 α f0 f0' a b c h _)
    (mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hp.1.1, pi_pos], hp.1.2.le⟩)
      (sin_nonneg_of_nonneg_of_le_pi hp.1.1.le (by linarith [hp.1.2, pi_pos])))

end MtlxSpec
