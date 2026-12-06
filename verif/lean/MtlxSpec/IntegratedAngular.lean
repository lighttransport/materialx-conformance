import MtlxSpec.HemisphereCoordinates
import MtlxSpec.EnergyEONGrazing
import MtlxSpec.OpenPBRIntegrated
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A common angular energy interface for EON and GGX
SPEC: MaterialX.PBRSpec.md L319-330, L1111-1165, L2186-2238
Responses in this module are azimuth-integrated BRDF kernels, including the
projected-solid-angle factor cos θ sin θ. Thus their one-dimensional integral
is the physical hemispherical albedo, not a pointwise BRDF budget.
-/
namespace MtlxSpec
open MeasureTheory Real Set intervalIntegral
open scoped ENNReal

noncomputable def polarMeasure : Measure ℝ := volume.restrict (Ioo 0 (π/2))
noncomputable def azimuthMeasure : Measure ℝ := volume.restrict (Ioo 0 (2*π))

instance : IsFiniteMeasure polarMeasure := by unfold polarMeasure; infer_instance
instance : IsFiniteMeasure azimuthMeasure := by unfold azimuthMeasure; infer_instance

noncomputable def angularMarginal (f : ℝ × ℝ → ℝ) (θ : ℝ) : ℝ :=
  if θ ∈ Ioo 0 (π/2) then ∫ φ, f (θ,φ) ∂azimuthMeasure else 0

/-- Passing to the azimuthal marginal preserves the physical integral. -/
theorem angularMarginal_energy (f : ℝ × ℝ → ℝ)
    (hf : Integrable f (polarMeasure.prod azimuthMeasure)) :
    directionalEnergy polarMeasure (angularMarginal f) =
      ∫ p, f p ∂polarMeasure.prod azimuthMeasure := by
  rw [integral_prod _ hf]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  simp [angularMarginal, hθ]

theorem angularMarginal_integrable (f : ℝ × ℝ → ℝ)
    (hf : Integrable f (polarMeasure.prod azimuthMeasure)) :
    Integrable (angularMarginal f) polarMeasure := by
  apply hf.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  simp [angularMarginal, hθ]


/-- Constant-throughput layering commutes with azimuth marginalization almost everywhere.
This connects the marginal representation to layering the original angular kernels. -/
theorem angularMarginal_layer_ae (top base : ℝ × ℝ → ℝ)
    (ht : Integrable top (polarMeasure.prod azimuthMeasure))
    (hb : Integrable base (polarMeasure.prod azimuthMeasure)) (t : ℝ) :
    angularMarginal (fun p => top p+t*base p) =ᵐ[polarMeasure]
      fun θ => angularMarginal top θ+t*angularMarginal base θ := by
  filter_upwards [ht.prod_right_ae, hb.prod_right_ae,
    ae_restrict_mem measurableSet_Ioo] with θ hti hbi hθ
  simp only [angularMarginal, if_pos hθ]
  rw [MeasureTheory.integral_add hti (hbi.const_mul t), MeasureTheory.integral_const_mul]

noncomputable def angularGgxKernel (α f0 f90 a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  cos p.1*sin p.1*lobeDiscG α f0 f90 a b c (hemisphereProjection p)

theorem angularGgxKernel_integrable (α f0 f90 a b c : ℝ) (hα : 0 < α) (hc : 0 < c)
    (hu : a^2+b^2+c^2=1) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1)
    (h90 : 0 ≤ f90) (h90' : f90 ≤ 1) :
    Integrable (angularGgxKernel α f0 f90 a b c) (polarMeasure.prod azimuthMeasure) := by
  have hm : Measurable (angularGgxKernel α f0 f90 a b c) := by
    apply Measurable.mul (by fun_prop)
    exact (lobeDiscG_measurable _ _ _ _ _ _).comp (by unfold hemisphereProjection; fun_prop)
  have hnn : ∀ᵐ p ∂polarMeasure.prod azimuthMeasure, 0 ≤ angularGgxKernel α f0 f90 a b c p := by
    rw [polarMeasure, azimuthMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    apply mul_nonneg
    · exact mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hp.1.1,pi_pos], hp.1.2.le⟩)
        (sin_nonneg_of_nonneg_of_le_pi hp.1.1.le (by linarith [hp.1.2,pi_pos]))
    · exact lobeDiscG_nonneg _ _ _ _ _ _ h0 h0' h90 h90' _
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnn).mp
  have he := (hemisphere_lintegral_le_disc (fun p => ENNReal.ofReal (lobeDiscG α f0 f90 a b c p))).trans
    (ggxAlbedoDiscG_le_one α f0 f90 a b c hα hc hu h0 h0' h90 h90')
  have heq : (∫⁻ p, ENNReal.ofReal (angularGgxKernel α f0 f90 a b c p)
      ∂polarMeasure.prod azimuthMeasure) =
      ∫⁻ p in hemisphereAngles, ENNReal.ofReal (cos p.1*sin p.1)*
        ENNReal.ofReal (lobeDiscG α f0 f90 a b c (hemisphereProjection p)) := by
    rw [polarMeasure, azimuthMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    dsimp only [angularGgxKernel]
    rw [ENNReal.ofReal_mul (mul_nonneg
      (cos_nonneg_of_mem_Icc ⟨by linarith [hp.1.1,pi_pos], hp.1.2.le⟩)
      (sin_nonneg_of_nonneg_of_le_pi hp.1.1.le (by linarith [hp.1.2,pi_pos])))]
  rw [heq]
  exact ne_of_lt (lt_of_le_of_lt he (by simp))

/-- GGX in the same marginal coordinates used by the EON adapter. -/
noncomputable def angularGgxEnergyLobe (α f0 f90 a b c : ℝ) (hα : 0 < α) (hc : 0 < c)
    (hu : a^2+b^2+c^2=1) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1)
    (h90 : 0 ≤ f90) (h90' : f90 ≤ 1) : EnergyLobe polarMeasure := by
  have hi := angularGgxKernel_integrable α f0 f90 a b c hα hc hu h0 h0' h90 h90'
  refine ⟨angularMarginal (angularGgxKernel α f0 f90 a b c), angularMarginal_integrable _ hi, ?_, ?_⟩
  · intro θ
    unfold angularMarginal
    split_ifs with hθ
    · apply MeasureTheory.integral_nonneg
      intro φ
      apply mul_nonneg
      · exact mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,pi_pos], hθ.2.le⟩)
          (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2,pi_pos]))
      · exact lobeDiscG_nonneg _ _ _ _ _ _ h0 h0' h90 h90' _
    · exact le_rfl
  · rw [angularMarginal_energy _ hi]
    have hd := (ggxEnergyLobe α f0 f90 a b c hα hc hu h0 h0' h90 h90').budget
    have hnn : 0 ≤ᵐ[polarMeasure.prod azimuthMeasure] angularGgxKernel α f0 f90 a b c := by
      rw [polarMeasure, azimuthMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      exact mul_nonneg (mul_nonneg
        (cos_nonneg_of_mem_Icc ⟨by linarith [hp.1.1,pi_pos],hp.1.2.le⟩)
        (sin_nonneg_of_nonneg_of_le_pi hp.1.1.le (by linarith [hp.1.2,pi_pos])))
        (lobeDiscG_nonneg _ _ _ _ _ _ h0 h0' h90 h90' _)
    have he := hemisphere_lintegral_le_disc (fun p => ENNReal.ofReal (lobeDiscG α f0 f90 a b c p))
    have he' : (∫⁻ p, ENNReal.ofReal (angularGgxKernel α f0 f90 a b c p)
        ∂polarMeasure.prod azimuthMeasure) ≤ 1 := by
      rw [polarMeasure, azimuthMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      calc _ = ∫⁻ p in hemisphereAngles, ENNReal.ofReal (cos p.1*sin p.1)*
          ENNReal.ofReal (lobeDiscG α f0 f90 a b c (hemisphereProjection p)) := by
            apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
            intro p hp
            dsimp only [angularGgxKernel]
            rw [ENNReal.ofReal_mul (mul_nonneg
              (cos_nonneg_of_mem_Icc ⟨by linarith [hp.1.1,pi_pos],hp.1.2.le⟩)
              (sin_nonneg_of_nonneg_of_le_pi hp.1.1.le (by linarith [hp.1.2,pi_pos])))]
        _ ≤ 1 := he.trans (ggxAlbedoDiscG_le_one α f0 f90 a b c hα hc hu h0 h0' h90 h90')
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at he'
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (by simpa using he')


/-- Azimuth-integrated EON single scattering, including projected solid angle. -/
noncomputable def eonSingleKernel (ρ σ θo θ : ℝ) : ℝ :=
  (2*ρ*eonA σ)*(cos θ*sin θ) + (2*ρ*eonA σ*σ*sin θo/π)*
    ((1/max (cos θ) (cos θo)-1)*(sin θ^2*cos θ))

noncomputable def eonMultipleKernel (ρ σ θo θ : ℝ) : ℝ :=
  (2*eonMultiScatterAlbedo ρ σ*(1-eonDirectionalAlbedo θo σ)/(1-eonAverageAlbedo σ))*
    (cos θ*sin θ-eonDirectionalAlbedo θ σ*cos θ*sin θ)

theorem eonSingleKernel_eq (ρ σ θo θ : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2)
    (hθ : θ ∈ Icc 0 (π/2)) :
    eonSingleKernel ρ σ θo θ =
      (∫ φ in (0:ℝ)..(2*π), eonSingleScatter ρ σ
        (cos θ*cos θo+sin θ*sin θo*cos φ) (cos θ) (cos θo))*cos θ*sin θ := by
  rw [eon_inner ρ σ θ θo hθ.1 hθ.2 ho0 ho1]
  unfold eonSingleKernel
  field_simp

theorem eonMultipleKernel_eq (ρ σ θo θ : ℝ) :
    eonMultipleKernel ρ σ θo θ =
      (∫ _φ in (0:ℝ)..(2*π), eonMultiScatter ρ σ
        (eonDirectionalAlbedo θ σ) (eonDirectionalAlbedo θo σ))*cos θ*sin θ := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  unfold eonMultipleKernel eonMultiScatter
  field_simp; ring

theorem eonSingleKernel_integrable (ρ σ θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) :
    IntervalIntegrable (eonSingleKernel ρ σ θo) volume 0 (π/2) := by
  have hco : 0 < cos θo := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ho1⟩
  apply Continuous.intervalIntegrable
  unfold eonSingleKernel
  have hm : Continuous (fun θ => 1 / max (cos θ) (cos θo)) :=
    continuous_const.div (continuous_cos.max continuous_const)
      (fun θ => ne_of_gt (lt_of_lt_of_le hco (le_max_right _ _)))
  fun_prop

theorem eonMultipleKernel_integrable (ρ σ θo : ℝ) :
    IntervalIntegrable (eonMultipleKernel ρ σ θo) volume 0 (π/2) := by
  exact ((by apply Continuous.intervalIntegrable; fun_prop :
    IntervalIntegrable (fun θ => cos θ*sin θ) volume 0 (π/2)).sub
    (eonDirectionalAlbedo_cos_sin_integrable σ)).const_mul _

theorem eonSingleKernel_nonneg (ρ σ θo θ : ℝ) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (ho : θo ∈ Icc 0 (π/2)) (hθ : θ ∈ Icc 0 (π/2)) :
    0 ≤ eonSingleKernel ρ σ θo θ := by
  have hi0 := cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hθ.1,pi_pos],hθ.2⟩)
  have ho0 := cos_nonneg_of_mem_Icc (show θo ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [ho.1,pi_pos],ho.2⟩)
  have his := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,pi_pos])
  have hos := sin_nonneg_of_nonneg_of_le_pi ho.1 (by linarith [ho.2,pi_pos])
  have hm1 : max (cos θ) (cos θo) ≤ 1 := max_le (cos_le_one θ) (cos_le_one θo)
  have hA : 0 ≤ eonA σ := by unfold eonA; have := eonC1_pos; positivity
  by_cases hm : max (cos θ) (cos θo) = 0
  · have hc : cos θ = 0 := by have := le_max_left (cos θ) (cos θo); rw [hm] at this; linarith
    simp [eonSingleKernel, hc]
  · have hmp : 0 < max (cos θ) (cos θo) := lt_of_le_of_ne (le_trans hi0 (le_max_left _ _)) (Ne.symm hm)
    have hi : 0 ≤ 1/max (cos θ) (cos θo)-1 := by
      have : 1 ≤ 1/max (cos θ) (cos θo) := (le_div_iff₀ hmp).mpr (by simpa using hm1)
      linarith
    unfold eonSingleKernel
    positivity

theorem eonMultiScatterAlbedo_nonneg (ρ σ : ℝ) (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 ≤ σ) :
    0 ≤ eonMultiScatterAlbedo ρ σ := by
  have he0 := eonAverageAlbedo_pos σ hσ
  have he1 := eonAverageAlbedo_le_one σ hσ
  have hm := mul_le_mul_of_nonneg_right hρ1 (sub_nonneg.mpr he1)
  unfold eonMultiScatterAlbedo
  apply div_nonneg (by positivity)
  linarith

theorem eonMultipleKernel_nonneg (ρ σ θo θ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 ≤ σ)
    (ho : θo ∈ Icc 0 (π/2)) (hθ : θ ∈ Icc 0 (π/2)) :
    0 ≤ eonMultipleKernel ρ σ θo θ := by
  have heo := eonDirectionalAlbedo_le_one θo σ ho.1 ho.2 hσ
  have hei := eonDirectionalAlbedo_le_one θ σ hθ.1 hθ.2 hσ
  have hea := eonAverageAlbedo_le_one σ hσ
  have hm := eonMultiScatterAlbedo_nonneg ρ σ hρ0 hρ1 hσ
  have hc := cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hθ.1,pi_pos],hθ.2⟩)
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,pi_pos])
  unfold eonMultipleKernel
  apply mul_nonneg
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm) (sub_nonneg.mpr heo)) (sub_nonneg.mpr hea)
  · have : cos θ*sin θ-eonDirectionalAlbedo θ σ*cos θ*sin θ =
        (1-eonDirectionalAlbedo θ σ)*(cos θ*sin θ) := by ring
    rw [this]; positivity

/-- The actual EON response, integrated in azimuth, zero outside the polar domain. -/
noncomputable def eonEnergyLobe (ρ σ θo : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 ≤ σ)
    (ho0 : 0 ≤ θo) (ho1 : θo < π/2) : EnergyLobe polarMeasure := by
  let f := fun θ => eonSingleKernel ρ σ θo θ+eonMultipleKernel ρ σ θo θ
  have hi : IntervalIntegrable f volume 0 (π/2) :=
    (eonSingleKernel_integrable ρ σ θo ho0 ho1).add (eonMultipleKernel_integrable ρ σ θo)
  have hio : Integrable f polarMeasure :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hi
  have hif : Integrable ((Ioo 0 (π/2)).indicator f) polarMeasure := by
    apply hio.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    simp [hθ]
  refine ⟨(Ioo 0 (π/2)).indicator f, hif, ?_, ?_⟩
  · intro θ
    by_cases hθ : θ ∈ Ioo 0 (π/2)
    · simp only [indicator_of_mem hθ]
      exact add_nonneg (eonSingleKernel_nonneg ρ σ θo θ hρ0 hσ ⟨ho0,ho1.le⟩ ⟨hθ.1.le,hθ.2.le⟩)
        (eonMultipleKernel_nonneg ρ σ θo θ hρ0 hρ1 hσ ⟨ho0,ho1.le⟩ ⟨hθ.1.le,hθ.2.le⟩)
    · simp [indicator_of_notMem hθ]
  · have heq : directionalEnergy polarMeasure ((Ioo 0 (π/2)).indicator f) =
        eonSingleScatterAlbedo ρ σ θo+eonMultiScatterAlbedoIntegral ρ σ θo := by
      have hh : directionalEnergy polarMeasure ((Ioo 0 (π/2)).indicator f) =
          ∫ θ in (0:ℝ)..(π/2), f θ := by
        rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
        apply MeasureTheory.integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        simp [hθ]
      rw [hh, intervalIntegral.integral_add
        (eonSingleKernel_integrable ρ σ θo ho0 ho1) (eonMultipleKernel_integrable ρ σ θo)]
      congr 1
      · unfold eonSingleScatterAlbedo
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [Set.uIcc_of_le (by positivity)] at hθ
        exact eonSingleKernel_eq ρ σ θo θ ho0 ho1 hθ
      · unfold eonMultiScatterAlbedoIntegral
        apply intervalIntegral.integral_congr
        intro θ _
        exact eonMultipleKernel_eq ρ σ θo θ
    rw [heq]
    exact (eon_albedo_le_rho ρ σ θo hρ0 hρ1 hσ ho0 ho1).trans hρ1


theorem eonSingleKernel_grazing_interior (ρ σ θ : ℝ) (hθ : θ ∈ Ioo 0 (π/2)) :
    eonSingleKernel ρ σ (π/2) θ =
      (2*ρ*eonA σ)*(cos θ*sin θ)+(2*ρ*eonA σ*σ/π)*(sin θ^2-sin θ^2*cos θ) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,hθ.1],hθ.2⟩
  unfold eonSingleKernel
  simp only [sin_pi_div_two, cos_pi_div_two, max_eq_left hc.le, mul_one]
  field_simp

theorem eonSingleKernel_integrable_closed (ρ σ θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo ≤ π/2) :
    IntervalIntegrable (eonSingleKernel ρ σ θo) volume 0 (π/2) := by
  rcases ho1.eq_or_lt with he | he
  · subst θo
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
    have hi : IntegrableOn (fun θ => (2*ρ*eonA σ)*(cos θ*sin θ)+
        (2*ρ*eonA σ*σ/π)*(sin θ^2-sin θ^2*cos θ)) (Ioo 0 (π/2)) := by
      apply ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioo_subset_Icc_self
    exact hi.congr_fun (fun θ hθ => (eonSingleKernel_grazing_interior ρ σ θ hθ).symm)
      measurableSet_Ioo
  · exact eonSingleKernel_integrable ρ σ θo ho0 he

theorem eonSingleKernel_eq_closed (ρ σ θo θ : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo ≤ π/2)
    (hθ : θ ∈ Ioo 0 (π/2)) :
    eonSingleKernel ρ σ θo θ =
      (∫ φ in (0:ℝ)..(2*π), eonSingleScatter ρ σ
        (cos θ*cos θo+sin θ*sin θo*cos φ) (cos θ) (cos θo))*cos θ*sin θ := by
  rcases ho1.eq_or_lt with he | he
  · subst θo
    rw [eonSingleKernel_grazing_interior ρ σ θ hθ]
    exact (eon_grazing_inner_weighted ρ σ θ hθ.1 hθ.2).symm
  · exact eonSingleKernel_eq ρ σ θo θ ho0 he ⟨hθ.1.le,hθ.2.le⟩

/-- The actual EON response, integrated in azimuth, zero outside the polar domain. -/
noncomputable def eonEnergyLobeClosed (ρ σ θo : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 ≤ σ)
    (ho0 : 0 ≤ θo) (ho1 : θo ≤ π/2) : EnergyLobe polarMeasure := by
  let f := fun θ => eonSingleKernel ρ σ θo θ+eonMultipleKernel ρ σ θo θ
  have hi : IntervalIntegrable f volume 0 (π/2) :=
    (eonSingleKernel_integrable_closed ρ σ θo ho0 ho1).add (eonMultipleKernel_integrable ρ σ θo)
  have hio : Integrable f polarMeasure :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hi
  have hif : Integrable ((Ioo 0 (π/2)).indicator f) polarMeasure := by
    apply hio.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    simp [hθ]
  refine ⟨(Ioo 0 (π/2)).indicator f, hif, ?_, ?_⟩
  · intro θ
    by_cases hθ : θ ∈ Ioo 0 (π/2)
    · simp only [indicator_of_mem hθ]
      exact add_nonneg (eonSingleKernel_nonneg ρ σ θo θ hρ0 hσ ⟨ho0,ho1⟩ ⟨hθ.1.le,hθ.2.le⟩)
        (eonMultipleKernel_nonneg ρ σ θo θ hρ0 hρ1 hσ ⟨ho0,ho1⟩ ⟨hθ.1.le,hθ.2.le⟩)
    · simp [indicator_of_notMem hθ]
  · have heq : directionalEnergy polarMeasure ((Ioo 0 (π/2)).indicator f) =
        eonSingleScatterAlbedo ρ σ θo+eonMultiScatterAlbedoIntegral ρ σ θo := by
      have hh : directionalEnergy polarMeasure ((Ioo 0 (π/2)).indicator f) =
          ∫ θ in (0:ℝ)..(π/2), f θ := by
        rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
        apply MeasureTheory.integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        simp [hθ]
      rw [hh, intervalIntegral.integral_add
        (eonSingleKernel_integrable_closed ρ σ θo ho0 ho1) (eonMultipleKernel_integrable ρ σ θo)]
      congr 1
      · unfold eonSingleScatterAlbedo
        apply intervalIntegral.integral_congr_uIoo
        intro θ hθ
        rw [Set.uIoo_of_le (by positivity)] at hθ
        exact eonSingleKernel_eq_closed ρ σ θo θ ho0 ho1 hθ
      · unfold eonMultiScatterAlbedoIntegral
        apply intervalIntegral.integral_congr
        intro θ _
        exact eonMultipleKernel_eq ρ σ θo θ
    rw [heq]
    exact (eon_albedo_le_rho_closed_view ρ σ θo hρ0 hρ1 hσ ho0 ho1).trans hρ1

/-- A concrete GGX-over-EON material; all lobe hypotheses have been discharged. -/
noncomputable def ggxEonStack (α f0 f90 ρ σ θo : ℝ)
    (hα : 0 < α) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h90 : 0 ≤ f90) (h90' : f90 ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 ≤ σ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) :
    EnergyLobe polarMeasure :=
  EnergyLobe.budgetLayer
    (angularGgxEnergyLobe α f0 f90 (-sin θo) 0 (cos θo) hα
      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ho1⟩)
      (by simpa using sin_sq_add_cos_sq θo) h0 h0' h90 h90')
    (eonEnergyLobeClosed ρ σ θo hρ0 hρ1 hσ ho0 ho1.le)


/-- SPEC: MaterialX.PBRSpec.md L1972-2150. Concrete opaque RGB stack with EON
(or Lambert at σ=0), isotropic GGX dielectric/metal and an additional GGX coat.
Every interface uses exact remaining-energy throughput, not a fitted native albedo.
The angular chart is oriented so the view is (-sin θo, 0, cos θo). -/
noncomputable def opaqueGgxEonSurface
    (αspec αmetal αcoat θo : ℝ) (σ : Icc (0:ℝ) 1)
    (ρ fs fm fc : Fin 3 → Icc (0:ℝ) 1)
    (hαspec : 0 < αspec) (hαmetal : 0 < αmetal) (hαcoat : 0 < αcoat)
    (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (m c : ℝ) : Bsdf ℝ :=
  let ggx := fun α hα (f : Fin 3 → Icc (0:ℝ) 1) i =>
    angularGgxEnergyLobe α (f i).val 1 (-sin θo) 0 (cos θo) hα
      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ho1⟩)
      (by simp [sin_sq_add_cos_sq])
      (f i).property.1 (f i).property.2 (by norm_num) le_rfl
  opaqueEnergySurface
    (fun i => eonEnergyLobeClosed (ρ i).val σ.val θo (ρ i).property.1 (ρ i).property.2 σ.property.1 ho0 ho1.le)
    (ggx αspec hαspec fs) (ggx αmetal hαmetal fm) (ggx αcoat hαcoat fc) m c

/-- Concrete material energy conservation, with no assumed lobe-energy contracts. -/
theorem opaqueGgxEonSurface_energy_bounds
    (αspec αmetal αcoat θo : ℝ) (σ : Icc (0:ℝ) 1)
    (ρ fs fm fc : Fin 3 → Icc (0:ℝ) 1)
    (hαspec : 0 < αspec) (hαmetal : 0 < αmetal) (hαcoat : 0 < αcoat)
    (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (m c : ℝ)
    (hm : 0 ≤ m ∧ m ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) (i : Fin 3) :
    let surface := opaqueGgxEonSurface αspec αmetal αcoat θo σ ρ fs fm fc
      hαspec hαmetal hαcoat ho0 ho1 m c
    0 ≤ directionalEnergy polarMeasure (fun q => surface.response q i) ∧
      directionalEnergy polarMeasure (fun q => surface.response q i) ≤ 1 := by
  have h : IntegratedBsdfBudget polarMeasure
      (opaqueGgxEonSurface αspec αmetal αcoat θo σ ρ fs fm fc
        hαspec hαmetal hαcoat ho0 ho1 m c) :=
    opaqueEnergySurface_budget _ _ _ _ m c hm hc
  exact ⟨h.energy_nonneg i, h.energy_le_one i⟩

/-- Zero-roughness EON has the Lambertian azimuth-integrated kernel. -/
theorem eon_zero_roughness_kernel (ρ θo θ : ℝ) :
    eonSingleKernel ρ 0 θo θ+eonMultipleKernel ρ 0 θo θ =
      2*ρ*cos θ*sin θ := by
  simp [eonSingleKernel, eonMultipleKernel, eonA, eonAverageAlbedo]
  ring

end MtlxSpec
