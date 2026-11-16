import MtlxSpec.VndfUvInjectivity

/-!
# Change of variables for the real VNDF slope sampler
SPEC: MaterialX.PBRSpec.md L319-350
-/
namespace MtlxSpec.Transport
open Real MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

def vndfUvDomain : Set (ℝ × ℝ) := Set.Ico 0 1 ×ˢ Set.Ioo 0 1

theorem vndfUvDomain_measurable : MeasurableSet vndfUvDomain := measurableSet_Ico.prod measurableSet_Ioo

theorem vndfSlope_image_measurable (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2) :
    MeasurableSet ((fun p : ℝ × ℝ => vndfSlope ax ay view p.1 p.2) '' vndfUvDomain) := by
  apply vndfUvDomain_measurable.image_of_continuousOn_injOn
  · intro p hp
    exact (vndfSlope_differentiableAt ax ay view hv p.1 p.2 hp.2.1 hp.2.2).continuousAt.continuousWithinAt
  · exact vndfSlope_injOn ax ay view hax.ne' hay.ne' hv

theorem vndfSlope_change_variables (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2)
    (g : (ℝ × ℝ) → ℝ≥0∞) :
    ∫⁻ q in (fun p : ℝ × ℝ => vndfSlope ax ay view p.1 p.2) '' vndfUvDomain,
      ENNReal.ofReal (MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) q)*g q =
    ∫⁻ p in vndfUvDomain, g (vndfSlope ax ay view p.1 p.2) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure (ℝ × ℝ)))
    vndfUvDomain_measurable
    (fun p hp => (vndfSlope_hasFDerivAt ax ay view hv p.1 p.2 hp.2.1 hp.2.2).hasFDerivWithinAt)
    (vndfSlope_injOn ax ay view hax.ne' hay.ne' hv)]
  apply setLIntegral_congr_fun vndfUvDomain_measurable
  intro p hp
  have hid := slopeDerivative_density ax ay view hax hay hv p.1 p.2 hp.2.1 hp.2.2
  dsimp only
  rw [← mul_assoc,← ENNReal.ofReal_mul (abs_nonneg _),mul_comm _ (MtlxSpec.anisotropicVisibleDensity _ _ _ _ _ _),hid]
  simp

theorem vndfSlope_image_mass (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2) :
    ∫⁻ q in (fun p : ℝ × ℝ => vndfSlope ax ay view p.1 p.2) '' vndfUvDomain,
      ENNReal.ofReal (MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) q)=1 := by
  have h := vndfSlope_change_variables ax ay view hax hay hv (fun _ => 1)
  have hvol : (volume : Measure (ℝ × ℝ)) vndfUvDomain=1 := by
    change ((volume : Measure ℝ).prod volume) (Set.Ico 0 1 ×ˢ Set.Ioo 0 1)=1
    simp [Measure.prod_prod,Real.volume_Ico,Real.volume_Ioo]
  simpa [hvol] using h


theorem vndfSlope_image_compl_mass (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2) :
    ∫⁻ q in ((fun p : ℝ × ℝ => vndfSlope ax ay view p.1 p.2) '' vndfUvDomain)ᶜ,
      ENNReal.ofReal (MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) q)=0 := by
  have hs := lintegral_add_compl (μ := (volume : Measure (ℝ × ℝ)))
    (fun q => ENNReal.ofReal (MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) q))
    (vndfSlope_image_measurable ax ay view hax hay hv)
  rw [vndfSlope_image_mass ax ay view hax hay hv,
    MtlxSpec.lintegral_anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) hax hay hv] at hs
  apply (ENNReal.add_left_inj (a := 1) (by simp)).mp
  simpa [add_comm] using hs

theorem vndfSlope_global_change_variables (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2)
    (g : (ℝ × ℝ) → ℝ≥0∞) :
    ∫⁻ q, ENNReal.ofReal (MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) q)*g q =
    ∫⁻ p in vndfUvDomain, g (vndfSlope ax ay view p.1 p.2) := by
  let image := (fun p : ℝ × ℝ => vndfSlope ax ay view p.1 p.2) '' vndfUvDomain
  let rho := fun q => ENNReal.ofReal (MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) q)
  have hr : Measurable rho := by
    dsimp [rho]
    unfold MtlxSpec.anisotropicVisibleDensity MtlxSpec.ggxSlopeAnisotropic
    fun_prop
  have hz : ∫⁻ q in imageᶜ, rho q=0 := vndfSlope_image_compl_mass ax ay view hax hay hv
  have hae : rho =ᵐ[(volume : Measure (ℝ × ℝ)).restrict imageᶜ] 0 := (lintegral_eq_zero_iff hr).mp hz
  have hzero : ∫⁻ q in imageᶜ, rho q*g q=0 := by
    calc
      _ = ∫⁻ q in imageᶜ, (0:ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [hae] with q hq
        simp [hq]
      _ = 0 := by simp
  calc
    _ = (∫⁻ q in image, rho q*g q)+(∫⁻ q in imageᶜ, rho q*g q) :=
      (lintegral_add_compl _ (vndfSlope_image_measurable ax ay view hax hay hv)).symm
    _ = ∫⁻ q in image, rho q*g q := by rw [hzero,add_zero]
    _ = _ := vndfSlope_change_variables ax ay view hax hay hv g


theorem capInputMeasure_eq_interior :
    capInputMeasure=(volume : Measure (ℝ × ℝ)).restrict vndfUvDomain := by
  have hline : (volume : Measure (ℝ × ℝ)) (Set.univ ×ˢ ({0}:Set ℝ))=0 := by
    change ((volume : Measure ℝ).prod volume) (Set.univ ×ˢ ({0}:Set ℝ))=0
    simp [Measure.prod_prod]
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, p.2≠0 := by
    rw [ae_iff]
    have he : {p : ℝ × ℝ | ¬ p.2≠0}=Set.univ ×ˢ ({0}:Set ℝ) := by ext p;simp
    rw [he]
    exact hline
  change (volume : Measure (ℝ × ℝ)).restrict (Set.Ico 0 1 ×ˢ Set.Ico 0 1)=_
  apply Measure.restrict_congr_set
  filter_upwards [hae] with p hp
  apply propext
  change (p.1∈Set.Ico 0 1 ∧ p.2∈Set.Ico 0 1) ↔ (p.1∈Set.Ico 0 1 ∧ p.2∈Set.Ioo 0 1)
  simp only [Set.mem_Ico,Set.mem_Ioo]
  constructor
  · rintro ⟨hu,hv⟩
    exact ⟨hu,lt_of_le_of_ne hv.1 (Ne.symm hp),hv.2⟩
  · rintro ⟨hu,hv⟩
    exact ⟨hu,hv.1.le,hv.2⟩

theorem vndf_actual_global_integral (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2)
    (g : (ℝ × ℝ) → ℝ≥0∞) :
    ∫⁻ q, ENNReal.ofReal (MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) q)*g q =
    ∫⁻ p, g (halfSlope (anisotropicCapHalf ax ay view p.1 p.2)) ∂capInputMeasure := by
  rw [capInputMeasure_eq_interior]
  rw [vndfSlope_global_change_variables ax ay view hax hay hv g]
  apply setLIntegral_congr_fun vndfUvDomain_measurable
  intro p hp
  dsimp only
  rw [vndfSlope_eq_actual ax ay view hv p.1 p.2 hp.2.1.le hp.2.2]


theorem halfSlope_measurable : Measurable halfSlope := by
  unfold halfSlope
  fun_prop

theorem vndf_actual_slope_measure (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2) :
    capInputMeasure.map (fun p => halfSlope (anisotropicCapHalf ax ay view p.1 p.2))=
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun q => ENNReal.ofReal (MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) q)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hr : Measurable (fun q => ENNReal.ofReal
      (MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) q)) := by
    unfold MtlxSpec.anisotropicVisibleDensity MtlxSpec.ggxSlopeAnisotropic
    fun_prop
  have hm : Measurable (fun p : ℝ × ℝ => halfSlope (anisotropicCapHalf ax ay view p.1 p.2)) :=
    halfSlope_measurable.comp (anisotropicCapHalf_measurable ax ay view)
  rw [lintegral_map hg hm,
    lintegral_withDensity_eq_lintegral_mul _ hr hg]
  exact (vndf_actual_global_integral ax ay view hax hay hv g).symm


theorem vndf_actual_visible_measure (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2) :
    capInputMeasure.map (fun p => halfSlope (anisotropicCapHalf ax ay view p.1 p.2))=
      MtlxSpec.anisotropicVisibleMeasure ax ay (view 0) (view 1) (view 2) :=
  vndf_actual_slope_measure ax ay view hax hay hv


theorem slopeHalf_measurable : Measurable slopeHalf := by
  have hm : Measurable (fun q : ℝ × ℝ => (![q.1,q.2,1]:Vec)) := by
    apply Measurable.of_eval
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact normalizedReal_measurable.comp hm

theorem vndf_actual_half_measure (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2) :
    anisotropicCapSampleMeasure ax ay view=
      (MtlxSpec.anisotropicVisibleMeasure ax ay (view 0) (view 1) (view 2)).map slopeHalf := by
  have he : (anisotropicCapSampleMeasure ax ay view).map halfSlope=
      MtlxSpec.anisotropicVisibleMeasure ax ay (view 0) (view 1) (view 2) := by
    unfold anisotropicCapSampleMeasure
    rw [Measure.map_map halfSlope_measurable (anisotropicCapHalf_measurable ax ay view)]
    exact vndf_actual_visible_measure ax ay view hax hay hv
  rw [← he,Measure.map_map slopeHalf_measurable halfSlope_measurable]
  calc
    _ = (anisotropicCapSampleMeasure ax ay view).map id := Measure.map_id.symm
    _ = _ := by
      apply Measure.map_congr
      filter_upwards [anisotropicCapSampleMeasure_visible ax ay view hv] with h hh
      exact (slopeHalf_halfSlope h hh.1 hh.2.1).symm

end MtlxSpec.Transport
