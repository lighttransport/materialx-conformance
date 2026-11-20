import MtlxSpec.VndfMeasureTransport
import MtlxSpec.VndfPartition

/-
# Bridge from UV rectangle integrals to the VNDF input measure

The certified UV partition bounds `uvRectangleIntegral` (interval integrals over `[0,1]²`).
The VNDF input measure `capInputMeasure` is Lebesgue restricted to `Ico 0 1 × Ioo 0 1`.
This module proves they agree (boundary lines are Lebesgue null), so partition bounds can
be transported to integrals against `capInputMeasure` and then, by the change of variables
in `VndfMeasureTransport`, to the visible-normal measure.
-/
namespace MtlxSpec.Certified

open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The VNDF UV domain and the closed unit square agree up to Lebesgue-null boundary lines. -/
theorem vndfUvDomain_ae_eq_unitSquare :
    (vndfUvDomain : Set (ℝ × ℝ)) =ᵐ[(volume : Measure (ℝ × ℝ))]
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  rw [MeasureTheory.ae_eq_set]
  have hline (z : ℝ) : (volume : Measure (ℝ × ℝ)) {p | p.1 = z} = 0 := by
    have heq : {p : ℝ × ℝ | p.1 = z} = ({z} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext p; simp
    rw [heq, show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
      Measure.prod_prod]
    simp
  have hline2 (z : ℝ) : (volume : Measure (ℝ × ℝ)) {p | p.2 = z} = 0 := by
    have heq : {p : ℝ × ℝ | p.2 = z} = (Set.univ : Set ℝ) ×ˢ ({z} : Set ℝ) := by
      ext p; simp
    rw [heq, show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
      Measure.prod_prod]
    simp
  have hnul : (volume : Measure (ℝ × ℝ))
      ({p | p.1 = 0} ∪ {p | p.1 = 1} ∪ {p | p.2 = 0} ∪ {p | p.2 = 1}) = 0 := by
    simp [hline, hline2]
  constructor
  · apply measure_mono_null ?_ hnul
    intro p hp
    by_cases h10 : p.1 = 0
    · simp [h10]
    by_cases h11 : p.1 = 1
    · simp [h11]
    by_cases h20 : p.2 = 0
    · simp [h20]
    by_cases h21 : p.2 = 1
    · simp [h21]
    simp only [mem_sdiff, vndfUvDomain, mem_prod, mem_Ico, mem_Ioo, mem_Ioc] at hp
    have hpp1 : 0 < p.1 := lt_of_le_of_ne hp.1.1.1 (Ne.symm h10)
    have hp1le : p.1 ≤ 1 := le_of_lt hp.1.1.2
    have hpp2 : 0 < p.2 := hp.1.2.1
    have hp2le : p.2 ≤ 1 := le_of_lt hp.1.2.2
    exfalso
    exact hp.2 ⟨⟨hpp1, hp1le⟩, hpp2, hp2le⟩
  · apply measure_mono_null ?_ hnul
    intro p hp
    by_cases h10 : p.1 = 0
    · simp [h10]
    by_cases h11 : p.1 = 1
    · simp [h11]
    by_cases h20 : p.2 = 0
    · simp [h20]
    by_cases h21 : p.2 = 1
    · simp [h21]
    simp only [mem_sdiff, vndfUvDomain, mem_prod, mem_Ico, mem_Ioo, mem_Ioc] at hp
    have hp10 : 0 ≤ p.1 := le_of_lt hp.1.1.1
    have hp1lt : p.1 < 1 := lt_of_le_of_ne hp.1.1.2 h11
    have hpp2 : 0 < p.2 := hp.1.2.1
    have hp2lt : p.2 < 1 := lt_of_le_of_ne hp.1.2.2 h21
    exfalso
    exact hp.2 ⟨⟨hp10, hp1lt⟩, hpp2, hp2lt⟩

/-- A UV rectangle integral over the unit square equals the integral against `capInputMeasure`. -/
theorem uvRectangleIntegral_eq_capInput (f : ℝ → ℝ → ℝ)
    (hfi : Integrable (fun p : ℝ × ℝ => f p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)))) :
    uvRectangleIntegral f 0 1 0 1 = ∫ p, f p.1 p.2 ∂capInputMeasure := by
  have hrect : uvRectangleIntegral f 0 1 0 1 =
      ∫ p in (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), f p.1 p.2 ∂(volume : Measure (ℝ × ℝ)) := by
    rw [uvRectangleIntegral]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hinner : ∀ u, (∫ v in (0 : ℝ)..1, f u v) = ∫ v in Ioc (0 : ℝ) 1, f u v := by
      intro u
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp_rw [hinner]
    rw [← MeasureTheory.integral_prod (fun p : ℝ × ℝ => f p.1 p.2) hfi]
    rw [Measure.prod_restrict]
    rfl
  rw [hrect]
  rw [capInputMeasure_eq_interior]
  exact (Measure.restrict_congr_set vndfUvDomain_ae_eq_unitSquare.symm) ▸ rfl

end MtlxSpec.Certified
