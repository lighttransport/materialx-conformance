import MtlxSpec.IntegratedLobes
import Mathlib.Analysis.SpecialFunctions.PolarCoord

namespace MtlxSpec
open MeasureTheory Real Set
open scoped ENNReal

/-- SPEC: MaterialX.PBRSpec.md L1111-1165. Open angular incident hemisphere. -/
def hemisphereAngles : Set (ℝ × ℝ) := Ioo 0 (π/2) ×ˢ Ioo 0 (2*π)

/-- Projection of the incident hemisphere to its unit disc. -/
noncomputable def hemisphereProjection (p : ℝ × ℝ) : ℝ × ℝ :=
  (sin p.1*cos (p.2-π), sin p.1*sin (p.2-π))

noncomputable def hemisphereDerivative (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![cos p.1*cos (p.2-π), -sin p.1*sin (p.2-π);
       cos p.1*sin (p.2-π), sin p.1*cos (p.2-π)]).toContinuousLinearMap

theorem hemisphere_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt hemisphereProjection (hemisphereDerivative p) p := by
  have hsin := (hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
  have hcos := (hasDerivAt_cos (p.2-π)).comp_hasFDerivAt p ((hasFDerivAt_snd (𝕜 := ℝ)).sub_const π)
  have hsin2 := (hasDerivAt_sin (p.2-π)).comp_hasFDerivAt p ((hasFDerivAt_snd (𝕜 := ℝ)).sub_const π)
  have h := (hsin.mul hcos).prodMk (hsin.mul hsin2)
  unfold hemisphereDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  refine h.congr_fderiv ?_
  ext v <;> simp <;> ring

theorem hemisphere_det (p : ℝ × ℝ) :
    (hemisphereDerivative p).det = cos p.1*sin p.1 := by
  unfold hemisphereDerivative
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  calc _ = cos p.1*sin p.1*(sin (p.2-π)^2+cos (p.2-π)^2) := by ring
       _ = _ := by rw [sin_sq_add_cos_sq]; ring

theorem hemisphere_projection_injective : InjOn hemisphereProjection hemisphereAngles := by
  intro p hp q hq heq
  have htarget : ∀ r ∈ hemisphereAngles, (sin r.1,r.2-π) ∈ polarCoord.target := by
    intro r hr
    exact ⟨sin_pos_of_pos_of_lt_pi hr.1.1 (by linarith [hr.1.2, pi_pos]), ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩⟩
  have h := polarCoord.symm.injOn (htarget p hp) (htarget q hq) heq
  have hsin : sin p.1=sin q.1 := congrArg Prod.fst h
  have hp' : p.1 ∈ Icc (-(π/2)) (π/2) := ⟨by linarith [hp.1.1,pi_pos], hp.1.2.le⟩
  have hq' : q.1 ∈ Icc (-(π/2)) (π/2) := ⟨by linarith [hq.1.1,pi_pos], hq.1.2.le⟩
  exact Prod.ext (injOn_sin hp' hq' hsin) (by have hh := congrArg Prod.snd h; dsimp at hh; linarith)

theorem hemisphere_projection_mem (p : ℝ × ℝ) (hp : p ∈ hemisphereAngles) :
    hemisphereProjection p ∈ discU := by
  have hc : 0 < cos p.1 := cos_pos_of_mem_Ioo ⟨by linarith [hp.1.1, pi_pos], hp.1.2⟩
  dsimp [hemisphereProjection, discU]
  nlinarith [sin_sq_add_cos_sq p.1, sin_sq_add_cos_sq (p.2-π), sq_pos_of_pos hc]

/-- Angular integral is bounded by the disc integral, with the exact cosine Jacobian.
The omitted seam and pole cannot increase the nonnegative integral. -/
theorem hemisphere_lintegral_le_disc (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p in hemisphereAngles, ENNReal.ofReal (cos p.1*sin p.1)*f (hemisphereProjection p)) ≤
      ∫⁻ p in discU, f p := by
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (ℝ × ℝ)))
    (f := hemisphereProjection) (f' := hemisphereDerivative)
    (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun p _ => (hemisphere_hasFDerivAt p).hasFDerivWithinAt)
    hemisphere_projection_injective f
  change (∫⁻ p in hemisphereProjection '' hemisphereAngles, f p) = _ at hcov
  have heq : (∫⁻ p in hemisphereAngles, ENNReal.ofReal (cos p.1*sin p.1)*f (hemisphereProjection p)) =
      ∫⁻ p in hemisphereProjection '' hemisphereAngles, f p := by
    rw [hcov]
    apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    dsimp only
    rw [hemisphere_det, abs_of_nonneg (mul_nonneg
      (cos_nonneg_of_mem_Icc ⟨by linarith [hp.1.1,pi_pos], hp.1.2.le⟩)
      (sin_nonneg_of_nonneg_of_le_pi hp.1.1.le (by linarith [hp.1.2,pi_pos])))]
  rw [heq]
  exact lintegral_mono_set (Set.image_subset_iff.mpr hemisphere_projection_mem)

end MtlxSpec
