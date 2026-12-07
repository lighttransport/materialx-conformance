import HairSpec.SamplerDensity
import Mathlib

/-!
# Cuticle tilt breaks incident-side normalization

`hairIncidentDensity_integral_one` gives `∫ M_p(θ', θ_o) cos θ' dθ' = 1` over the
incident inclination. The spec evaluates `M_p` at the tilted
`θ_i^p = θ_i + (2 - 3p) α` (PBRSpec L2392-2400) while the measure stays
`cos θ_i dθ_i`, so the incident-side longitudinal albedo
`∫ M_p(θ_i + s, θ_o) cos θ_i dθ_i` need not be `1`. Witness: grazing exit
`θ_o = π/2`, `v = 1/4`, `s = -π/2` (the `TT` lobe, `s = -α`, at cuticle angle
`1`); the integral exceeds `1`. The renderer furnace measures the same effect at
moderate tilt (`E = 1.11` at `α = 0.157`).
-/

namespace HairSpec

open Real MeasureTheory

/-- `√e < 2`. -/
lemma exp_half_lt_two : exp (1 / 2 : ℝ) < 2 := by
  have h : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have he : exp (1 : ℝ) < 4 := by linarith [Real.exp_one_lt_d9]
  nlinarith [exp_pos (1 / 2 : ℝ)]

/-- **Tilt excess:** the incident-side longitudinal albedo with tilt can exceed `1`. -/
theorem hairIncidentAlbedo_tilt_gt_one :
    1 < ∫ t in (-(π / 2))..(π / 2),
      hairMp (1 / 4) (sin (t - π / 2)) (cos (t - π / 2)) (sin (π / 2)) (cos (π / 2)) * cos t := by
  set f := fun t : ℝ =>
    hairMp (1 / 4) (sin (t - π / 2)) (cos (t - π / 2)) (sin (π / 2)) (cos (π / 2)) * cos t
  have hcont : Continuous f := by
    unfold f hairMp
    apply Continuous.mul _ continuous_cos
    apply Continuous.div_const
    apply Continuous.mul
    · fun_prop
    · exact continuous_hairBesselI0.comp (by fun_prop)
  have hpi : (1 / 2 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
  have hsh : 0 < sinh (4 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  -- constant lower bound on the window `[-1/2, 1/2]`
  set K : ℝ := exp (7 / 2) * (7 / 8) / (2 * (1 / 4) * sinh 4) with hK
  have hlow : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), K ≤ f t := by
    intro t ht
    have hc : 7 / 8 ≤ cos t := by
      have := Real.one_sub_sq_div_two_le_cos (x := t)
      nlinarith [ht.1, ht.2]
    have hI := hairBesselI0_ge_one (cos (t - π / 2) * cos (π / 2) / (1 / 4))
    have hs : sin (t - π / 2) = -cos t := by rw [Real.sin_sub_pi_div_two]
    have hE : exp (7 / 2) ≤ exp (-(sin (t - π / 2) * sin (π / 2)) / (1 / 4)) := by
      apply exp_le_exp.mpr
      rw [hs, Real.sin_pi_div_two]
      linarith
    unfold f hairMp
    rw [hK]
    have h14 : (1 : ℝ) / (1 / 4) = 4 := by norm_num
    have hd : 0 < 2 * (1 / 4 : ℝ) * sinh 4 := by linarith
    rw [h14]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]
    have := mul_le_mul hE hI zero_le_one (exp_pos _).le
    have h2 := mul_le_mul this hc (by norm_num) (by positivity)
    linarith
  have hwin : K ≤ ∫ t in (-(1 / 2) : ℝ)..(1 / 2), f t := by
    have := intervalIntegral.integral_mono_on (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)
      (by simp : IntervalIntegrable (fun _ => K) volume (-(1 / 2)) (1 / 2))
      (hcont.intervalIntegrable _ _) hlow
    norm_num at this
    linarith
  have hmono : (∫ t in (-(1 / 2) : ℝ)..(1 / 2), f t) ≤ ∫ t in (-(π / 2))..(π / 2), f t := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by norm_num) hpi
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      rw [Pi.zero_apply]
      exact mul_nonneg (hairMp_nonneg _ _ _ _ _ (by norm_num))
        (Real.cos_nonneg_of_mem_Icc ⟨ht.1.le, ht.2⟩)
    · exact hcont.intervalIntegrable _ _
  have hK1 : 1 < K := by
    rw [hK, lt_div_iff₀ (by positivity)]
    have hs4 : sinh (4 : ℝ) < exp 4 / 2 := by
      rw [Real.sinh_eq]; linarith [exp_pos (-(4 : ℝ))]
    have h4 : exp (4 : ℝ) = exp (7 / 2) * exp (1 / 2) := by rw [← exp_add]; norm_num
    have := exp_half_lt_two
    nlinarith [exp_pos (7 / 2 : ℝ)]
  linarith

end HairSpec
