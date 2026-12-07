import HairSpec.ConcreteEnergy

/-!
# Incident-side longitudinal densities (the renderer's sampler)

`hairLongitudinalDensity_integral_one` normalizes `M_p` over the **exitant**
inclination `θ_o`. A renderer that importance-samples the **incident** direction
(LightRT `chiangSample`, pbrt) needs the other marginal: for fixed `θ_o`,
`θ' ↦ M_p(θ', θ_o) cos θ'` is a unit density on `[-π/2, π/2]`
(`hairIncidentDensity_integral_one`). With cuticle tilt the spec evaluates
`M_p` at `θ_i^p = θ_i + (2 - 3p) α` (PBRSpec L2392-2400); in `θ_i` the density is
the translate, a unit density on `[-π/2 - s, π/2 - s]`
(`hairIncidentDensity_shift_integral_one`), and the part the sampler keeps on the
physical range `θ_i ∈ [-π/2, π/2 - s]` has mass at most `1`
(`hairIncidentDensity_kept_le_one`). The incident-side albedo with tilt is
therefore not pinned to the exitant-side normalization; the renderer test
measures `1.11` at `α = 0.157`.
-/

namespace HairSpec

open Real MeasureTheory

/-- `M_p` is symmetric in incident and exitant inclinations. -/
theorem hairMp_symm (v a b c d : ℝ) : hairMp v a b c d = hairMp v c d a b := by
  unfold hairMp
  rw [mul_comm a c, mul_comm b d]

/-- Incident-side longitudinal density for fixed exitant inclination `θ_o`. -/
noncomputable def hairIncidentDensity (v thetaO t : ℝ) : ℝ :=
  hairMp v (sin t) (cos t) (sin thetaO) (cos thetaO) * cos t

theorem continuous_hairIncidentDensity (v thetaO : ℝ) :
    Continuous (hairIncidentDensity v thetaO) := by
  unfold hairIncidentDensity hairMp
  apply Continuous.mul _ continuous_cos
  apply Continuous.div_const
  apply Continuous.mul
  · fun_prop
  · exact continuous_hairBesselI0.comp (by fun_prop)

theorem hairIncidentDensity_nonneg {v thetaO t : ℝ} (hv : 0 < v) (ht : 0 ≤ cos t) :
    0 ≤ hairIncidentDensity v thetaO t :=
  mul_nonneg (hairMp_nonneg _ _ _ _ _ hv) ht

/-- **Incident-side normalization:** `∫_{-π/2}^{π/2} M_p(θ', θ_o) cos θ' dθ' = 1`. -/
theorem hairIncidentDensity_integral_one {v : ℝ} (hv : 0 < v) (thetaO : ℝ) :
    ∫ t in (-(π / 2))..(π / 2), hairIncidentDensity v thetaO t = 1 := by
  have hsq : sin thetaO ^ 2 + cos thetaO ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hden : 2 * v * sinh (1 / v) ≠ 0 := by
    have : 0 < sinh (1 / v) := Real.sinh_pos_iff.mpr (by positivity)
    positivity
  have hstep : (∫ t in (-(π / 2))..(π / 2), hairIncidentDensity v thetaO t) =
      (1 / (2 * v * sinh (1 / v))) *
        ∫ t in (-(π / 2))..(π / 2),
          cos t * exp (-(sin thetaO * sin t) / v) *
            hairBesselI0 (cos thetaO * cos t / v) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold hairIncidentDensity hairMp
    rw [mul_comm (sin t) (sin thetaO), mul_comm (cos t) (cos thetaO)]
    field_simp
  rw [hstep, integral_cos_exp_sin_hairBesselI0 v (sin thetaO) (cos thetaO) hv hsq]
  field_simp

/-- **Tilted lobe in `θ_i`:** the density `M_p(θ_i + s, θ_o) cos(θ_i + s)` is a unit
density on `[-π/2 - s, π/2 - s]`. -/
theorem hairIncidentDensity_shift_integral_one {v : ℝ} (hv : 0 < v) (thetaO s : ℝ) :
    ∫ t in (-(π / 2) - s)..(π / 2 - s), hairIncidentDensity v thetaO (t + s) = 1 := by
  rw [intervalIntegral.integral_comp_add_right]
  simp only [sub_add_cancel]
  exact hairIncidentDensity_integral_one hv thetaO

/-- **Kept mass ≤ 1:** for a tilt `0 ≤ s ≤ π`, the sampler keeps only
`θ_i ∈ [-π/2, π/2 - s]`, which carries at most the whole unit mass. -/
theorem hairIncidentDensity_kept_le_one {v : ℝ} (hv : 0 < v) (thetaO : ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsπ : s ≤ π) :
    ∫ t in (-(π / 2))..(π / 2 - s), hairIncidentDensity v thetaO (t + s) ≤ 1 := by
  have hc : Continuous (fun t => hairIncidentDensity v thetaO (t + s)) :=
    (continuous_hairIncidentDensity v thetaO).comp (continuous_id.add continuous_const)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-(π / 2) - s) (-(π / 2)))
    (hc.intervalIntegrable (μ := volume) (-(π / 2)) (π / 2 - s))
  rw [hairIncidentDensity_shift_integral_one hv thetaO s] at hsplit
  have hfirst : 0 ≤ ∫ t in (-(π / 2) - s)..(-(π / 2)), hairIncidentDensity v thetaO (t + s) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    apply hairIncidentDensity_nonneg hv
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [ht.1, ht.2, Real.pi_pos]
  linarith

/-- Without tilt the sampler keeps the whole unit mass. -/
theorem hairIncidentDensity_kept_untilted {v : ℝ} (hv : 0 < v) (thetaO : ℝ) :
    ∫ t in (-(π / 2))..(π / 2 - 0), hairIncidentDensity v thetaO (t + 0) = 1 := by
  simpa using hairIncidentDensity_integral_one hv thetaO

/-- **Lobe mixture (LightRT `chiangPdf`, untilted):** with lobe weights `w p ≥ 0`
summing to `1` and per-lobe variances `v p > 0`, the longitudinal mixture
`∑ₚ w p · M_p(θ', θ_o) cos θ'` is a unit density on `[-π/2, π/2]`. -/
theorem hairIncidentMixture_integral_one {n : ℕ} (w v : Fin n → ℝ)
    (hv : ∀ p, 0 < v p) (hw : ∑ p, w p = 1) (thetaO : ℝ) :
    ∫ t in (-(π / 2))..(π / 2), ∑ p, w p * hairIncidentDensity (v p) thetaO t = 1 := by
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, hairIncidentDensity_integral_one (hv _),
      mul_one, hw]
  · intro p _
    exact ((continuous_hairIncidentDensity (v p) thetaO).const_smul (w p)).intervalIntegrable _ _

/-- With tilt shifts `0 ≤ s p ≤ π`, the kept mixture mass is at most `1`. -/
theorem hairIncidentMixture_kept_le_one {n : ℕ} (w v s : Fin n → ℝ)
    (hv : ∀ p, 0 < v p) (hw0 : ∀ p, 0 ≤ w p) (hw : ∑ p, w p = 1)
    (hs0 : ∀ p, 0 ≤ s p) (hsπ : ∀ p, s p ≤ π) (thetaO : ℝ) :
    ∑ p, w p * ∫ t in (-(π / 2))..(π / 2 - s p), hairIncidentDensity (v p) thetaO (t + s p)
      ≤ 1 := by
  calc ∑ p, w p * ∫ t in (-(π / 2))..(π / 2 - s p), hairIncidentDensity (v p) thetaO (t + s p)
      ≤ ∑ p, w p * 1 := by
        apply Finset.sum_le_sum
        intro p _
        exact mul_le_mul_of_nonneg_left
          (hairIncidentDensity_kept_le_one (hv p) thetaO (hs0 p) (hsπ p)) (hw0 p)
    _ = 1 := by simp [hw]

end HairSpec
