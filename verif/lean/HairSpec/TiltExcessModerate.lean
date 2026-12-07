import HairSpec.TiltExcess

/-!
# Tilt excess at a realistic setting

`hairIncidentAlbedo_tilt_gt_one` uses an extreme witness (`s = -π/2`). Here the
setting is realistic: the `TT` lobe (`s = -α`) at cuticle tilt `α = 3/20` rad
(`8.6°`; the renderer test uses `α = 0.157`), longitudinal variance `v = 1/100`
and exit inclination `θ_o = 1`. The incident-side albedo
`∫ M_p(θ_i - α, θ_o) cos θ_i dθ_i` exceeds `21/20 · (1 - 600 e⁻¹²) > 1.04`.

Proof: the untilted density `D(u) = M_p(u, θ_o) cos u` is a unit density
(`hairIncidentDensity_integral_one`). Outside the window `u ∈ [-3/2, -1/2]`,
`I₀(x) ≤ eˣ` gives `D ≤ 200 e^{100 (cos(u+1) - 1)} ≤ 200 e⁻¹²`, so the window
carries mass `≥ 1 - 600 e⁻¹²`. On the window `cos(u + α) ≥ (21/20) cos u`.
-/

namespace HairSpec

open Real MeasureTheory

private lemma cos_half_le : cos (1 / 2 : ℝ) ≤ 22 / 25 := by
  have h := Real.cos_bound (x := 1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_le] at h
  have : |(1 / 2 : ℝ)| ^ 4 * (5 / 96) = 5 / 1536 := by rw [abs_of_pos (by norm_num)]; norm_num
  linarith [h.2]

private lemma exp_twelve_ge : (150000 : ℝ) ≤ exp 12 := by
  have h : exp (12 : ℝ) = exp 1 ^ 12 := by rw [← exp_nat_mul]; norm_num
  have he : (2.7 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [h]
  calc (150000 : ℝ) ≤ 2.7 ^ 12 := by norm_num
    _ ≤ exp 1 ^ 12 := by gcongr

/-- Pointwise tail bound of the untilted density (`v = 1/100`, `θ_o = 1`). -/
private lemma density_tail {t : ℝ} (hct : 0 ≤ cos t) (hc : cos (t + 1) ≤ 22 / 25) :
    hairIncidentDensity (1 / 100) 1 t ≤ 200 * exp (-12) := by
  have hc1 : 0 ≤ cos (1 : ℝ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hct1 : cos t ≤ 1 := Real.cos_le_one t
  have hI := hairBesselI0_le_exp (x := cos t * cos 1 / (1 / 100))
    (by have := mul_nonneg hct hc1; positivity)
  have hsh : exp 100 / 4 ≤ sinh 100 := by
    rw [Real.sinh_eq]
    have h1 : exp (-(100 : ℝ)) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    have h2 : (101 : ℝ) ≤ exp 100 := by linarith [add_one_le_exp (100 : ℝ)]
    linarith
  have hexp : exp (-(sin t * sin 1) / (1 / 100)) * exp (cos t * cos 1 / (1 / 100)) ≤ exp 88 := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have := Real.cos_add t 1
    have h100 : -(sin t * sin 1) / (1 / 100) + cos t * cos 1 / (1 / 100) = 100 * cos (t + 1) := by
      rw [this]; ring
    rw [h100]; linarith
  have hM : hairMp (1 / 100) (sin t) (cos t) (sin 1) (cos 1) ≤ 200 * exp (-12) := by
    unfold hairMp
    have h14 : (1 : ℝ) / (1 / 100) = 100 := by norm_num
    rw [h14]
    have hden : 0 < 2 * (1 / 100 : ℝ) * sinh 100 := by
      have := exp_pos (100 : ℝ); nlinarith
    rw [div_le_iff₀ hden]
    have hE : exp (88 : ℝ) = exp (-12) * exp 100 := by rw [← exp_add]; norm_num
    have hI0 := hairBesselI0_nonneg (cos t * cos 1 / (1 / 100))
    calc exp (-(sin t * sin 1) / (1 / 100)) * hairBesselI0 (cos t * cos 1 / (1 / 100))
        ≤ exp (-(sin t * sin 1) / (1 / 100)) * exp (cos t * cos 1 / (1 / 100)) :=
          mul_le_mul_of_nonneg_left hI (exp_pos _).le
      _ ≤ exp 88 := hexp
      _ = 200 * exp (-12) * (2 * (1 / 100) * (exp 100 / 4)) := by rw [hE]; ring
      _ ≤ 200 * exp (-12) * (2 * (1 / 100) * sinh 100) := by
          gcongr
  unfold hairIncidentDensity
  have hM0 := hairMp_nonneg (1 / 100) (sin t) (cos t) (sin 1) (cos 1) (by norm_num)
  calc hairMp (1 / 100) (sin t) (cos t) (sin 1) (cos 1) * cos t
      ≤ hairMp (1 / 100) (sin t) (cos t) (sin 1) (cos 1) * 1 :=
        mul_le_mul_of_nonneg_left hct1 hM0
    _ ≤ 200 * exp (-12) := by linarith

/-- `cos w ≤ 22/25` for `1/2 ≤ |w| ≤ π`. -/
private lemma cos_le_of_far {w : ℝ} (h1 : 1 / 2 ≤ |w|) (h2 : |w| ≤ π) : cos w ≤ 22 / 25 := by
  rw [← Real.cos_abs]
  exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) h2 h1).trans cos_half_le

/-- **Tilt excess at a realistic setting** (`TT` lobe, `α = 3/20`, `v = 1/100`,
`θ_o = 1`): the incident-side longitudinal albedo exceeds `1`. -/
theorem hairIncidentAlbedo_tilt_moderate_gt_one :
    1 < ∫ t in (-(π / 2))..(π / 2),
      hairMp (1 / 100) (sin (t - 3 / 20)) (cos (t - 3 / 20)) (sin 1) (cos 1) * cos t := by
  set σ : ℝ := 3 / 20
  set D := hairIncidentDensity (1 / 100) 1
  set τ : ℝ := 200 * exp (-12)
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  have hDc : Continuous D := continuous_hairIncidentDensity _ _
  have hDnorm : ∫ t in (-(π / 2))..(π / 2), D t = 1 :=
    hairIncidentDensity_integral_one (by norm_num) 1
  have hcosI : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), 0 ≤ cos t :=
    fun t ht => Real.cos_nonneg_of_mem_Icc ht
  -- tails
  have htail1 : ∫ t in (-(π / 2))..(-(3 / 2) : ℝ), D t ≤ (π / 2 - 3 / 2) * τ := by
    have := intervalIntegral.integral_mono_on (by linarith : (-(π / 2)) ≤ (-(3 / 2) : ℝ))
      (hDc.intervalIntegrable _ _) (by simp : IntervalIntegrable (fun _ => τ) volume _ _)
      (fun t ht => density_tail (hcosI t ⟨ht.1, by linarith [ht.2]⟩)
        (cos_le_of_far (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
          (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1])))
    simp at this; linarith
  have htail2 : ∫ t in (-(1 / 2) : ℝ)..(π / 2), D t ≤ (π / 2 + 1 / 2) * τ := by
    have := intervalIntegral.integral_mono_on (by linarith : (-(1 / 2) : ℝ) ≤ π / 2)
      (hDc.intervalIntegrable _ _) (by simp : IntervalIntegrable (fun _ => τ) volume _ _)
      (fun t ht => density_tail (hcosI t ⟨by linarith [ht.1], ht.2⟩)
        (cos_le_of_far (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
          (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])))
    simp at this; linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hDc.intervalIntegrable (μ := volume) (-(π / 2)) (-(3 / 2)))
    (hDc.intervalIntegrable (μ := volume) (-(3 / 2)) (-(1 / 2)))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hDc.intervalIntegrable (μ := volume) (-(π / 2)) (-(1 / 2)))
    (hDc.intervalIntegrable (μ := volume) (-(1 / 2)) (π / 2))
  have hτ : τ ≤ 200 / 150000 := by
    have h := exp_twelve_ge
    have : exp (-12 : ℝ) = 1 / exp 12 := by rw [exp_neg]; ring
    simp only [τ]; rw [this]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmid : 1 - 3 * τ ≤ ∫ t in (-(3 / 2) : ℝ)..(-(1 / 2)), D t := by
    have hτ0 : 0 ≤ τ := by positivity
    nlinarith
  -- window lower bound
  set Fθ := fun t : ℝ =>
    hairMp (1 / 100) (sin (t - σ)) (cos (t - σ)) (sin 1) (cos 1) * cos t
  have hFc : Continuous Fθ := by
    unfold Fθ hairMp
    apply Continuous.mul _ continuous_cos
    apply Continuous.div_const
    apply Continuous.mul
    · fun_prop
    · exact continuous_hairBesselI0.comp (by fun_prop)
  have hsinσ : (3 / 20 : ℝ) - (3 / 20) ^ 3 / 6 < sin σ := Real.sin_gt_sub_cube (by norm_num)
  have hcosσ : 1 - (3 / 20 : ℝ) ^ 2 / 2 ≤ cos σ := Real.one_sub_sq_div_two_le_cos
  have hsinh : (1 / 2 : ℝ) - (1 / 2) ^ 3 / 6 < sin (1 / 2) := Real.sin_gt_sub_cube (by norm_num)
  have hwin_pt : ∀ t ∈ Set.Icc (-(3 / 2) + σ) (-(1 / 2) + σ), 21 / 20 * D (t - σ) ≤ Fθ t := by
    intro t ht
    set u := t - σ with hu
    have hu1 : -(3 / 2) ≤ u := by simp only [hu]; linarith [ht.1]
    have hu2 : u ≤ -(1 / 2) := by simp only [hu]; linarith [ht.2]
    have hcu : 0 ≤ cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hcu1 : cos u ≤ 1 := Real.cos_le_one u
    have hsu : sin (1 / 2) ≤ -sin u := by
      rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have ht' : t = u + σ := by simp only [hu]; ring
    have hcos : 21 / 20 * cos u ≤ cos t := by
      rw [ht', Real.cos_add]
      have hs0 : 0 < sin σ := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hsu hs0.le]
    unfold Fθ D hairIncidentDensity
    rw [← hu]
    have hM0 := hairMp_nonneg (1 / 100) (sin u) (cos u) (sin 1) (cos 1) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hcos hM0]
  have hwin : 21 / 20 * ∫ t in (-(3 / 2) : ℝ)..(-(1 / 2)), D t ≤
      ∫ t in (-(3 / 2) + σ)..(-(1 / 2) + σ), Fθ t := by
    have hsub : (∫ t in (-(3 / 2) + σ)..(-(1 / 2) + σ), D (t - σ)) =
        ∫ t in (-(3 / 2) : ℝ)..(-(1 / 2)), D t := by
      rw [intervalIntegral.integral_comp_sub_right]; simp
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by simp only [σ]; norm_num)
      ((continuous_const.mul (hDc.comp (continuous_id.sub continuous_const)) :
        Continuous fun t => 21 / 20 * D (t - σ)).intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _) hwin_pt
  have hmono : (∫ t in (-(3 / 2) + σ)..(-(1 / 2) + σ), Fθ t) ≤
      ∫ t in (-(π / 2))..(π / 2), Fθ t := by
    apply intervalIntegral.integral_mono_interval (by simp only [σ]; linarith)
      (by simp only [σ]; norm_num) (by simp only [σ]; linarith)
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      rw [Pi.zero_apply]
      exact mul_nonneg (hairMp_nonneg _ _ _ _ _ (by norm_num))
        (Real.cos_nonneg_of_mem_Icc ⟨ht.1.le, ht.2⟩)
    · exact hFc.intervalIntegrable _ _
  have hτ0 : 0 ≤ τ := by positivity
  show 1 < ∫ t in (-(π / 2))..(π / 2), Fθ t
  nlinarith
end HairSpec
