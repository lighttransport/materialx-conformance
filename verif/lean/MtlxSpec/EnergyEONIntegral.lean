import MtlxSpec.EnergyEON

/-!
# EON single-scatter albedo: the azimuthal integral
SPEC: MaterialX.PBRSpec.md L2186-2215.
-/
namespace MtlxSpec
open Real intervalIntegral

theorem integral_posPart_cos_full :
    ∫ φ in (0:ℝ)..(2 * π), max (cos φ) 0 = 2 := by
  have hc : Continuous fun φ : ℝ => max (cos φ) 0 := continuous_cos.max continuous_const
  have i1 : IntervalIntegrable (fun φ : ℝ => max (cos φ) 0) MeasureTheory.volume 0 (π / 2) :=
    hc.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun φ : ℝ => max (cos φ) 0) MeasureTheory.volume (π / 2) (3 * π / 2) :=
    hc.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun φ : ℝ => max (cos φ) 0) MeasureTheory.volume (3 * π / 2) (2 * π) :=
    hc.intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals (b := π / 2) (c := 2 * π) (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _),
      ← integral_add_adjacent_intervals (a := π / 2) (b := 3 * π / 2) (c := 2 * π)
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ φ in (0:ℝ)..(π / 2), max (cos φ) 0 = ∫ φ in (0:ℝ)..(π / 2), cos φ := by
    apply integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hφ
    exact max_eq_left (cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, pi_pos], hφ.2⟩)
  have e2 : ∫ φ in (π / 2)..(3 * π / 2), max (cos φ) 0 = 0 := by
    have : ∫ φ in (π / 2)..(3 * π / 2), max (cos φ) 0 = ∫ φ in (π / 2)..(3 * π / 2), (0:ℝ) := by
      apply integral_congr
      intro φ hφ
      rw [Set.uIcc_of_le (by linarith [pi_pos])] at hφ
      exact max_eq_right (cos_nonpos_of_pi_div_two_le_of_le hφ.1 (by linarith [hφ.2, pi_pos]))
    simpa using this
  have e3 : ∫ φ in (3 * π / 2)..(2 * π), max (cos φ) 0 = ∫ φ in (3 * π / 2)..(2 * π), cos φ := by
    apply integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hφ
    obtain ⟨hl, hu⟩ := hφ
    have hmem : φ - 2 * π ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
    have h := max_eq_left (cos_nonneg_of_mem_Icc hmem)
    rw [cos_sub_two_pi] at h
    exact h
  rw [e1, e2, e3, integral_cos, integral_cos]
  have s1 : sin (3 * π / 2) = -1 := by
    have : 3 * π / 2 = π / 2 + π := by ring
    rw [this, sin_add_pi, sin_pi_div_two]
  simp [s1, sin_two_pi]
  norm_num

theorem integral_cos_full : ∫ φ in (0:ℝ)..(2 * π), cos φ = 0 := by
  rw [integral_cos]; simp

/-- Azimuthal integral of the EON roughness term `s / max` (s > 0) or `s` (s ≤ 0), with
`s = k cos φ`, `k ≥ 0`, `m > 0`. -/
theorem integral_eon_sOverT (k m : ℝ) (hk : 0 ≤ k) (hm : 0 < m) :
    ∫ φ in (0:ℝ)..(2 * π), (if 0 < k * cos φ then k * cos φ / m else k * cos φ)
      = 2 * k * (1 / m - 1) := by
  have h : ∀ φ : ℝ, (if 0 < k * cos φ then k * cos φ / m else k * cos φ)
      = k * cos φ + (k * (1 / m - 1)) * max (cos φ) 0 := by
    intro φ
    rcases hk.eq_or_lt with h0 | hpos
    · subst h0; simp
    · by_cases hc : 0 < cos φ
      · have : 0 < k * cos φ := mul_pos hpos hc
        rw [if_pos this, max_eq_left hc.le]
        field_simp
        ring
      · have : ¬ 0 < k * cos φ := fun h => hc (pos_of_mul_pos_right h hk |> fun x => x)
        rw [if_neg this, max_eq_right (not_lt.mp hc)]
        ring
  simp_rw [h]
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; exact continuous_const.mul (continuous_cos.max continuous_const)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_full, integral_posPart_cos_full]
  ring

/-- Directional single-scatter albedo of the EON BRDF toward the view polar angle `θo`:
the cosine-weighted integral over the hemisphere (azimuth inner, polar angle outer). -/
noncomputable def eonSingleScatterAlbedo (ρ σ θo : ℝ) : ℝ :=
  ∫ θi in (0:ℝ)..(π / 2),
    (∫ φ in (0:ℝ)..(2 * π),
      eonSingleScatter ρ σ (cos θi * cos θo + sin θi * sin θo * cos φ) (cos θi) (cos θo)) *
    cos θi * sin θi

theorem eon_inner (ρ σ θi θo : ℝ) (hi0 : 0 ≤ θi) (hi1 : θi ≤ π / 2) (ho0 : 0 ≤ θo)
    (ho1 : θo < π / 2) :
    ∫ φ in (0:ℝ)..(2 * π),
      eonSingleScatter ρ σ (cos θi * cos θo + sin θi * sin θo * cos φ) (cos θi) (cos θo)
      = 2 * ρ * eonA σ * (1 + σ * (sin θi * sin θo) * (1 / max (cos θi) (cos θo) - 1) / π) := by
  have hco : 0 < cos θo := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩
  have hk : 0 ≤ sin θi * sin θo :=
    mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hi0 (by linarith [pi_pos]))
      (sin_nonneg_of_nonneg_of_le_pi ho0 (by linarith [pi_pos]))
  have hm : 0 < max (cos θi) (cos θo) := lt_of_lt_of_le hco (le_max_right _ _)
  have h : ∀ φ : ℝ,
      eonSingleScatter ρ σ (cos θi * cos θo + sin θi * sin θo * cos φ) (cos θi) (cos θo)
      = ρ / π * eonA σ + (ρ / π * eonA σ * σ) *
          (if 0 < (sin θi * sin θo) * cos φ then (sin θi * sin θo) * cos φ / max (cos θi) (cos θo)
           else (sin θi * sin θo) * cos φ) := by
    intro φ
    unfold eonSingleScatter
    have e : cos θi * cos θo + sin θi * sin θo * cos φ - cos θi * cos θo
        = (sin θi * sin θo) * cos φ := by ring
    simp only [e]
    ring
  simp_rw [h]
  have hint : IntervalIntegrable
      (fun φ : ℝ => if 0 < (sin θi * sin θo) * cos φ
          then (sin θi * sin θo) * cos φ / max (cos θi) (cos θo) else (sin θi * sin θo) * cos φ)
      MeasureTheory.volume 0 (2 * π) := by
    have : (fun φ : ℝ => if 0 < (sin θi * sin θo) * cos φ
          then (sin θi * sin θo) * cos φ / max (cos θi) (cos θo) else (sin θi * sin θo) * cos φ)
        = fun φ => (sin θi * sin θo) * cos φ +
            ((sin θi * sin θo) * (1 / max (cos θi) (cos θo) - 1)) * max (cos φ) 0 := by
      funext φ
      rcases hk.eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · by_cases hc : 0 < cos φ
        · rw [if_pos (mul_pos hpos hc), max_eq_left hc.le]; field_simp; ring
        · rw [if_neg (fun h => hc (pos_of_mul_pos_right h hk)), max_eq_right (not_lt.mp hc)]; ring
    rw [this]
    apply Continuous.intervalIntegrable
    exact (continuous_const.mul continuous_cos).add
      (continuous_const.mul (continuous_cos.max continuous_const))
  rw [integral_add (by apply Continuous.intervalIntegrable; exact continuous_const)
        (hint.const_mul _),
    intervalIntegral.integral_const_mul (ρ / π * eonA σ * σ), integral_eon_sOverT _ _ hk hm]
  simp
  field_simp

theorem integral_sin_sq_cos (a b : ℝ) :
    ∫ x in a..b, sin x ^ 2 * cos x = (sin b ^ 3 - sin a ^ 3) / 3 := by
  have h := integral_eq_sub_of_hasDerivAt (f := fun x => sin x ^ 3 / 3)
    (f' := fun x => sin x ^ 2 * cos x) (a := a) (b := b)
    (by
      intro x _
      have := ((hasDerivAt_sin x).pow 3).div_const 3
      convert this using 1
      simp; ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [h]; ring

theorem eon_polar_integral (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π / 2) :
    ∫ θi in (0:ℝ)..(π / 2), (1 / max (cos θi) (cos θo) - 1) * (sin θi ^ 2 * cos θi)
      = (θo / 2 - sin θo * cos θo / 2) - sin θo ^ 3 / 3
        + (1 / cos θo - 1) * (1 - sin θo ^ 3) / 3 := by
  have hco : 0 < cos θo := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩
  have hcont : Continuous fun θi : ℝ => (1 / max (cos θi) (cos θo) - 1) * (sin θi ^ 2 * cos θi) := by
    apply Continuous.mul
    · exact (Continuous.div continuous_const (continuous_cos.max continuous_const)
        (fun x => ne_of_gt (lt_of_lt_of_le hco (le_max_right _ _)))).sub continuous_const
    · fun_prop
  rw [← integral_add_adjacent_intervals (b := θo) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  have e1 : ∫ θi in (0:ℝ)..θo, (1 / max (cos θi) (cos θo) - 1) * (sin θi ^ 2 * cos θi)
      = ∫ θi in (0:ℝ)..θo, (sin θi ^ 2 - sin θi ^ 2 * cos θi) := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le ho0] at hx
    have hcx : cos θo ≤ cos x :=
      cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [pi_pos, hx.2, ho1]) hx.2
    have hcpos : 0 < cos x := lt_of_lt_of_le hco hcx
    simp only [max_eq_left hcx]
    field_simp
  have e2 : ∫ θi in θo..(π / 2), (1 / max (cos θi) (cos θo) - 1) * (sin θi ^ 2 * cos θi)
      = (1 / cos θo - 1) * ∫ θi in θo..(π / 2), sin θi ^ 2 * cos θi := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le ho1.le] at hx
    have hcx : cos x ≤ cos θo :=
      cos_le_cos_of_nonneg_of_le_pi ho0 (by linarith [pi_pos, hx.2]) hx.1
    simp only [max_eq_right hcx]
  rw [e1, e2, integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_sin_sq, integral_sin_sq_cos, integral_sin_sq_cos]
  simp
  ring

/-- The EON single-scatter albedo is `ρ` times the closed-form directional albedo
`eonDirectionalAlbedo` for every view angle below grazing. -/
theorem eonSingleScatterAlbedo_eq (ρ σ θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π / 2) :
    eonSingleScatterAlbedo ρ σ θo = ρ * eonDirectionalAlbedo θo σ := by
  have hco : 0 < cos θo := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩
  unfold eonSingleScatterAlbedo
  have h1 : ∀ θi ∈ Set.uIcc (0:ℝ) (π / 2),
      (∫ φ in (0:ℝ)..(2 * π),
        eonSingleScatter ρ σ (cos θi * cos θo + sin θi * sin θo * cos φ) (cos θi) (cos θo)) *
        cos θi * sin θi
      = (2 * ρ * eonA σ) * (cos θi * sin θi)
        + (2 * ρ * eonA σ * σ * sin θo / π) *
          ((1 / max (cos θi) (cos θo) - 1) * (sin θi ^ 2 * cos θi)) := by
    intro θi hθ
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    rw [eon_inner ρ σ θi θo hθ.1 hθ.2 ho0 ho1]
    ring
  rw [integral_congr h1, integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by
        apply Continuous.intervalIntegrable
        apply Continuous.mul continuous_const
        apply Continuous.mul
        · exact (Continuous.div continuous_const (continuous_cos.max continuous_const)
            (fun x => ne_of_gt (lt_of_lt_of_le hco (le_max_right _ _)))).sub continuous_const
        · fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_sin_hemisphere, eon_polar_integral θo ho0 ho1]
  unfold eonDirectionalAlbedo eonG
  have : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- Polynomial form of `eonG θ cos θ sin θ` on `[0, π/2]`. -/
noncomputable def eonGCosSinPoly (t : ℝ) : ℝ :=
  t * sin t ^ 2 * cos t - sin t ^ 3 * cos t ^ 2 + (2 / 3) * sin t ^ 2 * (1 - sin t ^ 3)
    - (2 / 3) * sin t ^ 2 * cos t

theorem eonG_cos_sin_eq (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ π / 2) :
    eonG t * cos t * sin t = eonGCosSinPoly t := by
  have hs0 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hc0 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  have hsc : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
  unfold eonG eonGCosSinPoly
  rcases hc0.eq_or_lt with hc | hc
  · have hs : sin t = 1 := by rw [← hc] at hsc; nlinarith
    rw [← hc, hs]; simp
  · field_simp
    ring

/-- Antiderivative of `eonGCosSinPoly`. -/
noncomputable def eonGCosSinAnti (t : ℝ) : ℝ :=
  (t * sin t ^ 3 / 3 + cos t / 3 - cos t ^ 3 / 9) - (-cos t ^ 3 / 3 + cos t ^ 5 / 5)
    + (2 / 3) * ((t - sin t * cos t) / 2 - (-cos t + 2 * cos t ^ 3 / 3 - cos t ^ 5 / 5))
    - (2 / 3) * (sin t ^ 3 / 3)

theorem eonGCosSinAnti_deriv (t : ℝ) :
    HasDerivAt eonGCosSinAnti (eonGCosSinPoly t) t := by
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  have h := ((((hasDerivAt_id t).mul (hs.pow 3)).div_const 3).add (hc.div_const 3)).sub
      ((hc.pow 3).div_const 9)
  have h2 := (((hc.pow 3).neg.div_const 3).add ((hc.pow 5).div_const 5))
  have h3 := ((((hasDerivAt_id t).sub (hs.mul hc)).div_const 2).sub
      ((hc.neg.add ((hc.pow 3).const_mul 2 |>.div_const 3)).sub ((hc.pow 5).div_const 5)))
  have h4 := (hs.pow 3).div_const 3
  have := (((h.sub h2).add (h3.const_mul (2 / 3))).sub (h4.const_mul (2 / 3)))
  convert this using 1
  · funext x
    simp [eonGCosSinAnti]
  have hsc : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
  unfold eonGCosSinPoly
  simp
  linear_combination (-(cos t ^ 2 * sin t / 3 + 2 * sin t ^ 3 / 3 + sin t - 1 / 3)) * hsc

theorem integral_eonG_cos_sin :
    ∫ θ in (0:ℝ)..(π / 2), eonG θ * cos θ * sin θ = π / 3 - 14 / 15 := by
  have hle : (0:ℝ) ≤ π / 2 := by linarith [pi_pos]
  have e : ∫ θ in (0:ℝ)..(π / 2), eonG θ * cos θ * sin θ
      = ∫ θ in (0:ℝ)..(π / 2), eonGCosSinPoly θ := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    exact eonG_cos_sin_eq x hx.1 hx.2
  rw [e, integral_eq_sub_of_hasDerivAt (fun x _ => eonGCosSinAnti_deriv x)
    (by
      apply Continuous.intervalIntegrable
      unfold eonGCosSinPoly
      fun_prop)]
  simp [eonGCosSinAnti]
  ring

theorem eonG_cos_sin_integrable :
    IntervalIntegrable (fun θ => eonG θ * cos θ * sin θ) MeasureTheory.volume 0 (π / 2) := by
  have hle : (0:ℝ) ≤ π / 2 := by linarith [pi_pos]
  have hc : Continuous eonGCosSinPoly := by unfold eonGCosSinPoly; fun_prop
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
  have : MeasureTheory.IntegrableOn eonGCosSinPoly (Set.Icc 0 (π / 2)) :=
    hc.continuousOn.integrableOn_Icc
  refine this.congr_fun (fun x hx => ?_) measurableSet_Icc
  exact (eonG_cos_sin_eq x hx.1 hx.2).symm

/-- The cosine-weighted average of the EON directional albedo over the hemisphere is the
specification's `eonAverageAlbedo`: `2 ∫ E(θ) cos θ sin θ dθ = Ē`. -/
theorem eon_cosine_average (σ : ℝ) (hσ : 0 ≤ σ) :
    2 * ∫ θ in (0:ℝ)..(π / 2), eonDirectionalAlbedo θ σ * cos θ * sin θ
      = eonAverageAlbedo σ := by
  have h : ∀ θ : ℝ, eonDirectionalAlbedo θ σ * cos θ * sin θ
      = eonA σ * (cos θ * sin θ) + (eonA σ * σ / π) * (eonG θ * cos θ * sin θ) := by
    intro θ; unfold eonDirectionalAlbedo; ring
  simp_rw [h]
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (eonG_cos_sin_integrable.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_sin_hemisphere, integral_eonG_cos_sin]
  have hC := eonC1_pos
  have hden : 1 + eonC1 * σ ≠ 0 := by positivity
  have : π ≠ 0 := pi_ne_zero
  unfold eonAverageAlbedo eonA
  field_simp
  unfold eonC2
  field_simp
  ring

theorem eonDirectionalAlbedo_cos_sin_integrable (σ : ℝ) :
    IntervalIntegrable (fun θ => eonDirectionalAlbedo θ σ * cos θ * sin θ)
      MeasureTheory.volume 0 (π / 2) := by
  have h : (fun θ => eonDirectionalAlbedo θ σ * cos θ * sin θ)
      = fun θ => eonA σ * (cos θ * sin θ) + (eonA σ * σ / π) * (eonG θ * cos θ * sin θ) := by
    funext θ; unfold eonDirectionalAlbedo; ring
  rw [h]
  exact (by apply Continuous.intervalIntegrable; fun_prop :
      IntervalIntegrable (fun θ => eonA σ * (cos θ * sin θ)) MeasureTheory.volume 0 (π / 2)).add
    (eonG_cos_sin_integrable.const_mul _)

/-- Directional multiple-scatter albedo of the EON BRDF. -/
noncomputable def eonMultiScatterAlbedoIntegral (ρ σ θo : ℝ) : ℝ :=
  ∫ θi in (0:ℝ)..(π / 2),
    (∫ _φ in (0:ℝ)..(2 * π),
      eonMultiScatter ρ σ (eonDirectionalAlbedo θi σ) (eonDirectionalAlbedo θo σ)) *
    cos θi * sin θi

theorem eonAverageAlbedo_lt_one (σ : ℝ) (hσ : 0 < σ) : eonAverageAlbedo σ < 1 := by
  have h3 := pi_gt_three
  have h4 := pi_le_four
  have hC := eonC1_pos
  have hlt : eonC2 < eonC1 := by
    unfold eonC1 eonC2
    have : (1 / 2 - 2 / (3 * π)) - (2 / 3 - 28 / (15 * π)) = (6 / 5 - π / 6) / π := by
      have : π ≠ 0 := pi_ne_zero
      field_simp
      ring
    have : 0 < (6 / 5 - π / 6) / π := div_pos (by linarith) pi_pos
    linarith
  unfold eonAverageAlbedo
  rw [div_lt_one (by positivity)]
  nlinarith

theorem eonMultiScatterAlbedoIntegral_eq (ρ σ θo : ℝ) (hσ : 0 ≤ σ) :
    eonMultiScatterAlbedoIntegral ρ σ θo
      = eonMultiScatterAlbedo ρ σ * (1 - eonDirectionalAlbedo θo σ) := by
  unfold eonMultiScatterAlbedoIntegral
  rcases hσ.eq_or_lt with h0 | hpos
  · -- σ = 0: the average albedo is 1, the BRDF's denominator vanishes and E = 1
    subst h0
    have hE : ∀ θ, eonDirectionalAlbedo θ 0 = 1 := by
      intro θ; simp [eonDirectionalAlbedo, eonA]
    simp [eonMultiScatter, hE]
  · have hlt := eonAverageAlbedo_lt_one σ hpos
    have hne : 1 - eonAverageAlbedo σ ≠ 0 := by linarith
    have e : ∀ θi : ℝ,
        (∫ _φ in (0:ℝ)..(2 * π),
          eonMultiScatter ρ σ (eonDirectionalAlbedo θi σ) (eonDirectionalAlbedo θo σ)) *
          cos θi * sin θi
        = (2 * eonMultiScatterAlbedo ρ σ * (1 - eonDirectionalAlbedo θo σ)
            / (1 - eonAverageAlbedo σ)) *
          (cos θi * sin θi - eonDirectionalAlbedo θi σ * cos θi * sin θi) := by
      intro θi
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      unfold eonMultiScatter
      have : π ≠ 0 := pi_ne_zero
      field_simp
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul,
      integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (eonDirectionalAlbedo_cos_sin_integrable σ),
      integral_cos_mul_sin_hemisphere]
    have hav := eon_cosine_average σ hσ
    field_simp
    rw [hav]

/-- **EON energy conservation.** For every reflectance `ρ ∈ [0,1]`, roughness `σ ≥ 0` and view
angle below grazing, the hemispherical albedo of the full EON BRDF (single plus multiple
scattering, integrated against the cosine) is at most `ρ`, hence at most one. -/
theorem eon_albedo_le_rho (ρ σ θo : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 ≤ σ)
    (ho0 : 0 ≤ θo) (ho1 : θo < π / 2) :
    eonSingleScatterAlbedo ρ σ θo + eonMultiScatterAlbedoIntegral ρ σ θo ≤ ρ := by
  rw [eonSingleScatterAlbedo_eq ρ σ θo ho0 ho1, eonMultiScatterAlbedoIntegral_eq ρ σ θo hσ]
  exact eon_total_albedo_le ρ σ θo hρ0 hρ1 hσ ho0 ho1.le

theorem eon_albedo_le_one (ρ σ θo : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 ≤ σ)
    (ho0 : 0 ≤ θo) (ho1 : θo < π / 2) :
    eonSingleScatterAlbedo ρ σ θo + eonMultiScatterAlbedoIntegral ρ σ θo ≤ 1 :=
  (eon_albedo_le_rho ρ σ θo hρ0 hρ1 hσ ho0 ho1).trans hρ1

end MtlxSpec
