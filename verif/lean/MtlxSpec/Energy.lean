import MtlxSpec.Bsdf
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hemispherical energy of isotropic lobes

SPEC: MaterialX.PBRSpec.md L1111-1165
Directional albedo of a rotationally symmetric BRDF `f(theta_o)` toward a fixed
incident direction is `∫₀^{2π} ∫₀^{π/2} f(θ) cos θ sin θ dθ dφ`.
This module proves it exactly for the constant (Lambertian) lobe, which is the
diffuse building block of the OpenPBR/standard-surface graphs, and bounds
the energy of any constant-BRDF mix/layer composition built from it.
-/
namespace MtlxSpec
open Real intervalIntegral

/-- Cosine-weighted hemispherical integral of an isotropic response. -/
noncomputable def hemisphericalAlbedo (f : ℝ → ℝ) : ℝ :=
  ∫ _φ in (0:ℝ)..(2 * π), ∫ θ in (0:ℝ)..(π / 2), f θ * cos θ * sin θ

theorem integral_cos_mul_sin_hemisphere :
    ∫ θ in (0:ℝ)..(π / 2), cos θ * sin θ = 1 / 2 := by
  have h : ∀ θ : ℝ, cos θ * sin θ = sin θ * cos θ := fun θ => mul_comm _ _
  simp_rw [h]
  rw [integral_sin_mul_cos₁]
  simp

/-- Lambert: constant BRDF `ρ/π` has directional albedo exactly `ρ`. -/
theorem lambert_hemispherical_albedo (rho : ℝ) :
    hemisphericalAlbedo (fun _ => rho / π) = rho := by
  unfold hemisphericalAlbedo
  beta_reduce
  have key : ∫ θ in (0:ℝ)..(π / 2), rho / π * cos θ * sin θ = rho / π * (1 / 2) := by
    have : ∀ θ : ℝ, rho / π * cos θ * sin θ = rho / π * (cos θ * sin θ) := fun θ => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_sin_hemisphere]
  rw [key]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  field_simp

/-- A Lambertian lobe with albedo in [0,1] reflects at most all incident energy. -/
theorem lambert_energy_le_one (rho : ℝ) (h : rho ≤ 1) :
    hemisphericalAlbedo (fun _ => rho / π) ≤ 1 := by
  rw [lambert_hemispherical_albedo]; exact h

/-- Energy is linear in the response: a convex mix of constant lobes with
albedos ρ₁, ρ₂ at weight `w` has albedo `(1-w) ρ₁ + w ρ₂`. -/
theorem lambert_mix_albedo (r₁ r₂ w : ℝ) :
    hemisphericalAlbedo (fun _ => ((1 - w) * r₁ + w * r₂) / π) = (1 - w) * r₁ + w * r₂ :=
  lambert_hemispherical_albedo _

/-- Projected-area normalisation of the isotropic GGX distribution:
`∫_{H²} D(h) (n·h) dω_h = 1`. In the N·H form of `lightRtGgxD`, with `μ = cos θ`:
`2π ∫₀¹ D(μ) μ dμ = 1` for every positive `alpha`. -/
theorem lightRtGgxD_normalized (alpha : ℝ) (hα : 0 < alpha) :
    ∫ _φ in (0:ℝ)..(2 * π), ∫ μ in (0:ℝ)..1, lightRtGgxD alpha μ * μ = 1 := by
  have hα2 : 0 < alpha ^ 2 := pow_pos hα 2
  set a : ℝ := alpha ^ 2 - 1 with ha
  have hden : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → 0 < a * μ ^ 2 + 1 := by
    intro μ h0 h1
    rw [ha]
    nlinarith [mul_nonneg h0 h0, mul_nonneg (sub_nonneg.mpr h1) h0, sq_nonneg μ,
      mul_pos hα2 hα2]
  -- the integrand, as a smooth function on [0,1]
  let g : ℝ → ℝ := fun μ => alpha ^ 2 / π * (μ / (a * μ ^ 2 + 1) ^ 2)
  let F : ℝ → ℝ := fun μ => alpha ^ 2 / π * (μ ^ 2 / (2 * (a * μ ^ 2 + 1)))
  have hpt : ∀ μ ∈ Set.uIcc (0:ℝ) 1, lightRtGgxD alpha μ * μ = g μ := by
    intro μ hμ
    rw [Set.uIcc_of_le zero_le_one] at hμ
    by_cases h0 : μ ≤ 0
    · have : μ = 0 := le_antisymm h0 hμ.1
      subst this
      simp [lightRtGgxD, g]
    · push_neg at h0
      simp only [lightRtGgxD, not_le.mpr h0, if_false, g]
      have : μ ^ 2 * (alpha ^ 2 - 1) + 1 = a * μ ^ 2 + 1 := by rw [ha]; ring
      rw [this]
      field_simp
  have hderiv : ∀ μ ∈ Set.uIcc (0:ℝ) 1, HasDerivAt F (g μ) μ := by
    intro μ hμ
    rw [Set.uIcc_of_le zero_le_one] at hμ
    have hd := hden μ hμ.1 hμ.2
    have h1 : HasDerivAt (fun x : ℝ => a * x ^ 2 + 1) (a * (2 * μ)) μ := by
      simpa using ((hasDerivAt_pow 2 μ).const_mul a).add_const 1
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * μ) μ := by simpa using hasDerivAt_pow 2 μ
    have h3 : HasDerivAt (fun x : ℝ => 2 * (a * x ^ 2 + 1)) (2 * (a * (2 * μ))) μ := h1.const_mul 2
    have h4 := h2.div h3 (by positivity)
    have h5 := h4.const_mul (alpha ^ 2 / π)
    convert h5 using 1
    simp only [g]
    field_simp
    ring
  have hint : IntervalIntegrable g MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro μ hμ
    rw [Set.uIcc_of_le zero_le_one] at hμ
    have hd := hden μ hμ.1 hμ.2
    apply ContinuousAt.continuousWithinAt
    simp only [g]
    fun_prop (disch := positivity)
  have hinner : ∫ μ in (0:ℝ)..1, lightRtGgxD alpha μ * μ = 1 / (2 * π) := by
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    have h1 : a * 1 ^ 2 + 1 = alpha ^ 2 := by rw [ha]; ring
    simp only [one_pow, mul_zero, zero_pow two_ne_zero, zero_div, mul_one] at *
    rw [show a + 1 = alpha ^ 2 by rw [ha]; ring]
    field_simp
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  field_simp

/-! ### Normal-incidence albedo of the GGX specular lobe -/

/-- Smith height-correlated visibility is a ratio in `[0, 1]`. -/
theorem lightRtGgxSmithG2_bounds (alpha nDotV nDotL : ℝ) (hV : 0 ≤ nDotV) (hV1 : nDotV ≤ 1)
    (hL : 0 ≤ nDotL) (hL1 : nDotL ≤ 1) :
    0 ≤ lightRtGgxSmithG2 alpha nDotV nDotL ∧ lightRtGgxSmithG2 alpha nDotV nDotL ≤ 1 := by
  unfold lightRtGgxSmithG2
  by_cases h : nDotV ≤ 0 ∨ nDotL ≤ 0
  · simp [h]
  · push_neg at h
    obtain ⟨hv, hl⟩ := h
    have hα2 : 0 ≤ alpha ^ 2 := sq_nonneg _
    set lv := Real.sqrt (alpha ^ 2 + (1 - alpha ^ 2) * nDotV ^ 2) with hlv
    set ll := Real.sqrt (alpha ^ 2 + (1 - alpha ^ 2) * nDotL ^ 2) with hll
    have hlv' : nDotV ≤ lv := by
      apply Real.le_sqrt_of_sq_le; nlinarith [mul_nonneg hα2 (sub_nonneg.mpr (show nDotV ^ 2 ≤ 1 by nlinarith))]
    have hll' : nDotL ≤ ll := by
      apply Real.le_sqrt_of_sq_le; nlinarith [mul_nonneg hα2 (sub_nonneg.mpr (show nDotL ^ 2 ≤ 1 by nlinarith))]
    have hden : 0 < nDotV * ll + nDotL * lv := by nlinarith [mul_pos hv hl]
    have hnot : ¬ (nDotV ≤ 0 ∨ nDotL ≤ 0) := by push_neg; exact ⟨hv, hl⟩
    rw [if_neg hnot]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hden]
    nlinarith [mul_le_mul_of_nonneg_left hll' hv.le, mul_le_mul_of_nonneg_left hlv' hl.le]

theorem lightRtSchlick_bounds (f0 f90 c : ℝ) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h90 : 0 ≤ f90) (h90' : f90 ≤ 1) :
    0 ≤ lightRtSchlick f0 f90 c ∧ lightRtSchlick f0 f90 c ≤ 1 := by
  unfold lightRtSchlick
  set m := max 0 (min 1 (1 - c)) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm1 : m ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h5 : 0 ≤ m ^ 5 := pow_nonneg hm0 5
  have h51 : m ^ 5 ≤ 1 := pow_le_one₀ hm0 hm1
  constructor <;> nlinarith

theorem lightRtGgxD_nonneg (alpha nDotH : ℝ) : 0 ≤ lightRtGgxD alpha nDotH := by
  unfold lightRtGgxD
  by_cases h : nDotH ≤ 0
  · simp [h]
  · simp only [h, if_false]; positivity

/-- Smooth form of `D(μ) μ` on `[0, 1]`. -/
theorem lightRtGgxD_mul_smooth (alpha : ℝ) (hα : 0 < alpha) (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    lightRtGgxD alpha μ * μ = alpha ^ 2 / π * (μ / ((alpha ^ 2 - 1) * μ ^ 2 + 1) ^ 2) := by
  have hα2 : 0 < alpha ^ 2 := pow_pos hα 2
  have hd : 0 < (alpha ^ 2 - 1) * μ ^ 2 + 1 := by
    nlinarith [mul_nonneg h0 h0, mul_nonneg (sub_nonneg.mpr h1) h0, sq_nonneg μ, mul_pos hα2 hα2]
  by_cases hz : μ ≤ 0
  · have : μ = 0 := le_antisymm hz h0
    subst this; simp [lightRtGgxD]
  · push_neg at hz
    simp only [lightRtGgxD, not_le.mpr hz, if_false]
    have : μ ^ 2 * (alpha ^ 2 - 1) + 1 = (alpha ^ 2 - 1) * μ ^ 2 + 1 := by ring
    rw [this]
    field_simp

/-- Antiderivative profile: `Φ(μ) = α²/π · μ² / (2(aμ²+1))`, `a = α² - 1`. -/
noncomputable def ggxPhi (alpha μ : ℝ) : ℝ :=
  alpha ^ 2 / π * (μ ^ 2 / (2 * ((alpha ^ 2 - 1) * μ ^ 2 + 1)))

theorem ggxPhi_one (alpha : ℝ) (hα : 0 < alpha) : ggxPhi alpha 1 = 1 / (2 * π) := by
  have hα2 : alpha ^ 2 ≠ 0 := (pow_pos hα 2).ne'
  unfold ggxPhi
  have : (alpha ^ 2 - 1) * 1 ^ 2 + 1 = alpha ^ 2 := by ring
  rw [this]; field_simp

theorem ggxPhi_nonneg (alpha : ℝ) (hα : 0 < alpha) (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    0 ≤ ggxPhi alpha μ := by
  have hα2 : 0 < alpha ^ 2 := pow_pos hα 2
  have hd : 0 < (alpha ^ 2 - 1) * μ ^ 2 + 1 := by
    nlinarith [mul_nonneg h0 h0, mul_nonneg (sub_nonneg.mpr h1) h0, sq_nonneg μ, mul_pos hα2 hα2]
  unfold ggxPhi; positivity

theorem lightRtGgxD_of_pos (alpha μ : ℝ) (h : 0 < μ) :
    lightRtGgxD alpha μ = alpha ^ 2 / (π * (μ ^ 2 * (alpha ^ 2 - 1) + 1) ^ 2) := by
  simp [lightRtGgxD, not_le.mpr h]

/-- Bound integrand: `D(cos(θ/2)) sin θ / 4`, the GGX normalization integrand after the
half-angle substitution `θ_h = θ_i / 2` for normal incidence. -/
noncomputable def ggxNormalBound (alpha θ : ℝ) : ℝ :=
  lightRtGgxD alpha (Real.cos (θ / 2)) * Real.sin θ / 4

theorem ggxNormalBound_integral (alpha : ℝ) (hα : 0 < alpha) :
    ∫ θ in (0:ℝ)..(π / 2), ggxNormalBound alpha θ ≤ 1 / (2 * π) := by
  have hα2 : 0 < alpha ^ 2 := pow_pos hα 2
  set a : ℝ := alpha ^ 2 - 1 with ha
  have hden : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → 0 < a * μ ^ 2 + 1 := by
    intro μ h0 h1
    rw [ha]; nlinarith [mul_nonneg h0 h0, mul_nonneg (sub_nonneg.mpr h1) h0, sq_nonneg μ, mul_pos hα2 hα2]
  have hcos : ∀ θ ∈ Set.uIcc (0:ℝ) (π / 2), 0 < Real.cos (θ / 2) ∧ Real.cos (θ / 2) ≤ 1 := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity)] at hθ
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩,
      Real.cos_le_one _⟩
  let U : ℝ → ℝ := fun θ => alpha ^ 2 / π * (Real.sin θ / 4 / (a * Real.cos (θ / 2) ^ 2 + 1) ^ 2)
  let H : ℝ → ℝ := fun θ => -ggxPhi alpha (Real.cos (θ / 2))
  have hpt : ∀ θ ∈ Set.uIcc (0:ℝ) (π / 2), ggxNormalBound alpha θ = U θ := by
    intro θ hθ
    obtain ⟨hc, hc1⟩ := hcos θ hθ
    have hd := hden _ hc.le hc1
    simp only [ggxNormalBound, U, lightRtGgxD_of_pos alpha _ hc]
    have : Real.cos (θ / 2) ^ 2 * (alpha ^ 2 - 1) + 1 = a * Real.cos (θ / 2) ^ 2 + 1 := by rw [ha]; ring
    rw [this]; field_simp
  have hderiv : ∀ θ ∈ Set.uIcc (0:ℝ) (π / 2), HasDerivAt H (U θ) θ := by
    intro θ hθ
    obtain ⟨hc, hc1⟩ := hcos θ hθ
    have hd := hden _ hc.le hc1
    have h1 : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-Real.sin (θ / 2) / 2) θ := by
      have := ((hasDerivAt_id θ).div_const 2).cos
      simp only [id_eq] at this
      convert this using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * Real.cos (θ / 2)) (Real.cos (θ / 2)) := by
      simpa using hasDerivAt_pow 2 (Real.cos (θ / 2))
    have h3 : HasDerivAt (fun x : ℝ => 2 * (a * x ^ 2 + 1)) (2 * (a * (2 * Real.cos (θ / 2))))
        (Real.cos (θ / 2)) := (((h2.const_mul a).add_const 1).const_mul 2)
    have h4 := (h2.div h3 (by positivity)).const_mul (alpha ^ 2 / π)
    have h5 := (h4.comp θ h1).neg
    convert h5 using 1
    · funext x; simp [H, ggxPhi, ha]
    · simp only [U]
      have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        rw [show θ = 2 * (θ / 2) by ring]; simp [Real.sin_two_mul]
      rw [hs]
      field_simp
      ring
  have hint : IntervalIntegrable U MeasureTheory.volume 0 (π / 2) := by
    apply ContinuousOn.intervalIntegrable
    intro θ hθ
    obtain ⟨hc, hc1⟩ := hcos θ hθ
    have hd := hden _ hc.le hc1
    apply ContinuousAt.continuousWithinAt
    simp only [U]
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [H]
  have h0 : Real.cos (0 / 2) = 1 := by simp
  have hq : Real.cos (π / 2 / 2) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨(Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).le, Real.cos_le_one _⟩
  rw [h0, ggxPhi_one alpha hα]
  have := ggxPhi_nonneg alpha hα _ hq.1 hq.2
  linarith

theorem ggxNormalBound_integrable (alpha : ℝ) (hα : 0 < alpha) :
    IntervalIntegrable (ggxNormalBound alpha) MeasureTheory.volume 0 (π / 2) := by
  have hα2 : 0 < alpha ^ 2 := pow_pos hα 2
  set a : ℝ := alpha ^ 2 - 1 with ha
  have hden : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → 0 < a * μ ^ 2 + 1 := by
    intro μ h0 h1
    rw [ha]; nlinarith [mul_nonneg h0 h0, mul_nonneg (sub_nonneg.mpr h1) h0, sq_nonneg μ, mul_pos hα2 hα2]
  have hcos : ∀ θ ∈ Set.uIcc (0:ℝ) (π / 2), 0 < Real.cos (θ / 2) ∧ Real.cos (θ / 2) ≤ 1 := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity)] at hθ
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩,
      Real.cos_le_one _⟩
  let U : ℝ → ℝ := fun θ => alpha ^ 2 / π * (Real.sin θ / 4 / (a * Real.cos (θ / 2) ^ 2 + 1) ^ 2)
  have hpt : ∀ θ ∈ Set.uIcc (0:ℝ) (π / 2), U θ = ggxNormalBound alpha θ := by
    intro θ hθ
    obtain ⟨hc, hc1⟩ := hcos θ hθ
    have hd := hden _ hc.le hc1
    simp only [ggxNormalBound, U, lightRtGgxD_of_pos alpha _ hc]
    have : Real.cos (θ / 2) ^ 2 * (alpha ^ 2 - 1) + 1 = a * Real.cos (θ / 2) ^ 2 + 1 := by rw [ha]; ring
    rw [this]; field_simp
  have hUc : ContinuousOn U (Set.uIcc 0 (π / 2)) := by
    intro θ hθ
    obtain ⟨hc, hc1⟩ := hcos θ hθ
    have hd := hden _ hc.le hc1
    apply ContinuousAt.continuousWithinAt
    simp only [U]
    fun_prop (disch := positivity)
  exact (hUc.congr (fun θ hθ => (hpt θ hθ).symm)).intervalIntegrable

/-- Directional albedo of LightRT's isotropic GGX specular lobe at normal incidence
(`n·v = 1`): `∫_{H²} f (n·l) dω_l` with the half vector at `θ_h = θ_l / 2`. For `f0, f90 ∈ [0, 1]`
the lobe reflects at most all incident energy. The general-direction bound additionally needs the
Smith `G1` visible-normal identity and is not proved here. -/
theorem lightRtGgxSpecular_albedo_normal_le_one (alpha f0 f90 : ℝ) (hα : 0 < alpha)
    (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h90 : 0 ≤ f90) (h90' : f90 ≤ 1) :
    2 * π * ∫ θ in (0:ℝ)..(π / 2),
      lightRtGgxSpecular alpha (Real.cos (θ / 2)) 1 (Real.cos θ) (Real.cos (θ / 2)) f0 f90 *
        Real.cos θ * Real.sin θ ≤ 1 := by
  set L : ℝ → ℝ := fun θ => lightRtGgxSpecular alpha (Real.cos (θ / 2)) 1 (Real.cos θ)
    (Real.cos (θ / 2)) f0 f90 * Real.cos θ * Real.sin θ with hL
  have hpt : ∀ θ ∈ Set.Icc (0:ℝ) (π / 2), L θ ≤ ggxNormalBound alpha θ := by
    intro θ hθ
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one _
    have hD := lightRtGgxD_nonneg alpha (Real.cos (θ / 2))
    have hU : 0 ≤ ggxNormalBound alpha θ := by unfold ggxNormalBound; positivity
    simp only [hL]
    by_cases hz : Real.cos θ ≤ 0
    · have : lightRtGgxSpecular alpha (Real.cos (θ / 2)) 1 (Real.cos θ) (Real.cos (θ / 2)) f0 f90 = 0 := by
        simp [lightRtGgxSpecular, hz]
      rw [this]; simpa using hU
    · push_neg at hz
      obtain ⟨hF0, hF1⟩ := lightRtSchlick_bounds f0 f90 (Real.cos (θ / 2)) h0 h0' h90 h90'
      obtain ⟨hG0, hG1⟩ := lightRtGgxSmithG2_bounds alpha 1 (Real.cos θ) zero_le_one le_rfl hcos0 hcos1
      have hnot : ¬ ((1:ℝ) ≤ 0 ∨ Real.cos θ ≤ 0) := by push_neg; exact ⟨one_pos, hz⟩
      simp only [lightRtGgxSpecular, if_neg hnot]
      have hexpr : lightRtSchlick f0 f90 (Real.cos (θ / 2)) * lightRtGgxD alpha (Real.cos (θ / 2)) *
          lightRtGgxSmithG2 alpha 1 (Real.cos θ) / (4 * 1 * Real.cos θ) * Real.cos θ * Real.sin θ =
          (lightRtSchlick f0 f90 (Real.cos (θ / 2)) * lightRtGgxSmithG2 alpha 1 (Real.cos θ)) *
            (lightRtGgxD alpha (Real.cos (θ / 2)) * Real.sin θ / 4) := by
        field_simp
      rw [hexpr]
      unfold ggxNormalBound
      have hb : 0 ≤ lightRtGgxD alpha (Real.cos (θ / 2)) * Real.sin θ / 4 := by positivity
      have hprod : lightRtSchlick f0 f90 (Real.cos (θ / 2)) * lightRtGgxSmithG2 alpha 1 (Real.cos θ) ≤ 1 :=
        by nlinarith [mul_nonneg hF0 hG0]
      calc _ ≤ 1 * (lightRtGgxD alpha (Real.cos (θ / 2)) * Real.sin θ / 4) :=
            mul_le_mul_of_nonneg_right hprod hb
        _ = _ := by ring
  have hI := ggxNormalBound_integral alpha hα
  by_cases hint : IntervalIntegrable L MeasureTheory.volume 0 (π / 2)
  · by_cases hint2 : IntervalIntegrable (ggxNormalBound alpha) MeasureTheory.volume 0 (π / 2)
    · have hmono : ∫ θ in (0:ℝ)..(π / 2), L θ ≤ ∫ θ in (0:ℝ)..(π / 2), ggxNormalBound alpha θ :=
        intervalIntegral.integral_mono_on (by positivity) hint hint2 hpt
      have h2pi : 0 < 2 * π := by positivity
      calc 2 * π * ∫ θ in (0:ℝ)..(π / 2), L θ ≤ 2 * π * (1 / (2 * π)) :=
            mul_le_mul_of_nonneg_left (hmono.trans hI) h2pi.le
        _ = 1 := by field_simp
    · exact absurd (ggxNormalBound_integrable alpha hα) hint2
  · rw [intervalIntegral.integral_undef hint]; simp

/-- Smith `G1` of the outgoing direction in LightRT's form: `2 n·v / (n·v + sqrt(α² + (1-α²)(n·v)²))`. -/
noncomputable def lightRtGgxSmithG1 (alpha nDotV : ℝ) : ℝ :=
  if nDotV ≤ 0 then 0 else
    2 * nDotV / (nDotV + Real.sqrt (alpha ^ 2 + (1 - alpha ^ 2) * nDotV ^ 2))

/-- The height-correlated visibility never exceeds the separable one-sided `G1` of either
direction. With `G2 ≤ G1(wo)` the general-direction albedo reduces to the visible-normal
normalisation `∫ D(h) G1(wo) (wo·h)⁺ dω_h = cos θo`, whose proof additionally needs the reflection
Jacobian `dω_i = 4 (wo·h) dω_h` and the Smith `Λ` integral; neither is proved here. -/
theorem lightRtGgxSmithG2_le_G1 (alpha nDotV nDotL : ℝ) (hV : 0 < nDotV) (hV1 : nDotV ≤ 1)
    (hL : 0 < nDotL) (hL1 : nDotL ≤ 1) :
    lightRtGgxSmithG2 alpha nDotV nDotL ≤ lightRtGgxSmithG1 alpha nDotV := by
  have hα2 : 0 ≤ alpha ^ 2 := sq_nonneg _
  have hnl : ¬ (nDotV ≤ 0 ∨ nDotL ≤ 0) := by push_neg; exact ⟨hV, hL⟩
  have hnv : ¬ nDotV ≤ 0 := not_le.mpr hV
  unfold lightRtGgxSmithG2 lightRtGgxSmithG1
  rw [if_neg hnl, if_neg hnv]
  set lv := Real.sqrt (alpha ^ 2 + (1 - alpha ^ 2) * nDotV ^ 2) with hlv
  set ll := Real.sqrt (alpha ^ 2 + (1 - alpha ^ 2) * nDotL ^ 2) with hll
  have hlv' : nDotV ≤ lv := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hα2 (sub_nonneg.mpr (show nDotV ^ 2 ≤ 1 by nlinarith))]
  have hll' : nDotL ≤ ll := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hα2 (sub_nonneg.mpr (show nDotL ^ 2 ≤ 1 by nlinarith))]
  have hd1 : 0 < nDotV * ll + nDotL * lv := by nlinarith [mul_pos hV hL]
  have hd2 : 0 < nDotV + lv := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith [mul_le_mul_of_nonneg_left hll' hV.le, mul_pos hV hV]

end MtlxSpec
