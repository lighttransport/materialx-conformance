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

end MtlxSpec
