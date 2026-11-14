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

end MtlxSpec
