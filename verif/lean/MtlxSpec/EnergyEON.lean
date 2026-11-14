import MtlxSpec.Energy
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# EON directional albedo is at most one

SPEC: MaterialX.PBRSpec.md L2186-2238 (Energy-Preserving Oren-Nayar).
`eonDirectionalAlbedo θ σ = a (1 + σ G(θ)/π)` with `a = 1/(1 + C₁σ)`. It is at most one
exactly when `G(θ) ≤ π C₁ = π/2 - 2/3`. The bound is proved without calculus: with `s = sin θ`,
`c = cos θ` and `θ ≤ π/2 - c` (from `sin x ≤ x`), the inequality reduces to a polynomial one in `s`.
-/
namespace MtlxSpec
open Real

theorem eonG_le (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) : eonG θ ≤ π / 2 - 2 / 3 := by
  have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  have hsc : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  -- θ ≤ π/2 - cos θ, since cos θ = sin (π/2 - θ) ≤ π/2 - θ
  have hth : θ ≤ π / 2 - cos θ := by
    have := Real.sin_le (x := π / 2 - θ) (by linarith)
    rw [Real.sin_pi_div_two_sub] at this
    linarith
  have hpi : (3 : ℝ) < π := pi_gt_three
  unfold eonG
  set s := sin θ with hs
  set c := cos θ with hc
  rcases hc0.eq_or_lt with hc00 | hcpos
  · have : s = 1 := by
      have : s ^ 2 = 1 := by rw [← hc00] at hsc; nlinarith
      nlinarith
    rw [← hc00] at *
    simp [this]
    linarith
  · have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
    have hpos : 0 ≤ π / 2 - 2 / 3 := by linarith
    have key : s * (1 - s ^ 3) / c ≤ (3 / 2) * (π / 2 * (1 - s) + s * c + s ^ 2 * c - 2 / 3 * (1 - s)) := by
      rw [div_le_iff₀ hcpos]
      have e : (3 / 2) * (π / 2 * (1 - s) + s * c + s ^ 2 * c - 2 / 3 * (1 - s)) * c - s * (1 - s ^ 3)
          = (3 / 2) * (1 - s) * c * (π / 2 - 2 / 3) + (1 - s) * s * (1 / 2 + 2 * s + s ^ 2 / 2) := by
        have : c * c = 1 - s ^ 2 := by nlinarith
        linear_combination (3 / 2) * (s + s ^ 2) * this
      have h1 : 0 ≤ (3 / 2) * (1 - s) * c * (π / 2 - 2 / 3) := by
        have := sub_nonneg.mpr hs1
        positivity
      have h2 : 0 ≤ (1 - s) * s * (1 / 2 + 2 * s + s ^ 2 / 2) := by
        have := sub_nonneg.mpr hs1
        positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hth hs0]

theorem eonC1_pos : 0 < eonC1 := by
  have h := pi_gt_three
  unfold eonC1
  have : 2 / (3 * π) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

theorem eonC1_mul_pi : π * eonC1 = π / 2 - 2 / 3 := by
  unfold eonC1
  have : π ≠ 0 := pi_ne_zero
  field_simp

theorem eonC2_pos : 0 < eonC2 := by
  have h := pi_gt_three
  unfold eonC2
  have : 28 / (15 * π) < 2 / 3 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

theorem eonC2_le_C1 : eonC2 ≤ eonC1 := by
  have h := pi_le_four
  have h3 := pi_gt_three
  unfold eonC1 eonC2
  have e : (1 / 2 - 2 / (3 * π)) - (2 / 3 - 28 / (15 * π)) = (6 / 5 - π / 6 * 1) / π := by
    have : π ≠ 0 := pi_ne_zero
    field_simp
    ring
  have : 0 ≤ (6 / 5 - π / 6 * 1) / π := by
    apply div_nonneg _ pi_pos.le
    linarith
  linarith

/-- The EON single-scatter directional albedo (unit reflectance) never exceeds one. -/
theorem eonDirectionalAlbedo_le_one (θ σ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (hσ : 0 ≤ σ) :
    eonDirectionalAlbedo θ σ ≤ 1 := by
  have hG := eonG_le θ h0 h1
  have hC := eonC1_pos
  have hden : 0 < 1 + eonC1 * σ := by positivity
  unfold eonDirectionalAlbedo eonA
  have hpi := pi_pos
  have e : 1 / (1 + eonC1 * σ) + σ * (1 / (1 + eonC1 * σ)) / π * eonG θ
      = (1 + σ * eonG θ / π) / (1 + eonC1 * σ) := by
    field_simp
  rw [e, div_le_one hden]
  have : σ * eonG θ / π ≤ σ * eonC1 := by
    rw [div_le_iff₀ hpi]
    have := mul_le_mul_of_nonneg_left hG hσ
    have h2 := eonC1_mul_pi
    nlinarith
  linarith

theorem eonAverageAlbedo_pos (σ : ℝ) (hσ : 0 ≤ σ) : 0 < eonAverageAlbedo σ := by
  unfold eonAverageAlbedo
  have := eonC2_pos
  have := eonC1_pos
  positivity

theorem eonAverageAlbedo_le_one (σ : ℝ) (hσ : 0 ≤ σ) : eonAverageAlbedo σ ≤ 1 := by
  unfold eonAverageAlbedo
  have := eonC2_le_C1
  have := eonC1_pos
  rw [div_le_one (by positivity)]
  nlinarith

/-- EON's multiple-scatter albedo is at most the reflectance. -/
theorem eonMultiScatterAlbedo_le (ρ σ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 ≤ σ) :
    eonMultiScatterAlbedo ρ σ ≤ ρ := by
  have hp := eonAverageAlbedo_pos σ hσ
  have hl := eonAverageAlbedo_le_one σ hσ
  unfold eonMultiScatterAlbedo
  set e := eonAverageAlbedo σ
  have hden : 0 < 1 - ρ * (1 - e) := by
    rcases hρ0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith
  rw [div_le_iff₀ hden]
  nlinarith [mul_nonneg hρ0 (sub_nonneg.mpr hρ1)]

/-- Total EON albedo at one view direction, given the single-scatter albedo `ρE(θ)` and the
multiple-scatter albedo `M (1 - E(θ))`: it never exceeds the reflectance `ρ ≤ 1`. -/
theorem eon_total_albedo_le (ρ σ θ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 ≤ σ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    ρ * eonDirectionalAlbedo θ σ + eonMultiScatterAlbedo ρ σ * (1 - eonDirectionalAlbedo θ σ) ≤ ρ := by
  have hE := eonDirectionalAlbedo_le_one θ σ h0 h1 hσ
  have hM := eonMultiScatterAlbedo_le ρ σ hρ0 hρ1 hσ
  nlinarith [mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hE)]

end MtlxSpec
