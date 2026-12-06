import HairSpec.Attenuation

/-!
# Bounds for the hair Fresnel factor

The Fresnel term is reused from `MtlxSpec.Bsdf.dielectricFresnel`; this module
adds the nonnegativity and unit-bound facts needed to discharge the `F`
hypotheses of the hair energy theorem.  No `MtlxSpec` source is modified.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MtlxSpec

/-- The Fresnel reflectance is nonnegative for a nonnegative cosine. -/
theorem hairFresnel_nonneg (eta cosThetaO cosGammaO : ℝ)
    (_hCos : 0 ≤ cosThetaO * cosGammaO) :
    0 ≤ hairFresnel eta cosThetaO cosGammaO := by
  unfold hairFresnel dielectricFresnel
  split_ifs with _
  · norm_num
  · positivity

/-- At total internal reflection the factor is exactly one. -/
theorem hairFresnel_tir_unit (eta cosThetaO cosGammaO : ℝ)
    (h : eta ^ 2 + (cosThetaO * cosGammaO) ^ 2 < 1) :
    hairFresnel eta cosThetaO cosGammaO = 1 :=
  hairFresnel_totalInternalReflection eta cosThetaO cosGammaO h

/-- Fresnel reflectance never exceeds one for a physical hair IOR and a
nonnegative incidence cosine. -/
theorem hairFresnel_le_one (eta cosThetaO cosGammaO : ℝ)
    (hEta : 1 ≤ eta) (hCos : 0 ≤ cosThetaO * cosGammaO) :
    hairFresnel eta cosThetaO cosGammaO ≤ 1 := by
  unfold hairFresnel dielectricFresnel
  split_ifs with hTir
  · norm_num
  · let c := cosThetaO * cosGammaO
    let g := sqrt (eta ^ 2 + c ^ 2 - 1)
    have hg0 : 0 ≤ g := sqrt_nonneg _
    have hgSq : g ^ 2 = eta ^ 2 + c ^ 2 - 1 := by
      dsimp [g]
      rw [sq_sqrt]
      nlinarith
    have hprod : (g - c) * (g + c) = eta ^ 2 - 1 := by
      nlinarith [hgSq]
    have hsumNonneg : 0 ≤ g + c := by linarith
    change (1 / 2) * ((g - c) ^ 2 / (g + c) ^ 2) *
        (1 + (c * (g + c) - 1) ^ 2 / (c * (g - c) + 1) ^ 2) ≤ 1
    by_cases hsumZero : g + c = 0
    · simp [hsumZero]
    · have hsumPos : 0 < g + c := lt_of_le_of_ne hsumNonneg (Ne.symm hsumZero)
      have hgec : 0 ≤ g - c := by
        have hp : 0 ≤ (g + c) * (g - c) := by
          rw [mul_comm, hprod]
          nlinarith [hEta]
        exact nonneg_of_mul_nonneg_right hp hsumPos
      by_cases hcZero : c = 0
      · have hgNe : g ≠ 0 := by nlinarith
        rw [hcZero]
        field_simp [hgNe]
        ring_nf
        exact le_rfl
      · have hcPos : 0 < c := lt_of_le_of_ne hCos (Ne.symm hcZero)
        have hden : c * (g - c) + 1 ≠ 0 := by positivity
        have hk : 0 ≤ eta ^ 2 - 1 := by nlinarith [hEta]
        have hinner : 0 ≤ c ^ 4 - 2 * c ^ 3 * g + c ^ 2 * g ^ 2 -
            3 * c ^ 2 + 2 * c * g + g ^ 2 + 2 := by
          have h1 : 0 ≤ c ^ 2 * (g - c) ^ 2 := by positivity
          have h2 : 0 ≤ 2 * c * (g - c) := by positivity
          have h3 : 0 ≤ g ^ 2 - c ^ 2 := by nlinarith [hgSq, hk]
          nlinarith
        have hprodNonneg : 0 ≤ 4 * c * g *
            (c ^ 4 - 2 * c ^ 3 * g + c ^ 2 * g ^ 2 - 3 * c ^ 2 + 2 * c * g + g ^ 2 + 2) := by
          positivity
        field_simp [hsumZero, hden]
        ring_nf
        nlinarith [hprodNonneg]

end HairSpec
