import HairSpec.Basic

/-!
# Artist-facing roughness conversion (`chiang_hair_roughness`)

SPEC: PBRSpec L1292-1328.  The fits and per-lobe scales match the shipped GLSL
reference and Blender/Cycles defaults (`scale_TT = 0.5`, `scale_TRT = 2`).
No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Chiang's longitudinal variance fit. -/
noncomputable def hairVarianceFit (longitudinal : ℝ) : ℝ :=
  ((726 : ℝ) / 1000 * longitudinal +
    (812 : ℝ) / 1000 * longitudinal ^ 2 +
    (37 : ℝ) / 10 * longitudinal ^ 20) ^ 2

/-- Chiang's azimuthal logistic scale fit. -/
noncomputable def hairAzimuthScaleFit (azimuthal : ℝ) : ℝ :=
  (265 : ℝ) / 1000 * azimuthal +
    (1194 : ℝ) / 1000 * azimuthal ^ 2 +
    (5372 : ℝ) / 1000 * azimuthal ^ 22

/-- Per-lobe longitudinal variance: the author scale is squared. -/
def hairLobeVariance (v scale : ℝ) : ℝ := scale ^ 2 * v

theorem hairVarianceFit_zero : hairVarianceFit 0 = 0 := by
  unfold hairVarianceFit
  norm_num

theorem hairAzimuthScaleFit_zero : hairAzimuthScaleFit 0 = 0 := by
  unfold hairAzimuthScaleFit
  norm_num

theorem hairVarianceFit_one : hairVarianceFit 1 = ((5238 : ℝ) / 1000) ^ 2 := by
  unfold hairVarianceFit
  norm_num

theorem hairAzimuthScaleFit_one : hairAzimuthScaleFit 1 = (6831 : ℝ) / 1000 := by
  unfold hairAzimuthScaleFit
  norm_num

theorem hairVarianceFit_nonneg (longitudinal : ℝ) : 0 ≤ hairVarianceFit longitudinal := by
  unfold hairVarianceFit
  exact sq_nonneg _

theorem hairAzimuthScaleFit_nonneg (azimuthal : ℝ) (ha : 0 ≤ azimuthal) :
    0 ≤ hairAzimuthScaleFit azimuthal := by
  unfold hairAzimuthScaleFit
  positivity

/-- The polynomial inside the variance fit is monotone on nonnegative inputs. -/
theorem hairVarianceBase_mono {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : l₁ ≤ l₂) :
    (726 : ℝ) / 1000 * l₁ + (812 : ℝ) / 1000 * l₁ ^ 2 +
        (37 : ℝ) / 10 * l₁ ^ 20 ≤
      (726 : ℝ) / 1000 * l₂ + (812 : ℝ) / 1000 * l₂ ^ 2 +
        (37 : ℝ) / 10 * l₂ ^ 20 := by
  have hl₂nonneg : 0 ≤ l₂ := le_trans hl₁ hl₂
  have h1 : (726 : ℝ) / 1000 * l₁ ≤ (726 : ℝ) / 1000 * l₂ := by
    exact mul_le_mul_of_nonneg_left hl₂ (by norm_num)
  have h2 : (812 : ℝ) / 1000 * l₁ ^ 2 ≤ (812 : ℝ) / 1000 * l₂ ^ 2 := by
    apply mul_le_mul_of_nonneg_left
    · exact pow_le_pow_left₀ hl₁ hl₂ 2
    · norm_num
  have h20 : (37 : ℝ) / 10 * l₁ ^ 20 ≤ (37 : ℝ) / 10 * l₂ ^ 20 := by
    apply mul_le_mul_of_nonneg_left
    · exact pow_le_pow_left₀ hl₁ hl₂ 20
    · norm_num
  linarith

theorem hairVarianceFit_mono {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : l₁ ≤ l₂) :
    hairVarianceFit l₁ ≤ hairVarianceFit l₂ := by
  unfold hairVarianceFit
  apply sq_le_sq.mpr
  have hb := hairVarianceBase_mono hl₁ hl₂
  have hb₁nonneg : 0 ≤ (726 : ℝ) / 1000 * l₁ + (812 : ℝ) / 1000 * l₁ ^ 2 +
      (37 : ℝ) / 10 * l₁ ^ 20 := by positivity
  have hb₂nonneg : 0 ≤ (726 : ℝ) / 1000 * l₂ + (812 : ℝ) / 1000 * l₂ ^ 2 +
      (37 : ℝ) / 10 * l₂ ^ 20 := le_trans hb₁nonneg hb
  rw [abs_of_nonneg hb₁nonneg, abs_of_nonneg hb₂nonneg]
  exact hb

theorem hairVarianceFit_bounds (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    hairVarianceFit l ≤ ((5238 : ℝ) / 1000) ^ 2 := by
  rw [← hairVarianceFit_one]
  exact hairVarianceFit_mono hl0 hl1

theorem hairAzimuthScaleFit_mono {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : a₁ ≤ a₂) :
    hairAzimuthScaleFit a₁ ≤ hairAzimuthScaleFit a₂ := by
  unfold hairAzimuthScaleFit
  have ha₂nonneg : 0 ≤ a₂ := le_trans ha₁ ha₂
  have h1 : (265 : ℝ) / 1000 * a₁ ≤ (265 : ℝ) / 1000 * a₂ := by
    exact mul_le_mul_of_nonneg_left ha₂ (by norm_num)
  have h2 : (1194 : ℝ) / 1000 * a₁ ^ 2 ≤ (1194 : ℝ) / 1000 * a₂ ^ 2 := by
    apply mul_le_mul_of_nonneg_left
    · exact pow_le_pow_left₀ ha₁ ha₂ 2
    · norm_num
  have h22 : (5372 : ℝ) / 1000 * a₁ ^ 22 ≤ (5372 : ℝ) / 1000 * a₂ ^ 22 := by
    apply mul_le_mul_of_nonneg_left
    · exact pow_le_pow_left₀ ha₁ ha₂ 22
    · norm_num
  linarith

theorem hairAzimuthScaleFit_bounds (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    hairAzimuthScaleFit a ≤ (6831 : ℝ) / 1000 := by
  rw [← hairAzimuthScaleFit_one]
  exact hairAzimuthScaleFit_mono ha0 ha1

theorem hairLobeVariance_nonneg (v scale : ℝ) (hv : 0 ≤ v) :
    0 ≤ hairLobeVariance v scale := by
  unfold hairLobeVariance
  positivity

theorem hairLobeVariance_TT (v : ℝ) : hairLobeVariance v (1 / 2 : ℝ) = v / 4 := by
  unfold hairLobeVariance
  ring

theorem hairLobeVariance_TRT (v : ℝ) : hairLobeVariance v 2 = 4 * v := by
  unfold hairLobeVariance
  ring

end HairSpec
