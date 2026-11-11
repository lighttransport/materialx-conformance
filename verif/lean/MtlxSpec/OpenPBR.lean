import MtlxSpec.Bsdf

/-!
# OpenPBR Surface composition weights

SPEC: MaterialX.PBRSpec.md L1972-2150; reference graph:
`libraries/bxdf/open_pbr_surface.mtlx` (OpenPBR 1.1.2).

These definitions model only the nested scalar mixture coefficients in the
OpenPBR composition. They do not model BSDF responses, coat attenuation,
transmission volume transport, energy compensation, or sampling.
-/
namespace MtlxSpec

/-- The thin-walled subsurface graph mixes transmission (background) with
reflection (foreground) at `0.5 * (1 + anisotropy)`. -/
noncomputable def openPbrThinWallReflectionWeight (anisotropy : ℝ) : ℝ :=
  (1 + anisotropy) / 2

noncomputable def openPbrThinWallTransmissionWeight (anisotropy : ℝ) : ℝ :=
  1 - openPbrThinWallReflectionWeight anisotropy

theorem openPbrThinWallWeights_partition (anisotropy : ℝ) :
    openPbrThinWallReflectionWeight anisotropy +
      openPbrThinWallTransmissionWeight anisotropy = 1 := by
  simp [openPbrThinWallTransmissionWeight]

theorem openPbrThinWallWeights_bounded (anisotropy : ℝ)
    (hLo : -1 ≤ anisotropy) (hHi : anisotropy ≤ 1) :
    0 ≤ openPbrThinWallReflectionWeight anisotropy ∧
      openPbrThinWallReflectionWeight anisotropy ≤ 1 ∧
      0 ≤ openPbrThinWallTransmissionWeight anisotropy ∧
      openPbrThinWallTransmissionWeight anisotropy ≤ 1 := by
  change 0 ≤ (1 + anisotropy) / 2 ∧
    (1 + anisotropy) / 2 ≤ 1 ∧
    0 ≤ 1 - (1 + anisotropy) / 2 ∧
    1 - (1 + anisotropy) / 2 ≤ 1
  constructor
  · linarith
  · constructor
    · linarith
    · constructor <;> linarith

/-- The diffuse contribution after the opaque-base subsurface and transmission
mixes. `baseWeight` is authored on the diffuse lobe itself. -/
def openPbrDiffuseContributionWeight
    (baseWeight subsurfaceWeight transmissionWeight : ℝ) : ℝ :=
  (1 - transmissionWeight) * (1 - subsurfaceWeight) * baseWeight

/-- The selected subsurface contribution after the opaque-base and transmission
mixes. -/
def openPbrSubsurfaceContributionWeight
    (subsurfaceWeight transmissionWeight : ℝ) : ℝ :=
  (1 - transmissionWeight) * subsurfaceWeight

/-- Transmission's foreground contribution in `dielectric_substrate`. -/
def openPbrTransmissionContributionWeight (transmissionWeight : ℝ) : ℝ :=
  transmissionWeight

theorem openPbrBaseWeights_sum
    (baseWeight subsurfaceWeight transmissionWeight : ℝ) :
    openPbrDiffuseContributionWeight baseWeight subsurfaceWeight transmissionWeight +
      openPbrSubsurfaceContributionWeight subsurfaceWeight transmissionWeight +
      openPbrTransmissionContributionWeight transmissionWeight =
        1 - (1 - transmissionWeight) * (1 - subsurfaceWeight) * (1 - baseWeight) := by
  simp [openPbrDiffuseContributionWeight,
    openPbrSubsurfaceContributionWeight,
    openPbrTransmissionContributionWeight]
  ring

theorem openPbrBaseWeights_nonneg
    (baseWeight subsurfaceWeight transmissionWeight : ℝ)
    (hBaseLo : 0 ≤ baseWeight) (_hBaseHi : baseWeight ≤ 1)
    (hSubsurfaceLo : 0 ≤ subsurfaceWeight) (hSubsurfaceHi : subsurfaceWeight ≤ 1)
    (hTransmissionLo : 0 ≤ transmissionWeight) (_hTransmissionHi : transmissionWeight ≤ 1) :
    0 ≤ openPbrDiffuseContributionWeight baseWeight subsurfaceWeight transmissionWeight ∧
      0 ≤ openPbrSubsurfaceContributionWeight subsurfaceWeight transmissionWeight ∧
      0 ≤ openPbrTransmissionContributionWeight transmissionWeight := by
  unfold openPbrDiffuseContributionWeight openPbrSubsurfaceContributionWeight
    openPbrTransmissionContributionWeight
  exact ⟨mul_nonneg (mul_nonneg (by linarith) (by linarith)) hBaseLo,
    mul_nonneg (by linarith) hSubsurfaceLo, hTransmissionLo⟩

theorem openPbrBaseWeights_sum_le_one
    (baseWeight subsurfaceWeight transmissionWeight : ℝ)
    (_hBaseLo : 0 ≤ baseWeight) (hBaseHi : baseWeight ≤ 1)
    (_hSubsurfaceLo : 0 ≤ subsurfaceWeight) (hSubsurfaceHi : subsurfaceWeight ≤ 1)
    (_hTransmissionLo : 0 ≤ transmissionWeight) (hTransmissionHi : transmissionWeight ≤ 1) :
    openPbrDiffuseContributionWeight baseWeight subsurfaceWeight transmissionWeight +
      openPbrSubsurfaceContributionWeight subsurfaceWeight transmissionWeight +
      openPbrTransmissionContributionWeight transmissionWeight ≤ 1 := by
  rw [openPbrBaseWeights_sum]
  have hProduct :
      0 ≤ (1 - transmissionWeight) * (1 - subsurfaceWeight) * (1 - baseWeight) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

/-- The OpenPBR graph selects the metal lobe with `base_metalness` and the
dielectric base with its complement. -/
def openPbrMetalWeight (baseMetalness : ℝ) : ℝ := baseMetalness

def openPbrDielectricWeight (baseMetalness : ℝ) : ℝ := 1 - baseMetalness

theorem openPbrMetalDielectric_partition (baseMetalness : ℝ) :
    openPbrMetalWeight baseMetalness + openPbrDielectricWeight baseMetalness = 1 := by
  simp [openPbrMetalWeight, openPbrDielectricWeight]

theorem openPbrMetalDielectric_nonneg (baseMetalness : ℝ)
    (hLo : 0 ≤ baseMetalness) (hHi : baseMetalness ≤ 1) :
    0 ≤ openPbrMetalWeight baseMetalness ∧
      0 ≤ openPbrDielectricWeight baseMetalness := by
  simp only [openPbrMetalWeight, openPbrDielectricWeight]
  exact ⟨hLo, by linarith⟩

end MtlxSpec
