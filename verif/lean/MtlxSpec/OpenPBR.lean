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


/-- A named leaf in the OpenPBR nested mix graph. -/
inductive OpenPbrWeightLobe where
  | thinWallReflection
  | thinWallTransmission
  | volumeSubsurface
  | diffuse
  | dielectricTransmission
  | metal
  | dielectricBase
  deriving DecidableEq, Repr

/-- The scalar mix subgraph used to derive OpenPBR lobe coefficients. -/
inductive OpenPbrWeightExpr where
  | lobe (name : OpenPbrWeightLobe)
  | scale (weight : ℝ) (expr : OpenPbrWeightExpr)
  | mix (weight : ℝ) (foreground background : OpenPbrWeightExpr)

/-- Evaluate a mix tree to its coefficient for each named lobe. -/
noncomputable def evalOpenPbrWeightExpr : OpenPbrWeightExpr → OpenPbrWeightLobe → ℝ
  | .lobe name, target => if target = name then 1 else 0
  | .scale weight expr, target => weight * evalOpenPbrWeightExpr expr target
  | .mix weight foreground background, target =>
      weight * evalOpenPbrWeightExpr foreground target +
        (1 - weight) * evalOpenPbrWeightExpr background target

/-- Graph subexpression: the thin-walled mix uses reflection as foreground at
`0.5 * (1 + anisotropy)` and transmission as background. -/
noncomputable def openPbrThinWallExpr (anisotropy : ℝ) : OpenPbrWeightExpr :=
  .mix (openPbrThinWallReflectionWeight anisotropy)
    (.lobe .thinWallReflection) (.lobe .thinWallTransmission)

/-- Graph subexpression: select thin-walled or volume subsurface. The selector
is one for `geometry_thin_walled = true` and zero otherwise. -/
noncomputable def openPbrSelectedSubsurfaceExpr
    (thinWallSelector anisotropy : ℝ) : OpenPbrWeightExpr :=
  .mix thinWallSelector (openPbrThinWallExpr anisotropy)
    (.lobe .volumeSubsurface)

/-- Graph subexpression: diffuse and selected subsurface are mixed by
`subsurface_weight`; `base_weight` is already applied to the diffuse lobe. -/
noncomputable def openPbrOpaqueBaseExpr
    (baseWeight subsurfaceWeight thinWallSelector anisotropy : ℝ) : OpenPbrWeightExpr :=
  .mix subsurfaceWeight
    (openPbrSelectedSubsurfaceExpr thinWallSelector anisotropy)
    (.scale baseWeight (.lobe .diffuse))

/-- Graph subexpression: the transmission lobe is foreground at
`transmission_weight`, over the opaque base. -/
noncomputable def openPbrDielectricSubstrateExpr
    (baseWeight subsurfaceWeight transmissionWeight thinWallSelector anisotropy : ℝ) :
    OpenPbrWeightExpr :=
  .mix transmissionWeight (.lobe .dielectricTransmission)
    (openPbrOpaqueBaseExpr baseWeight subsurfaceWeight thinWallSelector anisotropy)

theorem openPbrThinWallExpr_reflection (anisotropy : ℝ) :
    evalOpenPbrWeightExpr (openPbrThinWallExpr anisotropy) .thinWallReflection =
      openPbrThinWallReflectionWeight anisotropy := by
  simp [openPbrThinWallExpr, evalOpenPbrWeightExpr]

theorem openPbrThinWallExpr_transmission (anisotropy : ℝ) :
    evalOpenPbrWeightExpr (openPbrThinWallExpr anisotropy) .thinWallTransmission =
      openPbrThinWallTransmissionWeight anisotropy := by
  simp [openPbrThinWallExpr, evalOpenPbrWeightExpr,
    openPbrThinWallTransmissionWeight]

theorem openPbrDielectricSubstrateExpr_diffuse
    (baseWeight subsurfaceWeight transmissionWeight thinWallSelector anisotropy : ℝ) :
    evalOpenPbrWeightExpr
      (openPbrDielectricSubstrateExpr baseWeight subsurfaceWeight transmissionWeight
        thinWallSelector anisotropy) .diffuse =
      openPbrDiffuseContributionWeight baseWeight subsurfaceWeight transmissionWeight := by
  simp [openPbrDielectricSubstrateExpr, openPbrOpaqueBaseExpr,
    openPbrSelectedSubsurfaceExpr, openPbrThinWallExpr,
    evalOpenPbrWeightExpr, openPbrDiffuseContributionWeight]
  ring_nf

theorem openPbrDielectricSubstrateExpr_transmission
    (baseWeight subsurfaceWeight transmissionWeight thinWallSelector anisotropy : ℝ) :
    evalOpenPbrWeightExpr
      (openPbrDielectricSubstrateExpr baseWeight subsurfaceWeight transmissionWeight
        thinWallSelector anisotropy) .dielectricTransmission =
      openPbrTransmissionContributionWeight transmissionWeight := by
  simp [openPbrDielectricSubstrateExpr, openPbrOpaqueBaseExpr,
    openPbrSelectedSubsurfaceExpr, openPbrThinWallExpr,
    evalOpenPbrWeightExpr, openPbrTransmissionContributionWeight]

theorem openPbrDielectricSubstrateExpr_subsurface
    (baseWeight subsurfaceWeight transmissionWeight thinWallSelector anisotropy : ℝ) :
    evalOpenPbrWeightExpr
      (openPbrDielectricSubstrateExpr baseWeight subsurfaceWeight transmissionWeight
        thinWallSelector anisotropy) .volumeSubsurface +
      evalOpenPbrWeightExpr
        (openPbrDielectricSubstrateExpr baseWeight subsurfaceWeight transmissionWeight
          thinWallSelector anisotropy) .thinWallReflection +
      evalOpenPbrWeightExpr
        (openPbrDielectricSubstrateExpr baseWeight subsurfaceWeight transmissionWeight
          thinWallSelector anisotropy) .thinWallTransmission =
      openPbrSubsurfaceContributionWeight subsurfaceWeight transmissionWeight := by
  simp [openPbrDielectricSubstrateExpr, openPbrOpaqueBaseExpr,
    openPbrSelectedSubsurfaceExpr, openPbrThinWallExpr,
    evalOpenPbrWeightExpr, openPbrThinWallReflectionWeight,
    openPbrSubsurfaceContributionWeight]
  ring_nf

end MtlxSpec
