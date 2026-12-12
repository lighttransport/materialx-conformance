import MtlxSpec.Bsdf

/-!
# OpenPBR Surface composition weights

SPEC: MaterialX.PBRSpec.md L1972-2150; reference graph:
`libraries/bxdf/open_pbr_surface.mtlx` (OpenPBR 1.1.2).

These definitions model the nested scalar mixture coefficients and the per-channel
coat reflectance estimates and attenuation factors. They do not model BSDF
responses, transmission volume transport, energy compensation, or sampling.
-/
namespace MtlxSpec

/-- The thin-walled subsurface graph mixes transmission (foreground) with
reflection (background) at `0.5 * (1 + anisotropy)`. -/
noncomputable def openPbrThinWallReflectionWeight (anisotropy : ℝ) : ℝ :=
  (1 - anisotropy) / 2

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
  change 0 ≤ (1 - anisotropy) / 2 ∧
    (1 - anisotropy) / 2 ≤ 1 ∧
    0 ≤ 1 - (1 - anisotropy) / 2 ∧
    1 - (1 - anisotropy) / 2 ≤ 1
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


/-- Scalar `mix` in the OpenPBR nodegraph: `weight * foreground +
(1 - weight) * background`. -/
def openPbrScalarMix (weight foreground background : ℝ) : ℝ :=
  weight * foreground + (1 - weight) * background

/-- The reference graph inverts coat-relative IOR ratios below one to avoid
    total-internal-reflection artifacts. -/
noncomputable def openPbrCoatRelativeIor (specularIor coatIor : ℝ) : ℝ :=
  if specularIor / coatIor > 1 then specularIor / coatIor else coatIor / specularIor

/-- Graph `eta_s`: interpolate from the uncoated to the coat-relative IOR. -/
noncomputable def openPbrCoatedSpecularIor
    (specularIor coatIor coatWeight : ℝ) : ℝ :=
  openPbrScalarMix coatWeight (openPbrCoatRelativeIor specularIor coatIor) specularIor

/-- Graph `effective_specular_roughness`, before anisotropic remapping. -/
noncomputable def openPbrCoatedSpecularRoughness
    (specularRoughness coatRoughness coatWeight : ℝ) : ℝ :=
  openPbrScalarMix coatWeight
    (Real.rpow (min 1 (2 * coatRoughness ^ 4 + specularRoughness ^ 4)) (1 / 4 : ℝ))
    specularRoughness

theorem openPbrCoatedSpecularIor_no_coat (specularIor coatIor : ℝ) :
    openPbrCoatedSpecularIor specularIor coatIor 0 = specularIor := by
  simp [openPbrCoatedSpecularIor, openPbrScalarMix]

theorem openPbrCoatedSpecularIor_full_coat (specularIor coatIor : ℝ) :
    openPbrCoatedSpecularIor specularIor coatIor 1 =
      openPbrCoatRelativeIor specularIor coatIor := by
  simp [openPbrCoatedSpecularIor, openPbrScalarMix]

theorem openPbrCoatedSpecularRoughness_no_coat (specularRoughness coatRoughness : ℝ) :
    openPbrCoatedSpecularRoughness specularRoughness coatRoughness 0 = specularRoughness := by
  simp [openPbrCoatedSpecularRoughness, openPbrScalarMix]

theorem openPbrCoatedSpecularRoughness_full_coat (specularRoughness coatRoughness : ℝ) :
    openPbrCoatedSpecularRoughness specularRoughness coatRoughness 1 =
      Real.rpow (min 1 (2 * coatRoughness ^ 4 + specularRoughness ^ 4)) (1 / 4 : ℝ) := by
  simp [openPbrCoatedSpecularRoughness, openPbrScalarMix]

theorem openPbrScalarMix_unit_range (weight foreground background : ℝ)
    (hWeightLo : 0 ≤ weight) (hWeightHi : weight ≤ 1)
    (hForegroundLo : 0 ≤ foreground) (hForegroundHi : foreground ≤ 1)
    (hBackgroundLo : 0 ≤ background) (hBackgroundHi : background ≤ 1) :
    0 ≤ openPbrScalarMix weight foreground background ∧
      openPbrScalarMix weight foreground background ≤ 1 := by
  unfold openPbrScalarMix
  have hOneWeight : 0 ≤ 1 - weight := by linarith
  have hForegroundTermLo : 0 ≤ weight * foreground :=
    mul_nonneg hWeightLo hForegroundLo
  have hBackgroundTermLo : 0 ≤ (1 - weight) * background :=
    mul_nonneg hOneWeight hBackgroundLo
  have hForegroundTermHi : weight * foreground ≤ weight := by
    calc
      weight * foreground ≤ weight * 1 :=
        mul_le_mul_of_nonneg_left hForegroundHi hWeightLo
      _ = weight := by ring
  have hBackgroundTermHi : (1 - weight) * background ≤ 1 - weight := by
    calc
      (1 - weight) * background ≤ (1 - weight) * 1 :=
        mul_le_mul_of_nonneg_left hBackgroundHi hOneWeight
      _ = 1 - weight := by ring
  constructor <;> linarith

/-- On positive IORs the ratio inversion is always at least one. -/
theorem openPbrCoatRelativeIor_ge_one (specularIor coatIor : ℝ)
    (hs : 0 < specularIor) (hc : 0 < coatIor) :
    1 ≤ openPbrCoatRelativeIor specularIor coatIor := by
  unfold openPbrCoatRelativeIor
  split_ifs with h
  · exact le_of_lt h
  · have hratio : specularIor / coatIor ≤ 1 := le_of_not_gt h
    have hle : specularIor ≤ coatIor := (div_le_one hc).mp hratio
    exact (one_le_div hs).mpr hle

/-- The graph's roughness remapping stays in the unit interval for physical
    roughness and coat weight inputs. -/
theorem openPbrCoatedSpecularRoughness_unit_range
    (specularRoughness coatRoughness coatWeight : ℝ)
    (hs0 : 0 ≤ specularRoughness) (hs1 : specularRoughness ≤ 1)
    (hw0 : 0 ≤ coatWeight) (hw1 : coatWeight ≤ 1) :
    0 ≤ openPbrCoatedSpecularRoughness specularRoughness coatRoughness coatWeight ∧
      openPbrCoatedSpecularRoughness specularRoughness coatRoughness coatWeight ≤ 1 := by
  unfold openPbrCoatedSpecularRoughness
  have hsum : 0 ≤ 2 * coatRoughness ^ 4 + specularRoughness ^ 4 := by positivity
  have hmin0 : 0 ≤ min 1 (2 * coatRoughness ^ 4 + specularRoughness ^ 4) :=
    le_min (by norm_num) hsum
  have hmin1 : min 1 (2 * coatRoughness ^ 4 + specularRoughness ^ 4) ≤ 1 := min_le_left _ _
  apply openPbrScalarMix_unit_range coatWeight _ specularRoughness hw0 hw1
  · exact Real.rpow_nonneg hmin0 _
  · exact Real.rpow_le_one hmin0 hmin1 (by norm_num)
  · exact hs0
  · exact hs1

/-- Per-channel metal albedo estimate `Emetal` from the OpenPBR graph. -/
def openPbrMetalAlbedo (baseColor specularWeight : ℝ) : ℝ :=
  baseColor * specularWeight

/-- Per-channel dielectric albedo estimate `Edielectric` from the OpenPBR graph. -/
def openPbrDielectricAlbedo
    (baseColor subsurfaceColor subsurfaceWeight : ℝ) : ℝ :=
  openPbrScalarMix subsurfaceWeight subsurfaceColor baseColor

/-- Per-channel overall base albedo estimate `Ebase`. -/
def openPbrBaseAlbedo
    (baseColor subsurfaceColor specularWeight subsurfaceWeight baseMetalness : ℝ) : ℝ :=
  openPbrScalarMix baseMetalness
    (openPbrMetalAlbedo baseColor specularWeight)
    (openPbrDielectricAlbedo baseColor subsurfaceColor subsurfaceWeight)

/-- Normal-incidence coat reflectance `F0 = ((eta - 1) / (eta + 1))²`. -/
noncomputable def openPbrCoatF0 (coatIor : ℝ) : ℝ :=
  ((coatIor - 1) / (coatIor + 1)) ^ 2

/-- The OpenPBR graph's approximate internal diffuse-reflection coefficient:
`Kcoat = 1 - (1 - F0) / eta²`. -/
noncomputable def openPbrCoatKcoat (coatIor : ℝ) : ℝ :=
  1 - (1 - openPbrCoatF0 coatIor) / coatIor ^ 2

/-- Per-channel base attenuation caused by the coat. -/
noncomputable def openPbrBaseDarkening (kcoat baseAlbedo : ℝ) : ℝ :=
  (1 - kcoat) / (1 - baseAlbedo * kcoat)

/-- The graph interpolates the base darkening back to white using the product
of coat weight and coat darkening. -/
def openPbrModulatedBaseDarkening
    (baseDarkening coatWeight coatDarkening : ℝ) : ℝ :=
  openPbrScalarMix (coatWeight * coatDarkening) baseDarkening 1

/-- Per-channel transmission attenuation through the coat. -/
def openPbrCoatAttenuation (coatColor coatWeight : ℝ) : ℝ :=
  openPbrScalarMix coatWeight coatColor 1

theorem openPbrMetalAlbedo_unit_range (baseColor specularWeight : ℝ)
    (hColorLo : 0 ≤ baseColor) (hColorHi : baseColor ≤ 1)
    (hWeightLo : 0 ≤ specularWeight) (hWeightHi : specularWeight ≤ 1) :
    0 ≤ openPbrMetalAlbedo baseColor specularWeight ∧
      openPbrMetalAlbedo baseColor specularWeight ≤ 1 := by
  unfold openPbrMetalAlbedo
  constructor
  · exact mul_nonneg hColorLo hWeightLo
  · calc
      baseColor * specularWeight ≤ baseColor * 1 :=
        mul_le_mul_of_nonneg_left hWeightHi hColorLo
      _ ≤ 1 := by simpa using hColorHi

theorem openPbrDielectricAlbedo_unit_range
    (baseColor subsurfaceColor subsurfaceWeight : ℝ)
    (hBaseLo : 0 ≤ baseColor) (hBaseHi : baseColor ≤ 1)
    (hSubsurfaceColorLo : 0 ≤ subsurfaceColor)
    (hSubsurfaceColorHi : subsurfaceColor ≤ 1)
    (hWeightLo : 0 ≤ subsurfaceWeight) (hWeightHi : subsurfaceWeight ≤ 1) :
    0 ≤ openPbrDielectricAlbedo baseColor subsurfaceColor subsurfaceWeight ∧
      openPbrDielectricAlbedo baseColor subsurfaceColor subsurfaceWeight ≤ 1 := by
  exact openPbrScalarMix_unit_range subsurfaceWeight subsurfaceColor baseColor
    hWeightLo hWeightHi hSubsurfaceColorLo hSubsurfaceColorHi hBaseLo hBaseHi

theorem openPbrBaseAlbedo_unit_range
    (baseColor subsurfaceColor specularWeight subsurfaceWeight baseMetalness : ℝ)
    (hBaseLo : 0 ≤ baseColor) (hBaseHi : baseColor ≤ 1)
    (hSubsurfaceColorLo : 0 ≤ subsurfaceColor)
    (hSubsurfaceColorHi : subsurfaceColor ≤ 1)
    (hSpecularLo : 0 ≤ specularWeight) (hSpecularHi : specularWeight ≤ 1)
    (hSubsurfaceLo : 0 ≤ subsurfaceWeight) (hSubsurfaceHi : subsurfaceWeight ≤ 1)
    (hMetalnessLo : 0 ≤ baseMetalness) (hMetalnessHi : baseMetalness ≤ 1) :
    0 ≤ openPbrBaseAlbedo baseColor subsurfaceColor specularWeight subsurfaceWeight baseMetalness ∧
      openPbrBaseAlbedo baseColor subsurfaceColor specularWeight subsurfaceWeight baseMetalness ≤ 1 := by
  apply openPbrScalarMix_unit_range baseMetalness
  · exact hMetalnessLo
  · exact hMetalnessHi
  · exact (openPbrMetalAlbedo_unit_range baseColor specularWeight
      hBaseLo hBaseHi hSpecularLo hSpecularHi).1
  · exact (openPbrMetalAlbedo_unit_range baseColor specularWeight
      hBaseLo hBaseHi hSpecularLo hSpecularHi).2
  · exact (openPbrDielectricAlbedo_unit_range baseColor subsurfaceColor subsurfaceWeight
      hBaseLo hBaseHi hSubsurfaceColorLo hSubsurfaceColorHi hSubsurfaceLo hSubsurfaceHi).1
  · exact (openPbrDielectricAlbedo_unit_range baseColor subsurfaceColor subsurfaceWeight
      hBaseLo hBaseHi hSubsurfaceColorLo hSubsurfaceColorHi hSubsurfaceLo hSubsurfaceHi).2

theorem openPbrCoatKcoat_simplified (coatIor : ℝ) (hIor : 1 ≤ coatIor) :
    openPbrCoatKcoat coatIor = 1 - 4 / (coatIor * (coatIor + 1) ^ 2) := by
  unfold openPbrCoatKcoat openPbrCoatF0
  have hIorNe : coatIor ≠ 0 := ne_of_gt (by linarith)
  have hIorPlusOneNe : coatIor + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [hIorNe, hIorPlusOneNe]
  ring

theorem openPbrCoatKcoat_unit_bounds (coatIor : ℝ) (hIor : 1 ≤ coatIor) :
    0 ≤ openPbrCoatKcoat coatIor ∧ openPbrCoatKcoat coatIor < 1 := by
  rw [openPbrCoatKcoat_simplified coatIor hIor]
  have hIorPos : 0 < coatIor := by linarith
  have hIorPlusOnePos : 0 < coatIor + 1 := by linarith
  have hSquare : 4 ≤ (coatIor + 1) ^ 2 := by
    have hProduct : 0 ≤ (coatIor - 1) * (coatIor + 3) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hDenominator : 4 ≤ coatIor * (coatIor + 1) ^ 2 := by
    have hSquareNonneg : 0 ≤ (coatIor + 1) ^ 2 := sq_nonneg (coatIor + 1)
    calc
      4 ≤ (coatIor + 1) ^ 2 := hSquare
      _ = 1 * (coatIor + 1) ^ 2 := by ring
      _ ≤ coatIor * (coatIor + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hIor hSquareNonneg
  have hDenominatorPos : 0 < coatIor * (coatIor + 1) ^ 2 := by
    exact mul_pos hIorPos (pow_pos hIorPlusOnePos 2)
  have hQuotientLeOne : 4 / (coatIor * (coatIor + 1) ^ 2) ≤ 1 :=
    (div_le_iff₀ hDenominatorPos).2 (by linarith)
  have hQuotientPos : 0 < 4 / (coatIor * (coatIor + 1) ^ 2) :=
    div_pos (by norm_num) hDenominatorPos
  constructor <;> linarith

theorem openPbrBaseDarkening_unit_range (kcoat baseAlbedo : ℝ)
    (hKLo : 0 ≤ kcoat) (hKHi : kcoat < 1)
    (_hAlbedoLo : 0 ≤ baseAlbedo) (hAlbedoHi : baseAlbedo ≤ 1) :
    0 ≤ openPbrBaseDarkening kcoat baseAlbedo ∧
      openPbrBaseDarkening kcoat baseAlbedo ≤ 1 := by
  unfold openPbrBaseDarkening
  have hAlbedoK : baseAlbedo * kcoat ≤ kcoat := by
    simpa using mul_le_mul_of_nonneg_right hAlbedoHi hKLo
  have hDenominator : 0 < 1 - baseAlbedo * kcoat := by
    linarith
  have hNumerator : 0 ≤ 1 - kcoat := by linarith
  constructor
  · exact div_nonneg hNumerator (le_of_lt hDenominator)
  · apply (div_le_iff₀ hDenominator).2
    linarith

theorem openPbrModulatedBaseDarkening_unit_range
    (baseDarkening coatWeight coatDarkening : ℝ)
    (hBaseLo : 0 ≤ baseDarkening) (hBaseHi : baseDarkening ≤ 1)
    (hCoatWeightLo : 0 ≤ coatWeight) (hCoatWeightHi : coatWeight ≤ 1)
    (hCoatDarkeningLo : 0 ≤ coatDarkening) (hCoatDarkeningHi : coatDarkening ≤ 1) :
    0 ≤ openPbrModulatedBaseDarkening baseDarkening coatWeight coatDarkening ∧
      openPbrModulatedBaseDarkening baseDarkening coatWeight coatDarkening ≤ 1 := by
  apply openPbrScalarMix_unit_range
  · exact mul_nonneg hCoatWeightLo hCoatDarkeningLo
  · calc
      coatWeight * coatDarkening ≤ coatWeight * 1 :=
        mul_le_mul_of_nonneg_left hCoatDarkeningHi hCoatWeightLo
      _ ≤ 1 := by simpa using hCoatWeightHi
  · exact hBaseLo
  · exact hBaseHi
  · norm_num
  · norm_num

theorem openPbrCoatAttenuation_unit_range (coatColor coatWeight : ℝ)
    (hColorLo : 0 ≤ coatColor) (hColorHi : coatColor ≤ 1)
    (hWeightLo : 0 ≤ coatWeight) (hWeightHi : coatWeight ≤ 1) :
    0 ≤ openPbrCoatAttenuation coatColor coatWeight ∧
      openPbrCoatAttenuation coatColor coatWeight ≤ 1 := by
  exact openPbrScalarMix_unit_range coatWeight coatColor 1
    hWeightLo hWeightHi hColorLo hColorHi (by norm_num) (by norm_num)

theorem openPbrCoatF0_default_ior : openPbrCoatF0 (8 / 5) = 9 / 169 := by
  norm_num [openPbrCoatF0]

theorem openPbrCoatKcoat_default_ior : openPbrCoatKcoat (8 / 5) = 213 / 338 := by
  norm_num [openPbrCoatKcoat, openPbrCoatF0]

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

/-- Graph subexpression: the thin-walled mix uses transmission as foreground at
`0.5 * (1 + anisotropy)` and reflection as background. -/
noncomputable def openPbrThinWallExpr (anisotropy : ℝ) : OpenPbrWeightExpr :=
  .mix (openPbrThinWallTransmissionWeight anisotropy)
    (.lobe .thinWallTransmission) (.lobe .thinWallReflection)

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
  simp [openPbrThinWallExpr, evalOpenPbrWeightExpr, openPbrThinWallTransmissionWeight]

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
    evalOpenPbrWeightExpr, openPbrThinWallTransmissionWeight, openPbrThinWallReflectionWeight,
    openPbrSubsurfaceContributionWeight]
  ring_nf

end MtlxSpec
