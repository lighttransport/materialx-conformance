import MtlxSpec.Extension.LightBsdfSpectral
import MtlxSpec.Extension.LightBsdfWaveLobes

/-!
EXT-SUPPORT: EXT-006 — spectral KSkin coat energy after successful preparation.
The input z is the signed cosine after normalization. The floor applies only to
the view, never to the incoming endpoint of the reciprocal cap. The lane model
assumes no active film. All operations here use real arithmetic.
-/
namespace MtlxSpec.LightBsdfWave

open MeasureTheory MtlxSpec.LightBsdf MtlxSpec.LightBsdfSpectral MtlxSpec.LightBsdfSkinResponse
set_option autoImplicit false

/-- The coat inputs shared by the first-order and all-order energy bounds. -/
structure PreparedCoat where
  μ : ℝ
  α : ℝ
  f0 : ℝ
  weight : ℝ
  tint : ℝ

/-- SPEC: LightRT lightbsdf_spectral.h lbs_lane_params and lightbsdf.h lb_prepare.
The coat index uses the hero wavelength. The tint uses the selected lane colour. -/
noncomputable def prepareCoat (p : SpecParams) (nm : Fin 3 → ℝ) (i : Fin 3) (z : ℝ) :
    PreparedCoat :=
  let q := p.lane nm
  ⟨max |z| (1/10000), alphaOf q.coat_roughness, f0Of q.coat_ior,
    clamp01 q.coat_weight, coatTint q.coat_weight (q.coat_color i)⟩

theorem prepareCoat_bounds (p : SpecParams) (nm : Fin 3 → ℝ) (i : Fin 3)
    (z : ℝ) (hz : |z| ≤ 1) :
    let c := prepareCoat p nm i z
    c.μ ∈ Set.Ioc (0 : ℝ) 1 ∧ c.α ∈ Set.Icc (1/64 : ℝ) 1 ∧
      c.f0 ∈ Set.Icc (0 : ℝ) 1 ∧ c.weight ∈ Set.Icc (0 : ℝ) 1 ∧ c.tint ∈ Set.Icc (0 : ℝ) 1 := by
  have ha (r : ℝ) : alphaOf r ≤ 1 :=
    max_le (pow_le_one₀ (clamp01_nonneg r) (clamp01_le_one r)) (by norm_num)
  exact ⟨⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/10000) (le_max_right _ _),
      max_le hz (by norm_num)⟩, ⟨le_max_right _ _, ha _⟩, f0Of_unit _,
      ⟨clamp01_nonneg _, clamp01_le_one _⟩, coatTint_unit _ _⟩

/-- SPEC: LightRT lightbsdf_wave.h lbs_wave_terms_prepared, coated branch.
C is the integrated continuous response before mixing with the ordinary coat. -/
noncomputable def PreparedCoat.energy (c : PreparedCoat) (κ mix skin C : ℝ) : ℝ :=
  let t := clamp01 mix
  let b := coatWaveBudgetC c.α c.f0 c.weight c.tint c.μ
  (1 - t) * (c.weight * Certified.reflAlbedo c.μ c.α c.f0) +
    t * (coherentMass b c.weight c.f0 κ c.μ + C) +
    coatSkinThrough c.α c.f0 c.weight c.tint c.μ * skin

/-- The first-order integral includes both endpoint caps through waveAmplitude. -/
theorem waveCoat_prepared_energy (hs : StripCertificates) (h : ReflBoundCertificates)
    (p : SpecParams) (nm : Fin 3 → ℝ) (i : Fin 3) (z : ℝ) (hz : |z| ≤ 1)
    (s : ℝ) (hs0 : 0 < s) (accepted : Set (ℝ × ℝ)) (v : ℝ × ℝ)
    (κ mix skin : ℝ) (ha : skin ≤ 1) :
    let c := prepareCoat p nm i z
    c.energy κ mix skin (∫ q in accepted, kcDensity s q *
      waveAmplitude c.α c.f0 c.weight c.tint κ c.μ v (q - v)) ≤ 1 := by
  obtain ⟨hm, hr, hf, hw, ht⟩ := prepareCoat_bounds p nm i z hz
  exact waveCoat_runtime_energy hs h s hs0 accepted v _ _ _ _ _ κ (clamp01 mix) skin
    hm.1 hm.2 hr.1 hr.2 hf.1 hf.2 hw.1 hw.2 ht.1 ht.2
    (clamp01_nonneg _) (clamp01_le_one _) ha

/-- All orders retain the residual bound supplied by the lobe integration proof. -/
theorem waveCoat_prepared_all_orders_energy (hs : StripCertificates) (h : ReflBoundCertificates)
    (p : SpecParams) (nm : Fin 3 → ℝ) (i : Fin 3) (z : ℝ) (hz : |z| ≤ 1)
    (κ mix skin C : ℝ) (ha : skin ≤ 1)
    (hC : let c := prepareCoat p nm i z
          let b := coatWaveBudgetC c.α c.f0 c.weight c.tint c.μ
          C ≤ b - coherentMass b c.weight c.f0 κ c.μ) :
    (prepareCoat p nm i z).energy κ mix skin C ≤ 1 := by
  obtain ⟨hm, hr, hf, hw, ht⟩ := prepareCoat_bounds p nm i z hz
  exact waveCoat_all_orders_energy hs h _ _ _ _ _ κ (clamp01 mix) skin C
    hm.1 hm.2 hr.1 hr.2 hf.1 hf.2 hw.1 hw.2 ht.1 ht.2
    (clamp01_nonneg _) (clamp01_le_one _) ha hC

end MtlxSpec.LightBsdfWave
