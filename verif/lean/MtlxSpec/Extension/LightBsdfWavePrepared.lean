import MtlxSpec.Extension.LightBsdfSpectral
import MtlxSpec.Extension.LightBsdfWaveBrushed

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

/-- SPEC: LightRT wave_lobes.h lbs_wl_budget and lbs_wl_budget2.
Normalize the outgoing needs by their mass above the horizon, or return zero. -/
noncomputable def normalizedNeed {ι : Type} (J : Finset ι) (u M : ι → ℝ) (j : ι) : ℝ :=
  let total := ∑ k ∈ J, u k * M k
  if 0 < total then u j / total else 0

theorem normalizedNeed_budget {ι : Type} (J : Finset ι) (u M : ι → ℝ) :
    ∑ j ∈ J, normalizedNeed J u M j * M j ≤ 1 := by
  by_cases h : 0 < ∑ k ∈ J, u k * M k
  · simpa [normalizedNeed, h] using (normalized_budget J u M h).le
  · simp [normalizedNeed, h]

/-- SPEC: LightRT lightbsdf_wave.h lbs_wave_terms_prepared — the endpoint's budget
after the coherent reflection. Only the outgoing cosine has the preparation floor. -/
noncomputable def PreparedCoat.residual (c : PreparedCoat) (κ μ : ℝ) : ℝ :=
  let b := coatWaveBudgetC c.α c.f0 c.weight c.tint μ
  b - coherentMass b c.weight c.f0 κ μ

theorem PreparedCoat.residual_nonneg (c : PreparedCoat) (κ μ : ℝ) :
    0 ≤ c.residual κ μ := sub_nonneg.2 (coherentMass_le _ _ _ _ _)

theorem PreparedCoat.measurable_residual (c : PreparedCoat) (κ : ℝ) :
    Measurable (c.residual κ) := by
  have hB : Measurable (coatWaveBudgetC c.α c.f0 c.weight c.tint) := by
    have hU := measurable_albedoUpper c.α c.f0
    have hT := measurable_coatSkinThrough c.α c.f0 c.weight c.tint
    unfold coatWaveBudgetC runtimeCoatWaveBudget
    exact measurable_clamp01.comp (by fun_prop)
  unfold residual coherentMass schlickR
  fun_prop

/-- Round lobes admit the exact visible mass for the supplied view tangent. -/
theorem round_visible_bound (v : ℝ × ℝ) (n : ℕ) (hn : n = 1 ∨ n = 4) (a : ℝ) (ha : 0 < a) :
    ∫ q in visible v, brushedDensity n a a q ≤
      visibleMass n (1 - (v.1^2 + v.2^2)) (1 / a^2) := by
  simpa only [brushedDensity_round] using (lobe_visible_mass n hn a ha v).le

/-- All orders with normalized needs, on the visible disc. The incoming weights
and interpolated shares need only be nonnegative and measurable. For equal
scales use round_visible_bound, otherwise supply a brushed visible mass bound.
No integrated response or normalized budget is assumed. -/
theorem waveCoat_prepared_lobes_energy (hs : StripCertificates) (h : ReflBoundCertificates)
    (p : SpecParams) (nm : Fin 3 → ℝ) (i : Fin 3) (z : ℝ) (hz : |z| ≤ 1)
    (κ mix skin : ℝ) (ha : skin ≤ 1) (v : ℝ × ℝ)
    {ι : Type} (J : Finset ι) (n : ι → ℕ) (a b u M : ι → ℝ)
    (share βi : ι → ℝ × ℝ → ℝ)
    (hx : ∀ j ∈ J, 0 < a j) (hy : ∀ j ∈ J, 0 < b j) (hu : ∀ j ∈ J, 0 ≤ u j)
    (hM : ∀ j ∈ J, ∫ q in visible v, brushedDensity (n j) (a j) (b j) q ≤ M j)
    (hshare : ∀ j ∈ J, Measurable (share j) ∧ ∀ q, 0 ≤ share j q)
    (hi : ∀ j ∈ J, Measurable (βi j) ∧ ∀ q, 0 ≤ βi j q) :
    let c := prepareCoat p nm i z
    c.energy κ mix skin (∫ q in visible v, ∑ j ∈ J, brushedDensity (n j) (a j) (b j) q *
      lobeAmplitude (rawTerm c.weight c.f0 κ c.μ v (q - v) * share j q)
        (c.residual κ c.μ) (normalizedNeed J u M j)
        (c.residual κ (tangentCos (q - v))) (βi j q)) ≤ 1 := by
  let c := prepareCoat p nm i z
  have hβ : ∀ j ∈ J, 0 ≤ normalizedNeed J u M j := by
    intro j hj
    unfold normalizedNeed
    dsimp only
    split
    · exact div_nonneg (hu j hj) (le_of_lt (by assumption))
    · exact le_rfl
  refine waveCoat_prepared_all_orders_energy hs h p nm i z hz κ mix skin _ ha ?_
  refine brushed_lobes_energy J n a b (normalizedNeed J u M) M
    (fun j q => rawTerm c.weight c.f0 κ c.μ v (q - v) * share j q)
    (fun _ q => c.residual κ (tangentCos (q - v))) βi v (c.residual κ c.μ)
    hx hy (c.residual_nonneg _ _) hβ hM (normalizedNeed_budget J u M) ?_ ?_
  · intro j hj q
    obtain ⟨hm, _, hf, hw, _⟩ := prepareCoat_bounds p nm i z hz
    have hr := (waveAmplitude_unit c.α c.f0 c.weight c.tint κ c.μ v (q - v)
      hf.1 hf.2 hw.1 hm.2).1.trans (min_le_left _ _)
    exact le_min (mul_nonneg hr ((hshare j hj).2 q))
      (le_min (mul_nonneg (c.residual_nonneg _ _) (hβ j hj))
        (mul_nonneg (c.residual_nonneg _ _) ((hi j hj).2 q)))
  · intro j hj
    have hc : Measurable tangentCos := by unfold tangentCos; fun_prop
    have hr := c.measurable_residual κ
    have hcl := measurable_clamp01
    have hs' := (hshare j hj).1
    have hi' := (hi j hj).1
    unfold lobeAmplitude rawTerm schlickR
    fun_prop

end MtlxSpec.LightBsdfWave
