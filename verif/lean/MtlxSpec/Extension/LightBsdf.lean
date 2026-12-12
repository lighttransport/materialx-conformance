import MtlxSpec.EnergyLobeOps
import MtlxSpec.GgxFresnelMono
import MtlxSpec.AlbedoMeasureIdentity
import MtlxSpec.Extension.LightBsdfRocq

/-!
EXT-SUPPORT: EXT-003 — LightBSDF (`lightbsdf_surface`), an energy-safe surface model.

LightBSDF is built so that energy conservation is structural:

* every lobe is an `EnergyLobe` (directional albedo at most one);
* a layer passes `max 0 (1 - upper)` to what lies below, where `upper` is a closed-form upper
  bound of the top lobe's albedo (`SplitSumUpper`), so energy can be lost but not gained;
* the transmissive lobe reflects or refracts each visible microfacet with the Fresnel
  probability, so its reflection and transmission together carry at most the Smith-masked
  unit budget (`glassLobe`, by `uniformAlbedoResponse_unit`);
* a rough metal returns the energy its single-scattering lobe cannot carry as a cosine lobe
  of weight `F0 · max 0 (1 - upperA)`, the same layering rule applied to the metal itself;
* thin-walled glass reflects or passes each visible microfacet straight through, so its two
  lobes carry at most the `f0 = 1` albedo and the same rule returns `max 0 (1 - upperA)` as
  cosine lobes (`thinGlass`, `ThinWall`);
* every parameter is clamped inside the model, so the theorem has no hypothesis on them.

Layer order: `coat → mix(dielectric, metal)`, with
`dielectric = mix(specular → mix(diffuse, subsurface), glass)`.

The sample space is a disjoint union: a polar angle for the cosine lobes (the marginal chart of
`IntegratedAngular`) and the visible-normal sampler's unit square for the GGX reflection lobes
and the glass lobe. `LightBsdfBounds.lean` gives the closed-form bound LightBSDF uses and its
Rocq certificate. Volume transport (subsurface walk, Beer absorption), emission and opacity are
outside the scattering budget.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LightBsdf
open MeasureTheory Real Set MtlxSpec.Certified MtlxSpec.Transport

/-- Clamp to [0,1]: the model accepts any real input. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _
theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le (by norm_num) (min_le_left _ _)

theorem mul_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 := ⟨mul_nonneg ha0 hb0, by nlinarith⟩

/-- GGX width from a perceptual roughness: `α = max(r², 1/64)`, never zero. -/
noncomputable def alphaOf (r : ℝ) : ℝ := max (clamp01 r ^ 2) (1/64)

theorem alphaOf_pos (r : ℝ) : 0 < alphaOf r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)

/-- Index of refraction clamped to [1.05,3]; the floor keeps the refraction half-vector well
conditioned in an implementation. -/
noncomputable def iorOf (n : ℝ) : ℝ := max (21/20) (min 3 n)

theorem iorOf_ge_one (n : ℝ) : 1 ≤ iorOf n :=
  le_trans (by norm_num) (le_max_left (21/20 : ℝ) _)

/-- Normal-incidence reflectance `((n-1)/(n+1))²` of the clamped index. -/
noncomputable def f0Of (n : ℝ) : ℝ := ((iorOf n - 1) / (iorOf n + 1)) ^ 2

theorem f0Of_unit (n : ℝ) : 0 ≤ f0Of n ∧ f0Of n ≤ 1 := by
  have h1 := iorOf_ge_one n
  have hp : 0 < iorOf n + 1 := by linarith
  have ha : 0 ≤ (iorOf n - 1) / (iorOf n + 1) := div_nonneg (by linarith) hp.le
  have hb : (iorOf n - 1) / (iorOf n + 1) ≤ 1 := by rw [div_le_one hp]; linarith
  exact ⟨by unfold f0Of; positivity, by unfold f0Of; nlinarith⟩

/-- The inputs of `lightbsdf_surface` that enter the scattering budget (OpenPBR names). -/
structure Params where
  base_weight : ℝ
  base_color : Fin 3 → ℝ
  base_metalness : ℝ
  specular_weight : ℝ
  specular_roughness : ℝ
  specular_ior : ℝ
  transmission_weight : ℝ
  subsurface_weight : ℝ
  subsurface_color : Fin 3 → ℝ
  coat_weight : ℝ
  coat_color : Fin 3 → ℝ
  coat_roughness : ℝ
  coat_ior : ℝ
  transmission_color : Fin 3 → ℝ
  geometry_thin_walled : Bool

/-- Sample space: a polar angle (cosine lobes) or a visible-normal sample (GGX and glass). -/
abbrev Sample := ℝ ⊕ (ℝ × ℝ)

noncomputable abbrev sampleMeasure : Measure Sample :=
  EnergyLobe.sumMeasure polarMeasure capInputMeasure

/-- The band of sampler coordinates the lobes are supported on. -/
def capBand : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ 1}

theorem capBand_measurable : MeasurableSet capBand :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)

theorem capBand_ae : ∀ᵐ p ∂capInputMeasure, p ∈ capBand := by
  change ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1), _
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with p hp
  exact ⟨hp.2.1, hp.2.2.le⟩

/-- Isotropic GGX reflection with Schlick Fresnel (`f90 = 1`), seen from polar angle `θo`, in
the visible-normal sampler's coordinates: the sample `(u, v)` carries the weight
`F · G2/G1` (`reflResponse`), so the lobe's energy is the split-sum albedo `reflAlbedo`. -/
noncomputable def ggx (α f0 θo : ℝ) (_hα : 0 < α) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1)
    (ho0 : 0 ≤ θo) (ho1 : θo < π/2) : EnergyLobe capInputMeasure where
  response := capBand.indicator (fun p => reflResponse (cos θo) α f0 p.1 p.2)
  integrable := (reflResponse_integrable (cos θo) α f0
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩) (cos_le_one _) h0 h0').indicator
    capBand_measurable
  nonneg := by
    intro p
    by_cases hp : p ∈ capBand
    · rw [indicator_of_mem hp]
      exact (reflResponse_unit (cos θo) α f0 p.1 p.2
        (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩) (cos_le_one _) h0 h0' hp.1 hp.2).1
    · rw [indicator_of_notMem hp]
  budget := by
    letI := capInputMeasure_probability
    have hpos := cos_pos_of_mem_Ioo (x := θo) ⟨by linarith [pi_pos], ho1⟩
    unfold directionalEnergy
    calc _ ≤ ∫ _, (1:ℝ) ∂capInputMeasure := by
          apply integral_mono ((reflResponse_integrable (cos θo) α f0 hpos (cos_le_one _) h0
            h0').indicator capBand_measurable) (integrable_const 1)
          intro p
          by_cases hp : p ∈ capBand
          · simp only [indicator_of_mem hp]
            exact (reflResponse_unit (cos θo) α f0 p.1 p.2 hpos (cos_le_one _) h0 h0' hp.1 hp.2).2
          · simp only [indicator_of_notMem hp]; norm_num
      _ = 1 := by simp

/-- The lobe's energy is the split-sum albedo. -/
theorem ggx_energy (α f0 θo : ℝ) (hα : 0 < α) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1)
    (ho0 : 0 ≤ θo) (ho1 : θo < π/2) :
    (ggx α f0 θo hα h0 h0' ho0 ho1).energy = reflAlbedo (cos θo) α f0 := by
  unfold reflAlbedo
  change ∫ p, capBand.indicator (fun p => reflResponse (cos θo) α f0 p.1 p.2) p ∂capInputMeasure = _
  apply integral_congr_ae
  filter_upwards [capBand_ae] with p hp
  exact indicator_of_mem hp _

/-- Lambert lobe of albedo `ρ`. -/
noncomputable def lambert (ρ θo : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) :
    EnergyLobe polarMeasure :=
  eonEnergyLobeClosed ρ 0 θo hρ0 hρ1 le_rfl ho0 ho1.le

/-- The transmissive lobe in the visible-normal sampler's coordinates: each sampled microfacet
reflects with the Fresnel probability and refracts otherwise, with the Smith weight. -/
noncomputable def glassLobe (mu alpha eta : ℝ) (hm : 0 < mu) (he : 0 ≤ eta) :
    EnergyLobe capInputMeasure where
  response := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1}.indicator
    (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2)
  integrable := (uniformAlbedoResponse_integrable mu alpha eta hm he).indicator
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
  nonneg := by
    intro p
    by_cases hp : p ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1}
    · rw [indicator_of_mem hp]
      exact (uniformAlbedoResponse_unit mu alpha eta p.1 p.2 hm he hp.1 hp.2).1
    · rw [indicator_of_notMem hp]
  budget := by
    letI := capInputMeasure_probability
    unfold directionalEnergy
    have hi := (uniformAlbedoResponse_integrable mu alpha eta hm he).indicator
      (s := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1})
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
    calc _ ≤ ∫ _, (1:ℝ) ∂capInputMeasure := by
          apply integral_mono hi (integrable_const 1)
          intro p
          by_cases hp : p ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1}
          · simp only [indicator_of_mem hp]
            exact (uniformAlbedoResponse_unit mu alpha eta p.1 p.2 hm he hp.1 hp.2).2
          · simp only [indicator_of_notMem hp]; norm_num
      _ = 1 := by simp

/-- What a thin wall does with a visible-normal sample. `keep` is the fraction of the masked
weight `G2/G1` the two specular lobes carry (an implementation uses `F + (1 - F) · tint`: reflect
with the Fresnel probability, pass straight through tinted otherwise); `back` is the share of the
compensation energy returned above the surface, the rest leaving below it, tinted. The energy
theorem holds for every such choice. -/
structure ThinWall where
  keep : ℝ × ℝ → ℝ
  keep_measurable : Measurable keep
  keep_unit : ∀ p, 0 ≤ keep p ∧ keep p ≤ 1
  back : ℝ
  back_unit : 0 ≤ back ∧ back ≤ 1

/-- A thin wall that keeps everything and returns the compensation energy above the surface. -/
noncomputable def ThinWall.opaque : ThinWall where
  keep := fun _ => 1
  keep_measurable := measurable_const
  keep_unit := fun _ => ⟨zero_le_one, le_rfl⟩
  back := 1
  back_unit := ⟨zero_le_one, le_rfl⟩

/-- Thin-walled glass in the sampler's coordinates: each visible microfacet reflects or passes
straight through, mirrored, so both carry the reflection weight `G2/G1`, attenuated by `keep`. -/
noncomputable def thinGlass (W : ThinWall) (α θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) :
    EnergyLobe capInputMeasure where
  response := capBand.indicator (fun p => W.keep p * reflResponse (cos θo) α 1 p.1 p.2)
  integrable := by
    letI := capInputMeasure_probability
    have hpos := cos_pos_of_mem_Ioo (x := θo) ⟨by linarith [pi_pos], ho1⟩
    apply Integrable.indicator _ capBand_measurable
    apply (integrable_const (1:ℝ)).mono'
      (W.keep_measurable.mul (reflResponse_measurable (cos θo) α 1)).aestronglyMeasurable
    filter_upwards [capBand_ae] with p hp
    have hr := reflResponse_unit (cos θo) α 1 p.1 p.2 hpos (cos_le_one _) zero_le_one le_rfl hp.1 hp.2
    have hk := W.keep_unit p
    change ‖W.keep p * reflResponse (cos θo) α 1 p.1 p.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.1 hr.1)]
    nlinarith
  nonneg := by
    intro p
    by_cases hp : p ∈ capBand
    · rw [indicator_of_mem hp]
      exact mul_nonneg (W.keep_unit p).1 (reflResponse_unit (cos θo) α 1 p.1 p.2
        (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩) (cos_le_one _) zero_le_one le_rfl hp.1 hp.2).1
    · rw [indicator_of_notMem hp]
  budget := by
    letI := capInputMeasure_probability
    have hpos := cos_pos_of_mem_Ioo (x := θo) ⟨by linarith [pi_pos], ho1⟩
    have hle : ∀ p, capBand.indicator (fun p => W.keep p * reflResponse (cos θo) α 1 p.1 p.2) p ≤ 1 := by
      intro p
      by_cases hp : p ∈ capBand
      · rw [indicator_of_mem hp]
        have hr := reflResponse_unit (cos θo) α 1 p.1 p.2 hpos (cos_le_one _) zero_le_one le_rfl hp.1 hp.2
        have hk := W.keep_unit p
        nlinarith
      · rw [indicator_of_notMem hp]; norm_num
    unfold directionalEnergy
    have hmeas : AEStronglyMeasurable
        (capBand.indicator (fun p => W.keep p * reflResponse (cos θo) α 1 p.1 p.2)) capInputMeasure :=
      ((W.keep_measurable.mul (reflResponse_measurable (cos θo) α 1)).indicator
        capBand_measurable).aestronglyMeasurable
    have hint : Integrable
        (capBand.indicator (fun p => W.keep p * reflResponse (cos θo) α 1 p.1 p.2)) capInputMeasure := by
      apply (integrable_const (1:ℝ)).mono' hmeas
      filter_upwards [capBand_ae] with p hp
      have hr := reflResponse_unit (cos θo) α 1 p.1 p.2 hpos (cos_le_one _) zero_le_one le_rfl hp.1 hp.2
      have hk := W.keep_unit p
      rw [indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.1 hr.1)]
      nlinarith
    calc _ ≤ ∫ _, (1:ℝ) ∂capInputMeasure := integral_mono hint (integrable_const 1) hle
      _ = 1 := by simp

/-- A closed-form upper bound of the GGX/Schlick directional albedo. An implementation carries
one (LightBSDF uses a split sum `f0·A(μ,α) + (1-f0)·B(μ,α)` with certified polynomials); the
model and its energy theorem hold for any sound bound. -/
structure SplitSumUpper where
  upper : ℝ → ℝ → ℝ → ℝ
  sound : ∀ (α f0 θo : ℝ) (hα : 0 < α) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (ho0 : 0 ≤ θo)
    (ho1 : θo < π/2), (ggx α f0 θo hα h0 h0' ho0 ho1).energy ≤ upper α f0 θo
  /-- Bound that does not depend on `f0` (the albedo at `f0 = 1`); the rest, `1 - upperA`, is
  what a rough metal returns as a cosine lobe. -/
  upperA : ℝ → ℝ → ℝ
  soundA : ∀ (α f0 θo : ℝ) (hα : 0 < α) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (ho0 : 0 ≤ θo)
    (ho1 : θo < π/2), (ggx α f0 θo hα h0 h0' ho0 ho1).energy ≤ upperA α θo

/-- The albedo at `f0 = 1` bounds the albedo at every `f0`. -/
theorem ggx_energy_le_white (α f0 θo : ℝ) (hα : 0 < α) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1)
    (ho0 : 0 ≤ θo) (ho1 : θo < π/2) :
    (ggx α f0 θo hα h0 h0' ho0 ho1).energy ≤ (ggx α 1 θo hα zero_le_one le_rfl ho0 ho1).energy :=
  by
    have hpos := cos_pos_of_mem_Ioo (x := θo) ⟨by linarith [pi_pos], ho1⟩
    rw [ggx_energy, ggx_energy, reflAlbedo_split (cos θo) α f0 hpos (cos_le_one _)]
    have hb := reflAlbedo_black_le_white (cos θo) α hpos (cos_le_one _)
    nlinarith

/-- The thin-walled lobes carry at most the albedo at `f0 = 1`. -/
theorem thinGlass_energy_le (W : ThinWall) (α θo : ℝ) (hα : 0 < α) (ho0 : 0 ≤ θo)
    (ho1 : θo < π/2) :
    (thinGlass W α θo ho0 ho1).energy ≤ (ggx α 1 θo hα zero_le_one le_rfl ho0 ho1).energy := by
  have hpos := cos_pos_of_mem_Ioo (x := θo) ⟨by linarith [pi_pos], ho1⟩
  apply integral_mono_ae (thinGlass W α θo ho0 ho1).integrable
    (ggx α 1 θo hα zero_le_one le_rfl ho0 ho1).integrable
  filter_upwards [capBand_ae] with p hp
  change capBand.indicator (fun p => W.keep p * reflResponse (cos θo) α 1 p.1 p.2) p ≤
    capBand.indicator (fun p => reflResponse (cos θo) α 1 p.1 p.2) p
  rw [indicator_of_mem hp, indicator_of_mem hp]
  have hr := reflResponse_unit (cos θo) α 1 p.1 p.2 hpos (cos_le_one _) zero_le_one le_rfl hp.1 hp.2
  have hk := W.keep_unit p
  nlinarith

/-- A bound needs the `f0`-free part only at `f0 = 1`: monotonicity gives the rest. -/
noncomputable def SplitSumUpper.ofWhite (upper : ℝ → ℝ → ℝ → ℝ)
    (sound : ∀ (α f0 θo : ℝ) (hα : 0 < α) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (ho0 : 0 ≤ θo)
      (ho1 : θo < π/2), (ggx α f0 θo hα h0 h0' ho0 ho1).energy ≤ upper α f0 θo)
    (upperA : ℝ → ℝ → ℝ)
    (white : ∀ (α θo : ℝ) (hα : 0 < α) (ho0 : 0 ≤ θo) (ho1 : θo < π/2),
      (ggx α 1 θo hα zero_le_one le_rfl ho0 ho1).energy ≤ upperA α θo) : SplitSumUpper where
  upper := upper
  sound := sound
  upperA := upperA
  soundA := fun α f0 θo hα h0 h0' ho0 ho1 =>
    (ggx_energy_le_white α f0 θo hα h0 h0' ho0 ho1).trans (white α θo hα ho0 ho1)

/-- The trivial bound (no light reaches the layers below); it shows the structure is inhabited. -/
noncomputable def SplitSumUpper.trivial : SplitSumUpper where
  upper := fun _ _ _ => 1
  sound := fun _ _ _ _ _ _ _ _ => EnergyLobe.energy_le_one _
  upperA := fun _ _ => 1
  soundA := fun _ _ _ _ _ _ _ _ => EnergyLobe.energy_le_one _

/-- Relative index `n_incident / n_transmitted` of the view's side, the convention of
`glassLobe` (`Transport.transmitted`, `nativeDielectricPowerFresnel`): `1/n` for a view outside
the medium, `n` for a view inside it, where total reflection occurs. -/
noncomputable def etaOf (n : ℝ) (inside : Bool) : ℝ := if inside then iorOf n else 1 / iorOf n

theorem etaOf_nonneg (n : ℝ) (inside : Bool) : 0 ≤ etaOf n inside := by
  have h := iorOf_ge_one n
  unfold etaOf
  split_ifs
  · linarith
  · positivity

/-- Coat tint `lerp(1, coat_color, coat_weight)`. -/
noncomputable def coatTint (w c : ℝ) : ℝ := 1 - clamp01 w * (1 - clamp01 c)

theorem coatTint_unit (w c : ℝ) : 0 ≤ coatTint w c ∧ coatTint w c ≤ 1 := by
  have hw0 := clamp01_nonneg w; have hw1 := clamp01_le_one w
  have hc0 := clamp01_nonneg c; have hc1 := clamp01_le_one c
  unfold coatTint
  constructor <;> nlinarith

/-- The coat: a GGX dielectric lobe weighted by `coat_weight`. -/
noncomputable def coatLobe (p : Params) (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) :
    EnergyLobe sampleMeasure :=
  ((ggx (alphaOf p.coat_roughness) (f0Of p.coat_ior) θo (alphaOf_pos _) (f0Of_unit _).1
    (f0Of_unit _).2 ho0 ho1).scale (clamp01 p.coat_weight) (clamp01_nonneg _)
    (clamp01_le_one _)).inr polarMeasure

theorem coatLobe_energy_le (U : SplitSumUpper) (p : Params) (θo : ℝ) (ho0 : 0 ≤ θo)
    (ho1 : θo < π/2) :
    (coatLobe p θo ho0 ho1).energy ≤
      clamp01 p.coat_weight * U.upper (alphaOf p.coat_roughness) (f0Of p.coat_ior) θo := by
  unfold coatLobe
  rw [EnergyLobe.inr_energy, EnergyLobe.scale_energy]
  exact mul_le_mul_of_nonneg_left (U.sound _ _ θo _ _ _ ho0 ho1) (clamp01_nonneg _)

/-- SPEC: MaterialX.PBRSpec.md L375-389. Compose a passive thick glass lobe
with the LightBSDF stack. The thin-wall selection remains inside the graph. -/
noncomputable def surfaceWithGlass (U : SplitSumUpper) (W : ThinWall) (p : Params)
    (thick : EnergyLobe capInputMeasure) (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2)
    (i : Fin 3) : EnergyLobe sampleMeasure :=
  let α := alphaOf p.specular_roughness
  let f0s := clamp01 p.specular_weight * f0Of p.specular_ior
  have hf0s := mul_unit (clamp01_nonneg p.specular_weight) (clamp01_le_one _)
    (f0Of_unit p.specular_ior).1 (f0Of_unit p.specular_ior).2
  let ρd := clamp01 p.base_weight * clamp01 (p.base_color i)
  have hρd := mul_unit (clamp01_nonneg p.base_weight) (clamp01_le_one _)
    (clamp01_nonneg (p.base_color i)) (clamp01_le_one _)
  let spec := (ggx α f0s θo (alphaOf_pos _) hf0s.1 hf0s.2 ho0 ho1).inr polarMeasure
  let diffuse := (lambert ρd θo hρd.1 hρd.2 ho0 ho1).inl capInputMeasure
  let sss := (lambert (clamp01 (p.subsurface_color i)) θo (clamp01_nonneg _) (clamp01_le_one _)
    ho0 ho1).inl capInputMeasure
  let opaqueBase := EnergyLobe.mix diffuse sss (clamp01 p.subsurface_weight)
    (clamp01_nonneg _) (clamp01_le_one _)
  let opaqueStack := EnergyLobe.boundLayer spec opaqueBase (U.upper α f0s θo)
    (by rw [EnergyLobe.inr_energy]; exact U.sound α f0s θo _ _ _ ho0 ho1)
  have hcomp := mul_unit (sub_nonneg.2 W.back_unit.2) (sub_le_self 1 W.back_unit.1)
    (clamp01_nonneg (p.transmission_color i)) (clamp01_le_one _)
  have hcomp1 : W.back + (1 - W.back) * clamp01 (p.transmission_color i) ≤ 1 := by
    have := mul_le_of_le_one_right (sub_nonneg.2 W.back_unit.2)
      (clamp01_le_one (p.transmission_color i))
    linarith
  let thinStack := EnergyLobe.boundLayer ((thinGlass W α θo ho0 ho1).inr polarMeasure)
    ((lambert (W.back + (1 - W.back) * clamp01 (p.transmission_color i)) θo
      (add_nonneg W.back_unit.1 hcomp.1) hcomp1 ho0 ho1).inl capInputMeasure)
    (U.upperA α θo)
    (by rw [EnergyLobe.inr_energy]
        exact (thinGlass_energy_le W α θo (alphaOf_pos _) ho0 ho1).trans
          (U.soundA α 1 θo (alphaOf_pos _) zero_le_one le_rfl ho0 ho1))
  let glass := if p.geometry_thin_walled then thinStack else thick.inr polarMeasure
  let dielectric := EnergyLobe.mix opaqueStack glass (clamp01 p.transmission_weight)
    (clamp01_nonneg _) (clamp01_le_one _)
  let metal := EnergyLobe.boundLayer
    ((ggx α (clamp01 (p.base_color i)) θo (alphaOf_pos _) (clamp01_nonneg _) (clamp01_le_one _)
      ho0 ho1).inr polarMeasure)
    ((lambert (clamp01 (p.base_color i)) θo (clamp01_nonneg _) (clamp01_le_one _) ho0
      ho1).inl capInputMeasure)
    (U.upperA α θo) (by rw [EnergyLobe.inr_energy]; exact U.soundA α _ θo _ _ _ ho0 ho1)
  let base := EnergyLobe.mix dielectric metal (clamp01 p.base_metalness)
    (clamp01_nonneg _) (clamp01_le_one _)
  EnergyLobe.boundLayer (coatLobe p θo ho0 ho1)
    (base.scale (coatTint p.coat_weight (p.coat_color i)) (coatTint_unit _ _).1 (coatTint_unit _ _).2)
    (clamp01 p.coat_weight * U.upper (alphaOf p.coat_roughness) (f0Of p.coat_ior) θo)
    (coatLobe_energy_le U p θo ho0 ho1)

/-- One colour channel of the LightBSDF surface, for a view at polar angle `θo`. -/
noncomputable def surface (U : SplitSumUpper) (W : ThinWall) (p : Params) (inside : Bool) (θo : ℝ)
    (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3) : EnergyLobe sampleMeasure :=
  surfaceWithGlass U W p
    (glassLobe (cos θo) (alphaOf p.specular_roughness) (etaOf p.specular_ior inside)
      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩) (etaOf_nonneg _ _)) θo ho0 ho1 i

/-- **LightBSDF conserves energy.** For any parameter values, any sound albedo bound, either
side of the interface and every view above the horizon, each colour channel's directional
albedo (reflection plus transmission) lies in [0,1]. -/
theorem lightBsdf_energy (U : SplitSumUpper) (W : ThinWall) (p : Params) (inside : Bool) (θo : ℝ)
    (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3) :
    0 ≤ (surface U W p inside θo ho0 ho1 i).energy ∧ (surface U W p inside θo ho0 ho1 i).energy ≤ 1 :=
  ⟨EnergyLobe.energy_nonneg _, EnergyLobe.energy_le_one _⟩

/-- The same statement at the RGB response/transmittance interface of the layering framework. -/
theorem lightBsdf_integratedBudget (U : SplitSumUpper) (W : ThinWall) (p : Params) (inside : Bool) (θo : ℝ)
    (ho0 : 0 ≤ θo) (ho1 : θo < π/2) :
    IntegratedBsdfBudget sampleMeasure (energyLobesBsdf (surface U W p inside θo ho0 ho1)) :=
  energyLobesBsdf_budget _

end MtlxSpec.LightBsdf
