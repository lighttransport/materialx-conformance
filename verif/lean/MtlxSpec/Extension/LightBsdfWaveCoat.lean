import MtlxSpec.Extension.LightBsdfWave

/-!
EXT-SUPPORT: EXT-006 — the coat-through helper of LightRT and the wave energy theorem built on it.

`LightBsdfWave` proves the projected energy bound for an abstract coat throughput. This module
models the helpers LightRT runs, branch by branch and in real arithmetic:

* `stripPassC` is `lbs_strip_pass`, with its own `previous` guard term;
* `coatSkinThrough` is `lbs_coat_skin_through`, including the region below `μ = 1/16384` and the
  outer branch;
* `coherentMass` and `waveIntegrand` are the discrete and continuous terms of
  `lbs_wave_terms_prepared`.

`waveCoat_runtime_energy` then holds for every `0 < μ ≤ 1` without premises about the throughput,
the coherent mass or integrability. The two families of Rocq certificates stay hypotheses.
Rounding in binary32 is not modelled.
-/
namespace MtlxSpec.LightBsdfWave

open MeasureTheory MtlxSpec.LightBsdf MtlxSpec.Certified MtlxSpec.LightBsdfSkinResponse
set_option autoImplicit false

/-- SPEC: LightRT lightbsdf_spectral.h lbs_strip_pass — `raw`, the split sum without its ramp. -/
noncomputable def rawUpper (α f0 μ : ℝ) : ℝ := f0 * aUpper μ α + (1 - f0) * bUpper μ α

/-- SPEC: LightRT lightbsdf_spectral.h lbs_strip_pass — `previous`, the pass under the narrower
guard `9 - 512 μ`. -/
noncomputable def previousPass (α f0 μ : ℝ) : ℝ :=
  max 0 (1 - max (9 - 512 * μ) (rawUpper α f0 μ))

/-- SPEC: LightRT lightbsdf_spectral.h lbs_strip_pass — same branches, in the same order. -/
noncomputable def stripPassC (α f0 μ pass : ℝ) : ℝ :=
  if μ < 1/16384 then pass
  else if ¬(α < 5/64 ∧ μ ≤ 11/128) ∧ 1/32 ≤ μ then pass
  else if ¬(α < 5/64 ∧ μ ≤ 11/128) ∧ μ ≤ 1/64 then (1 - f0) * (4 * α / (1 + 4 * α))
  else if α < 5/64 ∧ μ ≤ 11/128 then
    max (previousPass α f0 μ) ((1 - f0) * (4 * α / (1 + 4 * α)))
  else max (previousPass α f0 μ) (min (2 - 64 * μ) ((1 - f0) * (4 * α / (1 + 4 * α))))

/-- SPEC: LightRT lightbsdf_spectral.h lbs_coat_skin_through — `w` and `tint` after clamping. -/
noncomputable def coatSkinThrough (α f0 w tint μ : ℝ) : ℝ :=
  if μ < 1/16384 ∨ (¬(α < 5/64 ∧ μ ≤ 11/128) ∧ 1/32 ≤ μ) then
    tint * max 0 (1 - w * albedoUpper α f0 μ)
  else tint * ((1 - w) + w * stripPassC α f0 μ (max 0 (1 - albedoUpper α f0 μ)))

/-- `raw` bounds the albedo wherever the grid is certified. -/
theorem reflAlbedo_le_rawUpper (h : ReflBoundCertificates) (μ α f0 : ℝ) (hμ : 1/64 ≤ μ)
    (hμ1 : μ ≤ 1) (hα : 1/64 ≤ α) (hα1 : α ≤ 1) (h0 : 0 ≤ f0) (h1 : f0 ≤ 1) :
    reflAlbedo μ α f0 ≤ rawUpper α f0 μ := by
  rw [reflAlbedo_split μ α f0 (by linarith) hμ1]
  have hA := reflAlbedo_white_le h μ α hμ hμ1 hα hα1
  have hB := reflAlbedo_black_le h μ α hμ hμ1 hα hα1
  unfold rawUpper
  nlinarith [mul_le_mul_of_nonneg_left hA h0, mul_le_mul_of_nonneg_left hB (sub_nonneg.2 h1)]

theorem previousPass_nonneg (α f0 μ : ℝ) : 0 ≤ previousPass α f0 μ := le_max_left _ _

/-- LightRT's `previous` respects the layer budget: the guard closes it below `μ = 1/64`, where
nothing is certified, and `raw` bounds the albedo above. -/
theorem previous_budget (h : ReflBoundCertificates) (μ α f0 : ℝ) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hα : 1/64 ≤ α) (hα1 : α ≤ 1) (h0 : 0 ≤ f0) (h1 : f0 ≤ 1) :
    reflAlbedo μ α f0 + previousPass α f0 μ ≤ 1 := by
  have hu := (reflAlbedo_unit μ α f0 hμ0 hμ1 h0 h1).2
  unfold previousPass
  rw [add_max]
  refine max_le (by linarith) ?_
  by_cases hμ : 1/64 ≤ μ
  · linarith [le_max_right (9 - 512 * μ) (rawUpper α f0 μ),
      reflAlbedo_le_rawUpper h μ α f0 hμ hμ1 hα hα1 h0 h1]
  · linarith [le_max_left (9 - 512 * μ) (rawUpper α f0 μ), not_le.mp hμ]

/-- `lbs_strip_pass` keeps the layer within one unit whenever the pass it is given does. -/
theorem stripPassC_budget (hs : StripCertificates) (h : ReflBoundCertificates) (μ α f0 pass : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hα : 1/64 ≤ α) (hα1 : α ≤ 1) (h0 : 0 ≤ f0) (h1 : f0 ≤ 1)
    (hp : reflAlbedo μ α f0 + pass ≤ 1) :
    reflAlbedo μ α f0 + stripPassC α f0 μ pass ≤ 1 := by
  have hprev := previous_budget h μ α f0 hμ0 hμ1 hα hα1 h0 h1
  unfold stripPassC
  split_ifs with c1 c2 c3 c4
  · exact hp
  · exact hp
  · exact strip_direct_budget hs μ α f0 (not_lt.mp c1) (by linarith [c3.2]) hα hα1 h0 h1
  · rw [add_max]
    exact max_le hprev (strip_ext_budget hs μ α f0 (not_lt.mp c1) c4.2 hα c4.1 h0 h1)
  · have hlt : μ < 1/32 := by
      by_contra hc
      exact c2 ⟨c4, not_lt.mp hc⟩
    exact strip_budget hs μ α f0 (not_lt.mp c1) hlt.le hα hα1 h0 h1 hprev

theorem stripPassC_nonneg (μ α f0 pass : ℝ) (hα : 0 ≤ α) (h1 : f0 ≤ 1) (hp : 0 ≤ pass) :
    0 ≤ stripPassC α f0 μ pass := by
  have hstrip : 0 ≤ (1 - f0) * (4 * α / (1 + 4 * α)) :=
    mul_nonneg (by linarith) (by positivity)
  unfold stripPassC
  split_ifs
  · exact hp
  · exact hp
  · exact hstrip
  · exact le_max_of_le_left (previousPass_nonneg _ _ _)
  · exact le_max_of_le_left (previousPass_nonneg _ _ _)

/-- The coat's reflection and what it passes share one unit, on every branch. -/
theorem coatSkinThrough_budget (hs : StripCertificates) (h : ReflBoundCertificates)
    (μ α f0 w tint : ℝ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hα : 1/64 ≤ α) (hα1 : α ≤ 1)
    (h0 : 0 ≤ f0) (h1 : f0 ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 ≤ tint) (ht1 : tint ≤ 1) :
    0 ≤ coatSkinThrough α f0 w tint μ ∧
      w * reflAlbedo μ α f0 + coatSkinThrough α f0 w tint μ ≤ 1 := by
  have hr := reflAlbedo_unit μ α f0 hμ0 hμ1 h0 h1
  have hU := reflAlbedo_le_albedoUpper h μ α f0 hμ0 hμ1 h0 h1
  have key : ∀ X : ℝ, 0 ≤ X → w * reflAlbedo μ α f0 + X ≤ 1 →
      0 ≤ tint * X ∧ w * reflAlbedo μ α f0 + tint * X ≤ 1 := fun X hX hb =>
    ⟨mul_nonneg ht0 hX, by nlinarith⟩
  have hwr : w * reflAlbedo μ α f0 ≤ 1 := by nlinarith [hr.1, hr.2]
  unfold coatSkinThrough
  split_ifs with c
  · refine key _ (le_max_left _ _) ?_
    rw [add_max]
    exact max_le (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hU hw0])
  · have hp : reflAlbedo μ α f0 + max 0 (1 - albedoUpper α f0 μ) ≤ 1 := by
      rw [add_max]
      exact max_le (by linarith [hr.2]) (by linarith)
    have hP := stripPassC_budget hs h μ α f0 _ hμ0 hμ1 hα hα1 h0 h1 hp
    have hP0 := stripPassC_nonneg μ α f0 _ (by linarith) h1
      (le_max_left 0 (1 - albedoUpper α f0 μ))
    exact key _ (by nlinarith) (by nlinarith [mul_le_mul_of_nonneg_left hP hw0])

theorem coatSkinThrough_unit (hs : StripCertificates) (h : ReflBoundCertificates)
    (μ α f0 w tint : ℝ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hα : 1/64 ≤ α) (hα1 : α ≤ 1)
    (h0 : 0 ≤ f0) (h1 : f0 ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 ≤ tint) (ht1 : tint ≤ 1) :
    coatSkinThrough α f0 w tint μ ∈ Set.Icc (0:ℝ) 1 := by
  have hb := coatSkinThrough_budget hs h μ α f0 w tint hμ0 hμ1 hα hα1 h0 h1 hw0 hw1 ht0 ht1
  have hr := (reflAlbedo_unit μ α f0 hμ0 hμ1 h0 h1).1
  exact ⟨hb.1, by nlinarith [mul_nonneg hw0 hr]⟩

/-- SPEC: LightRT lightbsdf.h lb_schlick — `F0 + (1 - F0)(1 - μ)^5`. -/
noncomputable def schlickR (f0 μ : ℝ) : ℝ := f0 + (1 - f0) * (1 - μ)^5

/-- SPEC: LightRT lightbsdf_wave.h lbs_wave_terms_prepared — the mirror mass `d` (outgoing) and
`di` (incoming): `min(b, w F exp(-(2 k σ μ)²))`. -/
noncomputable def coherentMass (b w f0 κ μ : ℝ) : ℝ :=
  min b (w * schlickR f0 μ * Real.exp (-(2 * κ * μ)^2))

theorem coherentMass_le (b w f0 κ μ : ℝ) : coherentMass b w f0 κ μ ≤ b := min_le_left _ _

theorem coherentMass_nonneg (b w f0 κ μ : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (h0 : 0 ≤ f0)
    (h1 : f0 ≤ 1) (hμ1 : μ ≤ 1) : 0 ≤ coherentMass b w f0 κ μ := by
  have : 0 ≤ schlickR f0 μ :=
    add_nonneg h0 (mul_nonneg (by linarith) (pow_nonneg (by linarith) 5))
  unfold coherentMass
  exact le_min hb (by positivity)

/-- SPEC: LightRT lightbsdf_wave.h lbs_wave_terms_prepared — incoming cosine at tangent `p`. -/
noncomputable def tangentCos (p : ℝ × ℝ) : ℝ := Real.sqrt (1 - p.1^2 - p.2^2)

/-- SPEC: LightRT lightbsdf_wave.h lbs_wave_budget. -/
noncomputable def coatWaveBudgetC (α f0 w tint μ : ℝ) : ℝ :=
  runtimeCoatWaveBudget w (albedoUpper α f0 μ) (coatSkinThrough α f0 w tint μ)

/-- SPEC: LightRT lightbsdf_wave.h lbs_wave_terms_prepared — `raw`: `w F(v·h) (1 - e^{-g})`. The
half-vector cosine `vh` is `lb_clamp01`ed. -/
noncomputable def rawTerm (w f0 κ μ : ℝ) (v : ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  let z := μ + tangentCos p
  let vh := clamp01 ((v.1 * (v.1 + p.1) + v.2 * (v.2 + p.2) + μ * z) /
    Real.sqrt ((v.1 + p.1)^2 + (v.2 + p.2)^2 + z^2))
  w * schlickR f0 vh * (1 - Real.exp (-(κ * z)^2))

/-- The capped continuous amplitude, `fminf(raw, fminf(b - d, bi - di))`. -/
noncomputable def waveAmplitude (α f0 w tint κ μ : ℝ) (v p : ℝ × ℝ) : ℝ :=
  min (rawTerm w f0 κ μ v p)
    (min (coatWaveBudgetC α f0 w tint μ - coherentMass (coatWaveBudgetC α f0 w tint μ) w f0 κ μ)
      (coatWaveBudgetC α f0 w tint (tangentCos p) -
        coherentMass (coatWaveBudgetC α f0 w tint (tangentCos p)) w f0 κ (tangentCos p)))

/-- The KC3 projected density at offset `q` from the mirror tangent `-v`. -/
noncomputable def kcDensity (s : ℝ) (q : ℝ × ℝ) : ℝ :=
  s^2 / (Real.pi * (1+s^2*(q.1^2+q.2^2))^2)

theorem kcDensity_nonneg (s : ℝ) (q : ℝ × ℝ) : 0 ≤ kcDensity s q := by
  unfold kcDensity; positivity

theorem kcDensity_integrable (s : ℝ) (hs : 0 < s) : Integrable (kcDensity s) := by
  refine Integrable.of_integral_ne_zero ?_
  have h : ∫ q, kcDensity s q = 1 := projectedDensity_mass s hs
  rw [h]; norm_num

theorem tangentCos_unit (p : ℝ × ℝ) : tangentCos p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])⟩

theorem coatWaveBudgetC_unit (α f0 w tint μ : ℝ) :
    coatWaveBudgetC α f0 w tint μ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨clamp01_nonneg _, clamp01_le_one _⟩

/-- The capped amplitude is a number in `[0, 1]` for every pair of directions. -/
theorem waveAmplitude_unit (α f0 w tint κ μ : ℝ) (v p : ℝ × ℝ) (h0 : 0 ≤ f0) (h1 : f0 ≤ 1)
    (hw0 : 0 ≤ w) (hμ1 : μ ≤ 1) : waveAmplitude α f0 w tint κ μ v p ∈ Set.Icc (0:ℝ) 1 := by
  have hb := coatWaveBudgetC_unit α f0 w tint μ
  have hd := coherentMass_nonneg (coatWaveBudgetC α f0 w tint μ) w f0 κ μ hb.1 hw0 h0 h1 hμ1
  constructor
  · refine le_min ?_ (le_min (sub_nonneg.2 (coherentMass_le _ _ _ _ _))
      (sub_nonneg.2 (coherentMass_le _ _ _ _ _)))
    unfold rawTerm
    refine mul_nonneg (mul_nonneg hw0 ?_) (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_))
    · exact add_nonneg h0 (mul_nonneg (by linarith)
        (pow_nonneg (sub_nonneg.2 (clamp01_le_one _)) 5))
    · exact neg_nonpos.2 (sq_nonneg _)
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    linarith [hb.2]

theorem measurable_clamp01 : Measurable clamp01 := by
  unfold clamp01; fun_prop

theorem measurable_albedoUpper (α f0 : ℝ) : Measurable (albedoUpper α f0) := by
  unfold albedoUpper ramp aUpper bUpper bCorner clamp01
  split_ifs <;> fun_prop

theorem measurable_previousPass (α f0 : ℝ) : Measurable (previousPass α f0) := by
  unfold previousPass rawUpper aUpper bUpper bCorner
  fun_prop

theorem measurable_coatSkinThrough (α f0 w tint : ℝ) :
    Measurable (coatSkinThrough α f0 w tint) := by
  have hU := measurable_albedoUpper α f0
  have hP := measurable_previousPass α f0
  have lt (c : ℝ) : MeasurableSet {μ : ℝ | μ < c} := measurableSet_Iio
  have le (c : ℝ) : MeasurableSet {μ : ℝ | μ ≤ c} := measurableSet_Iic
  have ge (c : ℝ) : MeasurableSet {μ : ℝ | c ≤ μ} := measurableSet_Ici
  have ext : MeasurableSet {μ : ℝ | α < 5/64 ∧ μ ≤ 11/128} := (MeasurableSet.const _).inter (le _)
  have hS : Measurable (fun μ => stripPassC α f0 μ (max 0 (1 - albedoUpper α f0 μ))) := by
    unfold stripPassC
    refine Measurable.ite (lt _) (by fun_prop) ?_
    refine Measurable.ite (ext.compl.inter (ge _)) (by fun_prop) ?_
    refine Measurable.ite (ext.compl.inter (le _)) (by fun_prop) ?_
    exact Measurable.ite ext (by fun_prop) (by fun_prop)
  unfold coatSkinThrough
  exact Measurable.ite ((lt _).union (ext.compl.inter (ge _))) (by fun_prop) (by fun_prop)

theorem measurable_waveAmplitude (α f0 w tint κ μ : ℝ) (v : ℝ × ℝ) :
    Measurable (waveAmplitude α f0 w tint κ μ v) := by
  have hc : Measurable tangentCos := by unfold tangentCos; fun_prop
  have hB : Measurable (coatWaveBudgetC α f0 w tint) := by
    have hU := measurable_albedoUpper α f0
    have hT := measurable_coatSkinThrough α f0 w tint
    unfold coatWaveBudgetC runtimeCoatWaveBudget
    exact measurable_clamp01.comp (by fun_prop)
  have hBp := hB.comp hc
  simp only [Function.comp_def] at hBp
  have hcl := measurable_clamp01
  unfold waveAmplitude rawTerm coherentMass schlickR
  fun_prop

/-- The wave term is integrable over any accepted set of tangents: a measurable amplitude in
`[0, 1]` times an integrable density. -/
theorem waveIntegrand_integrable (s : ℝ) (hs : 0 < s) (accepted : Set (ℝ × ℝ))
    (α f0 w tint κ μ : ℝ) (v : ℝ × ℝ) (h0 : 0 ≤ f0) (h1 : f0 ≤ 1) (hw0 : 0 ≤ w) (hμ1 : μ ≤ 1) :
    Integrable (fun q => kcDensity s q * waveAmplitude α f0 w tint κ μ v (q - v))
      (volume.restrict accepted) := by
  have hm : Measurable (fun q : ℝ × ℝ => waveAmplitude α f0 w tint κ μ v (q - v)) :=
    (measurable_waveAmplitude α f0 w tint κ μ v).comp (measurable_id.sub_const v)
  refine Integrable.mul_bdd (c := 1) (kcDensity_integrable s hs).restrict
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  have := waveAmplitude_unit α f0 w tint κ μ v (q - v) h0 h1 hw0 hμ1
  rw [Real.norm_of_nonneg this.1]
  exact this.2

/-- SPEC: LightRT lightbsdf_wave.h lbs_wave_terms_prepared, coat lane, as an energy balance.
EXT-SUPPORT: EXT-006 — for every `0 < μ ≤ 1` the blend of the ordinary coat (weight `1 - t`) and
the wave coat (mirror mass plus the capped KC3 integral, weight `t`), plus all the light the coat
passes to a skin of albedo at most one, is at most one. `κ` is `k σ`, `s` is `L/λ`, `v` the
outgoing tangent, `q` the offset from the mirror. -/
theorem waveCoat_runtime_energy (hs : StripCertificates) (h : ReflBoundCertificates)
    (s : ℝ) (hs0 : 0 < s) (accepted : Set (ℝ × ℝ)) (v : ℝ × ℝ)
    (μ α f0 w tint κ t skinAlbedo : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hα : 1/64 ≤ α) (hα1 : α ≤ 1) (h0 : 0 ≤ f0) (h1 : f0 ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 ≤ tint) (ht1 : tint ≤ 1)
    (hm0 : 0 ≤ t) (hm1 : t ≤ 1) (ha1 : skinAlbedo ≤ 1) :
    (1 - t) * (w * reflAlbedo μ α f0) +
      t * (coherentMass (coatWaveBudgetC α f0 w tint μ) w f0 κ μ +
        ∫ q in accepted, kcDensity s q * waveAmplitude α f0 w tint κ μ v (q - v)) +
      coatSkinThrough α f0 w tint μ * skinAlbedo ≤ 1 := by
  have hb := coatSkinThrough_budget hs h μ α f0 w tint hμ0 hμ1 hα hα1 h0 h1 hw0 hw1 ht0 ht1
  have hu := coatSkinThrough_unit hs h μ α f0 w tint hμ0 hμ1 hα hα1 h0 h1 hw0 hw1 ht0 ht1
  have hU0 : 0 ≤ albedoUpper α f0 μ :=
    (reflAlbedo_unit μ α f0 hμ0 hμ1 h0 h1).1.trans (reflAlbedo_le_albedoUpper h μ α f0 hμ0 hμ1 h0 h1)
  have hU1 : albedoUpper α f0 μ ≤ 1 := by
    unfold albedoUpper; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hwave := projectedRuntimeCoatedEnergy s hs0 accepted
    (fun q => rawTerm w f0 κ μ v (q - v))
    (fun q => coatWaveBudgetC α f0 w tint (tangentCos (q - v)) -
      coherentMass (coatWaveBudgetC α f0 w tint (tangentCos (q - v))) w f0 κ (tangentCos (q - v)))
    w (albedoUpper α f0 μ) (coatSkinThrough α f0 w tint μ) skinAlbedo
    (coherentMass (coatWaveBudgetC α f0 w tint μ) w f0 κ μ)
    hw0 hw1 hU0 hU1 hu.1 hu.2 ha1 (coherentMass_le _ _ _ _ _)
    (kcDensity_integrable s hs0).restrict
    (waveIntegrand_integrable s hs0 accepted α f0 w tint κ μ v h0 h1 hw0 hμ1)
  change coherentMass (coatWaveBudgetC α f0 w tint μ) w f0 κ μ +
    (∫ q in accepted, kcDensity s q * waveAmplitude α f0 w tint κ μ v (q - v)) +
    coatSkinThrough α f0 w tint μ * skinAlbedo ≤ 1 at hwave
  have hold : w * reflAlbedo μ α f0 + coatSkinThrough α f0 w tint μ * skinAlbedo ≤ 1 := by
    nlinarith [hb.2, mul_le_mul_of_nonneg_left ha1 hb.1]
  nlinarith [mul_le_mul_of_nonneg_left hold (sub_nonneg.2 hm1),
    mul_le_mul_of_nonneg_left hwave hm0]

/-- The capped amplitude is reciprocal: swapping the directions leaves it unchanged. -/
theorem waveAmplitude_swap (α f0 w tint κ : ℝ) (v p : ℝ × ℝ)
    (hv : v.1^2 + v.2^2 ≤ 1) (hp : p.1^2 + p.2^2 ≤ 1) :
    waveAmplitude α f0 w tint κ (tangentCos v) v p =
      waveAmplitude α f0 w tint κ (tangentCos p) p v := by
  have hv2 : tangentCos v ^ 2 = 1 - v.1^2 - v.2^2 := Real.sq_sqrt (by linarith)
  have hp2 : tangentCos p ^ 2 = 1 - p.1^2 - p.2^2 := Real.sq_sqrt (by linarith)
  have hraw : rawTerm w f0 κ (tangentCos v) v p = rawTerm w f0 κ (tangentCos p) p v := by
    have hnum : v.1 * (p.1 + v.1) + v.2 * (p.2 + v.2) + tangentCos v * (tangentCos p + tangentCos v)
        = p.1 * (p.1 + v.1) + p.2 * (p.2 + v.2) + tangentCos p * (tangentCos p + tangentCos v) := by
      nlinarith
    unfold rawTerm
    simp only [add_comm (tangentCos v) (tangentCos p), add_comm v.1 p.1, add_comm v.2 p.2]
    rw [hnum]
  unfold waveAmplitude
  rw [hraw, min_comm (coatWaveBudgetC α f0 w tint (tangentCos v) - _)]

end MtlxSpec.LightBsdfWave
