import HairSpec.Attenuation

/-!
# LightHairBSDF: pigments, medulla extinction and the scattered lobe

EXT-SUPPORT: EXT-005 — the biophysical spectral hair BSDF of LightRT `common/light_hair_spectral.hh`
(lightusd-assets `hair/`, `materialx/lighttransport/1.0/light_hair_bsdf.mtlx`).

At one wavelength the fiber absorbs `σ_a = c_eu E + c_ph P + dye`. One internal pass crosses cortex, medulla
and cortex segments; each scatters `s = μ_s / μ_t (1 - e^{-μ_t ℓ})` of what reaches it and transmits
`T = e^{-μ_t ℓ}`. The pass transmits `t = T₁ T₂ T₃` and scatters `σ = s₁ + T₁ s₂ + T₁ T₂ s₃`. The lobes are
Chiang's attenuations at `t` (`hairAttenuation`). The scattered lobe takes the intercepted light
`(1 - f) σ / (1 - f t)` (each pass enters with `(1 - f) (f t)^k`) times escape probabilities in `[0, 1]`.

Theorems:
- `light_hair_energy`: the five lobes never exceed the incident energy, for any escape probabilities
  in `[0, 1]`.
- `pass_budget`: `σ + t ≤ 1` for every pass.
- `pade_mem`, `rhoMedulla_mem`: the fitted escape factors lie in `[0, 1]`.
- `sigmaA_mono_eu`, `sigmaA_mono_ph`, `sigmaA_nonneg`: pigment monotonicity.
- Limits: `no_scatterers` (Chiang, no scattered lobe) and `opaque_no_scatter` (only R remains).

No `sorry`, no project axioms, no `native_decide`.
-/

namespace HairSpec.LightHair

open Real

/-- Absorption per fiber radius at one wavelength, from the pigment spectra `E`, `P` (values there) and a
dye. -/
noncomputable def sigmaA (ceu cph E P dye : ℝ) : ℝ := ceu * E + cph * P + dye

theorem sigmaA_nonneg {ceu cph E P dye : ℝ} (h1 : 0 ≤ ceu) (h2 : 0 ≤ cph) (h3 : 0 ≤ E) (h4 : 0 ≤ P)
    (h5 : 0 ≤ dye) : 0 ≤ sigmaA ceu cph E P dye := by unfold sigmaA; positivity

theorem sigmaA_mono_eu {ceu ceu' cph E P dye : ℝ} (hE : 0 ≤ E) (h : ceu ≤ ceu') :
    sigmaA ceu cph E P dye ≤ sigmaA ceu' cph E P dye := by
  unfold sigmaA; nlinarith

theorem sigmaA_mono_ph {ceu cph cph' E P dye : ℝ} (hP : 0 ≤ P) (h : cph ≤ cph') :
    sigmaA ceu cph E P dye ≤ sigmaA ceu cph' E P dye := by
  unfold sigmaA; nlinarith

/-- One segment: transmitted part `e^{-μ_t ℓ}`. -/
noncomputable def segT (mus mua len : ℝ) : ℝ := exp (-(mus + mua) * len)

/-- One segment: scattered part `μ_s / μ_t (1 - e^{-μ_t ℓ})` (0 without extinction). -/
noncomputable def segS (mus mua len : ℝ) : ℝ :=
  if mus + mua = 0 then 0 else mus / (mus + mua) * (1 - segT mus mua len)

theorem segT_mem {mus mua len : ℝ} (h1 : 0 ≤ mus) (h2 : 0 ≤ mua) (h3 : 0 ≤ len) :
    0 ≤ segT mus mua len ∧ segT mus mua len ≤ 1 := by
  unfold segT
  refine ⟨(exp_pos _).le, ?_⟩
  rw [exp_le_one_iff]; nlinarith

theorem segS_nonneg {mus mua len : ℝ} (h1 : 0 ≤ mus) (h2 : 0 ≤ mua) (h3 : 0 ≤ len) :
    0 ≤ segS mus mua len := by
  unfold segS
  split_ifs with h
  · exact le_rfl
  · have := (segT_mem h1 h2 h3).2
    have : 0 < mus + mua := lt_of_le_of_ne (by linarith) (Ne.symm h)
    apply mul_nonneg (div_nonneg h1 this.le); linarith

/-- A segment scatters and transmits at most what reaches it. -/
theorem seg_budget {mus mua len : ℝ} (h1 : 0 ≤ mus) (h2 : 0 ≤ mua) (h3 : 0 ≤ len) :
    segS mus mua len + segT mus mua len ≤ 1 := by
  have hT := segT_mem h1 h2 h3
  unfold segS
  split_ifs with h
  · linarith
  · have hpos : 0 < mus + mua := lt_of_le_of_ne (by linarith) (Ne.symm h)
    have hq : mus / (mus + mua) ≤ 1 := by rw [div_le_one hpos]; linarith
    nlinarith

/-- **A pass scatters and transmits at most what enters it**: `σ + t ≤ 1` for the cortex-medulla-cortex
chord. -/
theorem pass_budget {s1 T1 s2 T2 s3 T3 : ℝ} (hs1 : 0 ≤ s1) (hT1 : 0 ≤ T1) (hs2 : 0 ≤ s2) (hT2 : 0 ≤ T2)
    (hs3 : 0 ≤ s3) (hT3 : 0 ≤ T3) (b1 : s1 + T1 ≤ 1) (b2 : s2 + T2 ≤ 1) (b3 : s3 + T3 ≤ 1) :
    (s1 + T1 * s2 + T1 * T2 * s3) + T1 * T2 * T3 ≤ 1 := by
  have e : s1 + T1 * s2 + T1 * T2 * s3 + T1 * T2 * T3 = s1 + T1 * (s2 + T2 * (s3 + T3)) := by ring
  rw [e]
  have h3 : T2 * (s3 + T3) ≤ T2 := by nlinarith
  have h2 : s2 + T2 * (s3 + T3) ≤ 1 := by linarith
  have h1 : T1 * (s2 + T2 * (s3 + T3)) ≤ T1 := by nlinarith [mul_nonneg hT2 (add_nonneg hs3 hT3)]
  linarith

/-- The intercepted light of the scattered lobe, `(1 - f) σ / (1 - f t)`. -/
noncomputable def intercepted (f t σ : ℝ) : ℝ := (1 - f) * σ / (1 - f * t)

/-- **Energy of LightHairBSDF**: Chiang's four lobes at the pass transmittance `t` plus the scattered
lobe, the medulla and cortex parts of the intercepted light times escape probabilities in `[0, 1]`, carry
at most the incident energy. -/
theorem light_hair_energy {f t σm σc ρm ρc : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (ht0 : 0 ≤ t)
    (hσm : 0 ≤ σm) (hσc : 0 ≤ σc) (hbud : σm + σc + t ≤ 1) (hden : 0 < 1 - f * t)
    (hm0 : 0 ≤ ρm) (hm1 : ρm ≤ 1) (hc0 : 0 ≤ ρc) (hc1 : ρc ≤ 1) :
    (lobes.map (fun p => hairAttenuation p f t)).sum + ρm * intercepted f t σm + ρc * intercepted f t σc
      ≤ 1 := by
  rw [hairAttenuation_sum f t (ne_of_gt hden)]
  unfold intercepted
  have h1f : 0 ≤ 1 - f := by linarith
  have im : 0 ≤ (1 - f) * σm / (1 - f * t) := div_nonneg (mul_nonneg h1f hσm) hden.le
  have ic : 0 ≤ (1 - f) * σc / (1 - f * t) := div_nonneg (mul_nonneg h1f hσc) hden.le
  have bm : ρm * ((1 - f) * σm / (1 - f * t)) ≤ (1 - f) * σm / (1 - f * t) := by nlinarith
  have bc : ρc * ((1 - f) * σc / (1 - f * t)) ≤ (1 - f) * σc / (1 - f * t) := by nlinarith
  have key : f + (1 - f) ^ 2 * t / (1 - f * t) + (1 - f) * σm / (1 - f * t) + (1 - f) * σc / (1 - f * t)
      ≤ 1 := by
    have e : f + (1 - f) ^ 2 * t / (1 - f * t) + (1 - f) * σm / (1 - f * t) + (1 - f) * σc / (1 - f * t)
        = f + (1 - f) * (((1 - f) * t + σm + σc) / (1 - f * t)) := by field_simp; ring
    rw [e]
    have hq : ((1 - f) * t + σm + σc) / (1 - f * t) ≤ 1 := by
      rw [div_le_one hden]; nlinarith
    nlinarith
  linarith

/-- Lobe energies of an elliptical fiber: entry Fresnel `f`, internal Fresnel `f2` (raised by the
eccentricity fit, lightusd-assets `hair/reports/fit_ellipse.md`). With `f2 = f` these are `hairAttenuation`. -/
noncomputable def ellipseLobes (f f2 t : ℝ) : List ℝ :=
  [f, (1 - f) * (1 - f2) * t, (1 - f) * f2 * (1 - f2) * t ^ 2,
   (1 - f) * f2 ^ 2 * (1 - f2) * t ^ 3 / (1 - f2 * t)]

theorem ellipseLobes_round (f t : ℝ) :
    ellipseLobes f f t = lobes.map (fun p => hairAttenuation p f t) := by
  simp only [ellipseLobes, lobes, hairAttenuation, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    true_and]
  refine ⟨by ring, by ring, by ring⟩

/-- **Energy of LightHairBSDF with eccentricity**: any internal Fresnel `f2` in `[0, 1]` keeps the five lobes
within the incident energy (the scattered lobe intercepts `(1 - f) σ / (1 - f2 t)`). -/
theorem light_hair_energy_ellipse {f f2 t σm σc ρm ρc : ℝ} (_hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hg0 : 0 ≤ f2)
    (hg1 : f2 ≤ 1) (ht0 : 0 ≤ t) (hσm : 0 ≤ σm) (hσc : 0 ≤ σc) (hbud : σm + σc + t ≤ 1)
    (hden : 0 < 1 - f2 * t) (hm0 : 0 ≤ ρm) (hm1 : ρm ≤ 1) (hc0 : 0 ≤ ρc) (hc1 : ρc ≤ 1) :
    (ellipseLobes f f2 t).sum + ρm * ((1 - f) * σm / (1 - f2 * t)) + ρc * ((1 - f) * σc / (1 - f2 * t)) ≤ 1 := by
  have h1f : 0 ≤ 1 - f := by linarith
  have im : 0 ≤ (1 - f) * σm / (1 - f2 * t) := div_nonneg (mul_nonneg h1f hσm) hden.le
  have ic : 0 ≤ (1 - f) * σc / (1 - f2 * t) := div_nonneg (mul_nonneg h1f hσc) hden.le
  have bm : ρm * ((1 - f) * σm / (1 - f2 * t)) ≤ (1 - f) * σm / (1 - f2 * t) := by nlinarith
  have bc : ρc * ((1 - f) * σc / (1 - f2 * t)) ≤ (1 - f) * σc / (1 - f2 * t) := by nlinarith
  have hs : (ellipseLobes f f2 t).sum + (1 - f) * σm / (1 - f2 * t) + (1 - f) * σc / (1 - f2 * t)
      = f + (1 - f) * (((1 - f2) * t + σm + σc) / (1 - f2 * t)) := by
    simp only [ellipseLobes, List.sum_cons, List.sum_nil]
    field_simp
    ring
  have hq : ((1 - f2) * t + σm + σc) / (1 - f2 * t) ≤ 1 := by
    rw [div_le_one hden]; nlinarith
  have : f + (1 - f) * (((1 - f2) * t + σm + σc) / (1 - f2 * t)) ≤ 1 := by nlinarith
  linarith

/-- The rational Beer-Lambert stand-in of the escape fits. -/
noncomputable def pade (x : ℝ) : ℝ := 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6)

theorem pade_mem {x : ℝ} (hx : 0 ≤ x) : 0 < pade x ∧ pade x ≤ 1 := by
  unfold pade
  have h : 1 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h⟩

/-- The medulla escape probability `Pade(a₁ σ_a (1 - m) + a₂ σ_a) (1 - v) / (1 + a₃ v)` lies in `[0, 1]`. -/
theorem rhoMedulla_mem {x v a3 : ℝ} (hx : 0 ≤ x) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ha : 0 ≤ a3) :
    0 ≤ pade x * ((1 - v) / (1 + a3 * v)) ∧ pade x * ((1 - v) / (1 + a3 * v)) ≤ 1 := by
  obtain ⟨p0, p1⟩ := pade_mem hx
  have hd : 0 < 1 + a3 * v := by positivity
  have q0 : 0 ≤ (1 - v) / (1 + a3 * v) := div_nonneg (by linarith) hd.le
  have q1 : (1 - v) / (1 + a3 * v) ≤ 1 := by rw [div_le_one hd]; nlinarith
  exact ⟨mul_nonneg p0.le q0, by nlinarith⟩

/-- **No scatterers**: nothing is intercepted, so the scattered lobe vanishes and the four lobes are
chiang_hair_bsdf's at the absorption-only transmittance. -/
theorem no_scatterers (mua len : ℝ) : segS 0 mua len = 0 ∧ segT 0 mua len = exp (-mua * len) := by
  constructor
  · unfold segS; split_ifs with h
    · rfl
    · simp
  · unfold segT; ring_nf

/-- **Opaque cortex, no scattering**: with `t = 0` and nothing intercepted, only R remains. -/
theorem opaque_no_scatter (f ρm ρc : ℝ) :
    (lobes.map (fun p => hairAttenuation p f 0)).sum + ρm * intercepted f 0 0 + ρc * intercepted f 0 0 = f := by
  rw [hairAttenuation_sum f 0 (by norm_num)]
  unfold intercepted; ring

end HairSpec.LightHair
