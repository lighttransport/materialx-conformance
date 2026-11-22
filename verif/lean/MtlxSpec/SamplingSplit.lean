import MtlxSpec.SamplingEnergy
import MtlxSpec.LobeErrorIntegral
import MtlxSpec.SamplingWeightErr

/-
# Sampling-path energy from a good/bad split

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

This module turns the sampling-path energy claim into a statement with exactly **one**
non-structural hypothesis: the error-weighted mass of the bad set,

    `∫_{Gᶜ} (1+u)·f ≤ β_bad`,

where `f` is the ideal VNDF lobe power and `G` the good set `{oh ≥ 1/2} ∩ {nl ≥ 1/16}`.
On `G` the error is the proved absolute constant `1/1600` (`SamplingWeightErr.goodSet_weight_err`);
off `G` the error is the coarse range bound `(1+u)·f` (both weights lie in `[0, 1+u]`).

`integral_error_split_const` is the measure-theoretic step (it is the absolute-error analogue of
`integral_float_error`); `sampling_energy_of_split_bound` is the final assembly.

**Important distinction.**  The quadrature value `6.96e-4` reported by
`scripts/lobe-error/domain_table.py` (`ABS=1`, `α = 0.15`, `μ = 1/16`) is the **total** absolute
error integral `ρ̄R·R + ρ̄T·T + β`, not the bad-set mass `β`.  The lobe-weighted mass of
`{oh < 1/2}` is larger than `0.5`, so `hbetaBadMass` below is *not* discharged by that quadrature
value.  For the statement that matches the measurement, use
`sampling_energy_alpha015_measured`, whose single hypothesis is a bound on the total absolute
error integral.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Real

/-- **Absolute-error split over a good/bad partition.**  On the measurable set `G` the error is
bounded by the constant `eg`; off it by `M`.  Then the albedo-level error is at most
`eg · μ(G) + ∫_{Gᶜ} M`.  This is the constant-on-`G` companion of `integral_float_error`. -/
theorem integral_error_split_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh M : Ω → ℝ} {G : Set Ω} {eg : ℝ}
    (hG : MeasurableSet G)
    (hf : Integrable f μ) (hfh : Integrable fh μ) (hM : Integrable M μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ eg)
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ M x) :
    |(∫ x, fh x ∂μ) - ∫ x, f x ∂μ| ≤ eg * (μ G).toReal + ∫ x in Gᶜ, M x ∂μ := by
  have hGc : MeasurableSet Gᶜ := hG.compl
  have hconst : Integrable (G.indicator fun _ : Ω => eg) μ :=
    (integrable_const eg).indicator hG
  have hind : Integrable (Gᶜ.indicator M) μ := hM.indicator hGc
  have hpt : ∀ x, |fh x - f x| ≤ G.indicator (fun _ : Ω => eg) x + Gᶜ.indicator M x := by
    intro x
    by_cases hx : x ∈ G
    · have h0 : Gᶜ.indicator M x = 0 := Set.indicator_of_notMem (by simpa using hx) _
      have h1 : G.indicator (fun _ : Ω => eg) x = eg := Set.indicator_of_mem hx _
      rw [h0, h1, add_zero]
      exact hgood x hx
    · have h0 : G.indicator (fun _ : Ω => eg) x = 0 := Set.indicator_of_notMem hx _
      have h1 : Gᶜ.indicator M x = M x := Set.indicator_of_mem (by simpa using hx) _
      rw [h0, h1, zero_add]
      exact hbad x hx
  have hsub : Integrable (fun x => fh x - f x) μ := hfh.sub hf
  calc |(∫ x, fh x ∂μ) - ∫ x, f x ∂μ| = |∫ x, (fh x - f x) ∂μ| := by
        rw [integral_sub hfh hf]
    _ = ‖∫ x, (fh x - f x) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖fh x - f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (G.indicator (fun _ : Ω => eg) x + Gᶜ.indicator M x) ∂μ := by
        apply integral_mono hsub.norm (hconst.add hind)
        intro x; simpa [Real.norm_eq_abs] using hpt x
    _ = eg * (μ G).toReal + ∫ x in Gᶜ, M x ∂μ := by
        rw [integral_add hconst hind, integral_indicator hG, integral_indicator hGc,
          setIntegral_const, smul_eq_mul, mul_comm]
        rfl

/-- The good-set measure factor is at most one for a probability measure. -/
theorem measureReal_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : Set Ω) : (μ G).toReal ≤ 1 := by
  have hle : μ G ≤ μ Set.univ := measure_mono (Set.subset_univ G)
  have h := ENNReal.toReal_mono (measure_ne_top μ _) hle
  simpa using h

/-- **Sampling-path energy from a good/bad split.**  With the good-set absolute error `eg` and
the error-weighted bad-set mass `β_bad`, the conservative-mode result is at most one if
`u·up + (1+u)·(eg + β_bad) ≤ δ`.

The only non-structural hypothesis is `hbetaBad`; everything else is either a range fact or the
`Fl` rounding model.  `hbad` is the standard off-good-set range bound: both the exact and the
float sample weight lie in `[0, 1+u]`, so the error is at most `(1+u)` times the lobe power. -/
theorem sampling_energy_of_split_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh : Ω → ℝ} {G : Set Ω} {eg betaBad up δ u v : ℝ}
    (hG : MeasurableSet G) (hu : 0 ≤ u) (heg : 0 ≤ eg) (hbetaBad : 0 ≤ betaBad)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ eg)
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ (1 + u) * f x)
    (hbetaBadMass : ∫ x in Gᶜ, (1 + u) * f x ∂μ ≤ betaBad)
    (hE : ∫ x, f x ∂μ ≤ up) (hp : 0 < up + δ) (hcap : up + δ ≤ 1)
    (hv : Fl u (AlbedoTableCert.scale up δ * ∫ x, fh x ∂μ) v)
    (hbudget : u * (1 + 0) * up + (1 + u) * (eg + betaBad) ≤ δ) :
    v ≤ 1 := by
  have hM : Integrable (fun x => (1 + u) * f x) μ := hf.const_mul _
  have hsplit := integral_error_split_const μ hG hf hfh hM hgood hbad
  have hμG := measureReal_le_one μ G
  have hge : (0 : ℝ) ≤ eg := heg
  have hsum : |(∫ x, fh x ∂μ) - ∫ x, f x ∂μ| ≤ eg + betaBad := by
    nlinarith [hsplit, hbetaBadMass, hμG, hge]
  have hR : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
  have hv' : Fl u (AlbedoTableCert.scale up δ * (∫ x, fh x ∂μ + 0)) v := by simpa using hv
  exact conservative_le_one_additive (R := ∫ x, f x ∂μ) (T := 0) (Rh := ∫ x, fh x ∂μ) (Th := 0)
    (up := up) (δ := δ) (u := u) (ρ := 0) (β := eg + betaBad) (v := v)
    hR le_rfl (by simpa using hE) hp hcap hu (le_refl 0) (by positivity) (by simpa using hsum)
    hv' (by simpa using hbudget)

/-- The `α = 0.15` budget check: `1/1600` good-set error plus `7/10000` bad-set mass fits the
`3/2000` reserve with `up = 1 - 3/2000`. -/
theorem sampling_budget_alpha015_split :
    ((2 : ℝ)⁻¹ ^ 24) * (1 + 0) * (1 - 3 / 2000) +
        (1 + (2 : ℝ)⁻¹ ^ 24) * (1 / 1600 + 7 / 10000) ≤ 3 / 2000 := by
  norm_num

/-- **Concrete `α = 0.15` sampling-path energy from a good/bad split.**  Given the good-set
pointwise bound `1/1600` and a bad-set weighted mass `7/10000`, the conservative-mode albedo is
at most one.  `hbetaBadMass` is the single non-structural hypothesis; unlike the quadrature value
`6.96e-4` it is **not** measured by `domain_table.py` (which bounds the total error integral).
-/
theorem sampling_energy_alpha015_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ (1 / 1600 : ℝ))
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * f x)
    (hbetaBadMass : ∫ x in Gᶜ, (1 + (2 : ℝ)⁻¹ ^ 24) * f x ∂μ ≤ 7 / 10000)
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 := by
  exact sampling_energy_of_split_bound μ hG (by positivity) (by norm_num) (by norm_num)
    hf0 hf hfh hgood hbad hbetaBadMass hE (by norm_num) (by norm_num) hv
    sampling_budget_alpha015_split


/-- **Energy from the measured absolute-error integral.**  `6.96e-4` from
`scripts/lobe-error/domain_table.py` (`ABS=1`, `α = 0.15`, `μ = 1/16`) is the *total* absolute
error `ρ̄R·R + ρ̄T·T + β`, so the matching Lean hypothesis is a bound on the integral itself,
rounded up to `7/10000`.  This theorem is the honest single-hypothesis statement of the
`α = 0.15` energy result; the value remains numerical (quadrature), not proved in Lean. -/
theorem sampling_energy_alpha015_measured {R T Rh Th v : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hE : R + T ≤ 1 - 3 / 2000)
    (herr : |(Rh + Th) - (R + T)| ≤ (7 / 10000 : ℝ))
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * (Rh + Th)) v) :
    v ≤ 1 := by
  have hbudget : ((2 : ℝ)⁻¹ ^ 24) * (1 + 0) * (1 - 3 / 2000) +
      (1 + (2 : ℝ)⁻¹ ^ 24) * (7 / 10000 : ℝ) ≤ 3 / 2000 := by
    norm_num
  exact MtlxSpec.LobeError.sampling_energy_of_error_integral (up := 1 - 3 / 2000) (δ := 3 / 2000)
    (u := (2 : ℝ)⁻¹ ^ 24) (beta := 7 / 10000) (a := (2 : ℝ) / 3) (nv := (1 : ℝ) / 16)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) hR hT hE
    (by norm_num) (by norm_num) herr hv hbudget

end MtlxSpec.LobeError
