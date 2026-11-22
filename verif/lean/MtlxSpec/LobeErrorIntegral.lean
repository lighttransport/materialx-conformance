import Mathlib
import MtlxSpec.AlbedoTableCert
import MtlxSpec.LobeErrorTotal
import MtlxSpec.LobeErrorHalf

/-!
SPEC: LightRT `--energy-mode conservative` (doc/validation/certified-albedo.md).

The link from pointwise float-lobe errors to the *albedo-level* relative error that
`conservative_le_one(_weighted)` assumes.

The exact albedos are integrals against the visible-normal probability measure `μ`
(`AlbedoTableCert.interface_albedo_le_one`): `R = ∫ F a dμ`, `T = ∫ (1 - F) b dμ`.  The float
evaluation replaces the integrand `f` by `f̂`.  On a *good set* `G` the proved pointwise bound is
relative, `|f̂ - f| ≤ ρ f`.  Off `G` (grazing directions, the total-internal-reflection sliver) there is
no relative bound, only an absolute one, `|f̂ - f| ≤ M`.  Then

    |∫ f̂ - ∫ f| ≤ ρ ∫ f + ∫_{Gᶜ} M .

`integral_float_error` is that inequality; `rel_of_integral_error` turns it into the `Rel R Rh ρ'`
form used downstream, with `ρ' = ρ + β / R` for `R ≥ Rmin`.
-/

namespace MtlxSpec.LobeError

open MeasureTheory

/-- Pointwise error `ρ f` on `G` and `M` off `G` integrates to `ρ ∫ f + ∫_{Gᶜ} M`. -/
theorem integral_float_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh M : Ω → ℝ} {G : Set Ω} {ρ : ℝ}
    (hG : MeasurableSet G) (hρ : 0 ≤ ρ)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ) (hM : Integrable M μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ ρ * f x)
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ M x) :
    |(∫ x, fh x ∂μ) - ∫ x, f x ∂μ| ≤ ρ * ∫ x, f x ∂μ + ∫ x in Gᶜ, M x ∂μ := by
  have hGc : MeasurableSet Gᶜ := hG.compl
  have hind : Integrable (Gᶜ.indicator M) μ := hM.indicator hGc
  have hpt : ∀ x, |fh x - f x| ≤ ρ * f x + Gᶜ.indicator M x := by
    intro x
    by_cases hx : x ∈ G
    · have := hgood x hx
      have h0 : Gᶜ.indicator M x = 0 := Set.indicator_of_notMem (by simpa using hx) _
      rw [h0]; linarith
    · have := hbad x hx
      have h1 : Gᶜ.indicator M x = M x := Set.indicator_of_mem (by simpa using hx) _
      have h2 : 0 ≤ ρ * f x := mul_nonneg hρ (hf0 x)
      rw [h1]; linarith
  have hsub : Integrable (fun x => fh x - f x) μ := hfh.sub hf
  calc |(∫ x, fh x ∂μ) - ∫ x, f x ∂μ| = |∫ x, (fh x - f x) ∂μ| := by
        rw [integral_sub hfh hf]
    _ = ‖∫ x, (fh x - f x) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖fh x - f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (ρ * f x + Gᶜ.indicator M x) ∂μ := by
        apply integral_mono hsub.norm ((hf.const_mul ρ).add hind)
        intro x; simpa [Real.norm_eq_abs] using hpt x
    _ = ρ * ∫ x, f x ∂μ + ∫ x in Gᶜ, M x ∂μ := by
        rw [integral_add (hf.const_mul ρ) hind, integral_const_mul, integral_indicator hGc]

/-- The integral error as a relative error on the albedo: `Rel R Rh (ρ + β/Rmin)` for `R ≥ Rmin > 0`. -/
theorem rel_of_integral_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh M : Ω → ℝ} {G : Set Ω} {ρ β Rmin : ℝ}
    (hG : MeasurableSet G) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hRmin : 0 < Rmin)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ) (hM : Integrable M μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ ρ * f x) (hbad : ∀ x ∉ G, |fh x - f x| ≤ M x)
    (hβM : ∫ x in Gᶜ, M x ∂μ ≤ β) (hR : Rmin ≤ ∫ x, f x ∂μ) :
    Rel (∫ x, f x ∂μ) (∫ x, fh x ∂μ) (ρ + β / Rmin) := by
  have h := integral_float_error μ hG hρ hf0 hf hfh hM hgood hbad
  have hR0 : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
  unfold Rel
  rw [abs_of_nonneg hR0]
  have h2 : β ≤ β / Rmin * ∫ x, f x ∂μ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hRmin]
    nlinarith [mul_le_mul_of_nonneg_left hR hβ]
  nlinarith

/-- Conservative mode never exceeds one when the lobe-sum error has a relative part `ρ` and an absolute
part `β` (the bad-set contribution of `integral_float_error`).  Budget:
`(ρ + u(1 + ρ)) up + (1 + u) β ≤ δ`. -/
theorem conservative_le_one_additive {R T Rh Th up δ u ρ β v : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hE : R + T ≤ up) (hp : 0 < up + δ) (hcap : up + δ ≤ 1)
    (hu : 0 ≤ u) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hsum : |(Rh + Th) - (R + T)| ≤ ρ * (R + T) + β)
    (hv : Fl u (AlbedoTableCert.scale up δ * (Rh + Th)) v)
    (hbudget : (ρ + u * (1 + ρ)) * up + (1 + u) * β ≤ δ) :
    v ≤ 1 := by
  have hs : AlbedoTableCert.scale up δ = 1 / (up + δ) := by
    unfold AlbedoTableCert.scale; rw [min_eq_right hcap]
  have hs0 : 0 ≤ AlbedoTableCert.scale up δ := by rw [hs]; positivity
  set s := AlbedoTableCert.scale up δ with hsdef
  have h2 := hv.abs_sub
  have hX0 : 0 ≤ R + T := add_nonneg hR hT
  have hsum' : |Rh + Th| ≤ (1 + ρ) * (R + T) + β := by
    have : |Rh + Th| ≤ |R + T| + |(Rh + Th) - (R + T)| := by
      calc |Rh + Th| = |(R + T) + ((Rh + Th) - (R + T))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg hX0] at this; nlinarith
  have hv1 : v ≤ (1 + u) * (s * |Rh + Th|) := by
    have h3 : |s * (Rh + Th)| = s * |Rh + Th| := by rw [abs_mul, abs_of_nonneg hs0]
    have : v ≤ s * (Rh + Th) + |v - s * (Rh + Th)| := by
      have := le_abs_self (v - s * (Rh + Th)); linarith
    nlinarith [le_abs_self (s * (Rh + Th))]
  have hv2 : (1 + u) * (s * |Rh + Th|) ≤ (1 + u) * (s * ((1 + ρ) * up + β)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply mul_le_mul_of_nonneg_left _ hs0
    nlinarith [mul_le_mul_of_nonneg_left hE (by linarith : (0:ℝ) ≤ 1 + ρ)]
  have hfin : (1 + u) * (s * ((1 + ρ) * up + β)) ≤ 1 := by
    rw [hs]
    rw [show (1 + u) * (1 / (up + δ) * ((1 + ρ) * up + β)) =
        ((1 + u) * ((1 + ρ) * up + β)) / (up + δ) by field_simp]
    rw [div_le_one hp]
    nlinarith
  linarith

/-- **Energy bound from lobe integrands.**  `R = ∫ fR dμ`, `T = ∫ fT dμ` are the exact reflection and
transmission albedos over the visible-normal measure; `fRh`, `fTh` are the float-evaluated integrands.
On the good set `G` the pointwise relative errors are `ρR`, `ρT`; off `G` they are bounded by `MR`, `MT`
with `∫_{Gᶜ} MR ≤ βR` and `∫_{Gᶜ} MT ≤ βT`.  With the reflection share `R ≤ λ (R + T)` and one final rounding
of the scaled sum, the conservative-mode result is at most one if
`(ρT + (ρR - ρT)⁺ λ + u (1 + ·)) up + (1 + u)(βR + βT) ≤ δ`. -/
theorem conservative_le_one_from_lobes {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {fR fRh fT fTh MR MT : Ω → ℝ} {G : Set Ω}
    {ρR ρT βR βT lam up δ u v : ℝ}
    (hG : MeasurableSet G) (hρR : 0 ≤ ρR) (hρT : 0 ≤ ρT) (hβR : 0 ≤ βR) (hβT : 0 ≤ βT)
    (hlam0 : 0 ≤ lam) (hu : 0 ≤ u)
    (hR0 : ∀ x, 0 ≤ fR x) (hT0 : ∀ x, 0 ≤ fT x)
    (hfR : Integrable fR μ) (hfRh : Integrable fRh μ) (hMR : Integrable MR μ)
    (hfT : Integrable fT μ) (hfTh : Integrable fTh μ) (hMT : Integrable MT μ)
    (hgR : ∀ x ∈ G, |fRh x - fR x| ≤ ρR * fR x) (hbR : ∀ x ∉ G, |fRh x - fR x| ≤ MR x)
    (hgT : ∀ x ∈ G, |fTh x - fT x| ≤ ρT * fT x) (hbT : ∀ x ∉ G, |fTh x - fT x| ≤ MT x)
    (hβMR : ∫ x in Gᶜ, MR x ∂μ ≤ βR) (hβMT : ∫ x in Gᶜ, MT x ∂μ ≤ βT)
    (hshare : (∫ x, fR x ∂μ) ≤ lam * ((∫ x, fR x ∂μ) + ∫ x, fT x ∂μ))
    (hE : (∫ x, fR x ∂μ) + (∫ x, fT x ∂μ) ≤ up) (hp : 0 < up + δ) (hcap : up + δ ≤ 1)
    (hv : Fl u (AlbedoTableCert.scale up δ * ((∫ x, fRh x ∂μ) + ∫ x, fTh x ∂μ)) v)
    (hbudget : ((ρT + max (ρR - ρT) 0 * lam) + u * (1 + (ρT + max (ρR - ρT) 0 * lam))) * up
        + (1 + u) * (βR + βT) ≤ δ) :
    v ≤ 1 := by
  have eR := integral_float_error μ hG hρR hR0 hfR hfRh hMR hgR hbR
  have eT := integral_float_error μ hG hρT hT0 hfT hfTh hMT hgT hbT
  have hR : 0 ≤ ∫ x, fR x ∂μ := integral_nonneg hR0
  have hT : 0 ≤ ∫ x, fT x ∂μ := integral_nonneg hT0
  have hm0 : 0 ≤ max (ρR - ρT) 0 := le_max_right _ _
  have hm : ρR - ρT ≤ max (ρR - ρT) 0 := le_max_left _ _
  set R := ∫ x, fR x ∂μ
  set T := ∫ x, fT x ∂μ
  have hsum : |((∫ x, fRh x ∂μ) + ∫ x, fTh x ∂μ) - (R + T)| ≤
      (ρT + max (ρR - ρT) 0 * lam) * (R + T) + (βR + βT) := by
    have hA : |((∫ x, fRh x ∂μ) + ∫ x, fTh x ∂μ) - (R + T)| ≤
        |(∫ x, fRh x ∂μ) - R| + |(∫ x, fTh x ∂μ) - T| := by
      have : ((∫ x, fRh x ∂μ) + ∫ x, fTh x ∂μ) - (R + T) =
          ((∫ x, fRh x ∂μ) - R) + ((∫ x, fTh x ∂μ) - T) := by ring
      rw [this]; exact abs_add_le _ _
    have h1 : ρR * R ≤ ρT * R + max (ρR - ρT) 0 * R := by
      nlinarith [mul_le_mul_of_nonneg_right hm hR]
    have h2 : max (ρR - ρT) 0 * R ≤ max (ρR - ρT) 0 * (lam * (R + T)) :=
      mul_le_mul_of_nonneg_left hshare hm0
    nlinarith
  have hρ : 0 ≤ ρT + max (ρR - ρT) 0 * lam := by positivity
  exact conservative_le_one_additive hR hT hE hp hcap hu hρ (add_nonneg hβR hβT) hsum hv
    (by nlinarith [hbudget])

/-! ### Direction-dependent relative error

The cutoff form above needs a domain on which the relative error is uniform.  It is not an albedo-level
claim: for `η = 2/3` the set `oh < 1/2` carries `12 – 20 %` of the transmission albedo (quadrature,
`doc/validation/binary32-lobe-error-2026-11-20.md`).  The relative error of the proved chain is a *function*
`ρ(x)` of the direction (it grows like `1/oh`, `1/nl`, `1/|ih|`), and what matters is its mean weighted by the
lobe.  `integral_float_error_general` allows any pointwise bound `ρ(x) f(x) + M(x)`. -/

/-- `|f̂ - f| ≤ ρ(x) f(x) + M(x)` pointwise gives `|∫f̂ - ∫f| ≤ ∫ ρ f + ∫ M`. -/
theorem integral_float_error_general {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh ρ M : Ω → ℝ}
    (hfh : Integrable fh μ) (hf : Integrable f μ) (hρf : Integrable (fun x => ρ x * f x) μ)
    (hM : Integrable M μ)
    (hpt : ∀ x, |fh x - f x| ≤ ρ x * f x + M x) :
    |(∫ x, fh x ∂μ) - ∫ x, f x ∂μ| ≤ (∫ x, ρ x * f x ∂μ) + ∫ x, M x ∂μ := by
  calc |(∫ x, fh x ∂μ) - ∫ x, f x ∂μ| = ‖∫ x, (fh x - f x) ∂μ‖ := by
        rw [integral_sub hfh hf, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖fh x - f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (ρ x * f x + M x) ∂μ := by
        apply integral_mono (hfh.sub hf).norm (hρf.add hM)
        intro x; simpa [Real.norm_eq_abs] using hpt x
    _ = _ := integral_add hρf hM

/-- With a lobe-weighted mean `∫ ρ f ≤ ρ̄ ∫ f` and a bad-set mass `∫ M ≤ β`, the albedo-level error is
`ρ̄ R + β`, the exact shape that `conservative_le_one_additive` consumes. -/
theorem weighted_albedo_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f fh ρ M : Ω → ℝ} {rbar β : ℝ}
    (hfh : Integrable fh μ) (hf : Integrable f μ) (hρf : Integrable (fun x => ρ x * f x) μ)
    (hM : Integrable M μ) (hpt : ∀ x, |fh x - f x| ≤ ρ x * f x + M x)
    (hbar : (∫ x, ρ x * f x ∂μ) ≤ rbar * ∫ x, f x ∂μ) (hβ : (∫ x, M x ∂μ) ≤ β) :
    |(∫ x, fh x ∂μ) - ∫ x, f x ∂μ| ≤ rbar * ∫ x, f x ∂μ + β := by
  have := integral_float_error_general μ hfh hf hρf hM hpt
  linarith

/-- **No reflection-share assumption.**  With `λ = 1` (`R ≤ R + T`, true because `T ≥ 0`) the effective error is
`ρT + (ρR - ρT)⁺ = max ρR ρT`. -/
theorem conservative_le_one_from_lobes_max {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {fR fRh fT fTh MR MT : Ω → ℝ} {G : Set Ω}
    {ρR ρT βR βT up δ u v : ℝ}
    (hG : MeasurableSet G) (hρR : 0 ≤ ρR) (hρT : 0 ≤ ρT) (hβR : 0 ≤ βR) (hβT : 0 ≤ βT) (hu : 0 ≤ u)
    (hR0 : ∀ x, 0 ≤ fR x) (hT0 : ∀ x, 0 ≤ fT x)
    (hfR : Integrable fR μ) (hfRh : Integrable fRh μ) (hMR : Integrable MR μ)
    (hfT : Integrable fT μ) (hfTh : Integrable fTh μ) (hMT : Integrable MT μ)
    (hgR : ∀ x ∈ G, |fRh x - fR x| ≤ ρR * fR x) (hbR : ∀ x ∉ G, |fRh x - fR x| ≤ MR x)
    (hgT : ∀ x ∈ G, |fTh x - fT x| ≤ ρT * fT x) (hbT : ∀ x ∉ G, |fTh x - fT x| ≤ MT x)
    (hβMR : ∫ x in Gᶜ, MR x ∂μ ≤ βR) (hβMT : ∫ x in Gᶜ, MT x ∂μ ≤ βT)
    (hE : (∫ x, fR x ∂μ) + (∫ x, fT x ∂μ) ≤ up) (hp : 0 < up + δ) (hcap : up + δ ≤ 1)
    (hv : Fl u (AlbedoTableCert.scale up δ * ((∫ x, fRh x ∂μ) + ∫ x, fTh x ∂μ)) v)
    (hbudget : (max ρR ρT + u * (1 + max ρR ρT)) * up + (1 + u) * (βR + βT) ≤ δ) :
    v ≤ 1 := by
  have hT : 0 ≤ ∫ x, fT x ∂μ := integral_nonneg hT0
  have hmx : ρT + max (ρR - ρT) 0 * 1 = max ρR ρT := by
    rw [mul_one]; rcases le_total ρR ρT with h | h
    · rw [max_eq_right (by linarith), max_eq_right h]; ring
    · rw [max_eq_left (by linarith), max_eq_left h]; ring
  refine conservative_le_one_from_lobes μ hG hρR hρT hβR hβT zero_le_one hu hR0 hT0 hfR hfRh hMR hfT hfTh hMT
    hgR hbR hgT hbT hβMR hβMT (by linarith) hE hp hcap hv ?_
  rw [hmx]; exact hbudget

/-! ### The sampling-path sample weight as rounded operations

A BSDF sample is weighed `(G2/g1) · F̂` (reflection) or `(G2/g1) · (1 - F̂)` (transmission): one rounded quotient and one
rounded product.  `sampling_weight_rel` is the composition; `eF` is the relative error of the Fresnel factor
(`fres_F_rel`, `sharp_F_abs` with `Fm = F`, or `fres_T_rel` with `Tmin = 1 - F` for the transmission weight), `eG` that of
`G2` (`rel_G`). -/

/-- Relative error of one sample weight `(G2 / g1) * W` (`W = F` or `1 - F`). -/
theorem sampling_weight_rel {u eG eW G2 G2h W Wh g1 mask w : ℝ}
    (hu : 0 ≤ u) (hG : 0 ≤ eG) (hW : 0 ≤ eW) (hg1 : g1 ≠ 0)
    (hG2 : Rel G2 G2h eG) (hWr : Rel W Wh eW)
    (hmask : Fl u (G2h / g1) mask) (hw : Fl u (mask * Wh) w) :
    Rel (G2 / g1 * W) w ((1 + (((1 + eG) * (1 + u) + 0 - 1) / (1 - 0) + 0)) * (1 + eW) * (1 + u) - 1) := by
  have hrf : ∀ r : ℝ, Rel r r 0 := fun r => by unfold Rel; simp
  have hm := rel_div hu hG le_rfl (by norm_num) hg1 hG2 (hrf g1) hmask
  have hM0 : 0 ≤ ((1 + eG) * (1 + u) + 0 - 1) / (1 - 0) + 0 := by
    norm_num; nlinarith [mul_nonneg hu hG]
  exact rel_mul hu hM0 hW hm hWr hw

/-! ### The double layer of the reflection lobe

`specular_closure_response_ex` evaluates `D`, `G` and the Fresnel reflectance in binary64.  Its roundings obey the same model
with `u₆₄ = 2⁻⁵³`; the repository has no binary64 semantics, so this is a *hypothesis* (like `Fl`), not a bridge.  A chain of
`k` rounded products/quotients/sums adds at most `k u₆₄ (1 + ε)^k`; with `k ≤ 40` it is below `1e-14`. -/

noncomputable abbrev u64 : ℝ := (2:ℝ)⁻¹ ^ 53

theorem double_layer_negligible : 40 * u64 * (1 + 1 / 100) ^ 40 ≤ 1 / 10 ^ 14 := by
  unfold u64; norm_num

/-- Composing a binary64 layer of relative error `ε₆₄` onto a lobe with relative error `ε`. -/
theorem double_layer_compose {x y z ε ε64 : ℝ} (hε : 0 ≤ ε) (hε64 : 0 ≤ ε64)
    (h1 : Rel x y ε) (h2 : Rel y z ε64) :
    Rel x z (ε + ε64 * (1 + ε) + 0) := rel_trans hε hε64 h1 h2

/-! ### The bad-set term in the sampling estimator

A sample weight is `(1 - F̂) · (G2/G1)` or `F̂ · (G2/G1)`: it lies in `[0, 1 + ε]` for the float value and in `[0, 1]` for
the exact one.  So off the good set the absolute error is at most `1 + ε` pointwise, and `β` is that bound times the
visible-normal mass of the bad set (`weighted_vndf.py`: `1e-4 .. 3e-4` for `α ≥ 0.3`). -/

theorem abs_err_of_weight_range {f fh ε : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hh0 : 0 ≤ fh)
    (hh1 : fh ≤ 1 + ε) (hε : 0 ≤ ε) : |fh - f| ≤ 1 + ε := by
  rw [abs_le]; constructor <;> linarith

/-- Mass of the bad set times the absolute bound: `∫_{Gᶜ} M ≤ (1 + ε) μ(Gᶜ)` for a constant `M = 1 + ε`. -/
theorem bad_set_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} {ε m : ℝ} (hG : MeasurableSet G) (hε : 0 ≤ ε) (hm : (μ Gᶜ).toReal ≤ m) :
    ∫ x in Gᶜ, (1 + ε) ∂μ ≤ (1 + ε) * m := by
  rw [setIntegral_const]
  simp only [smul_eq_mul, Measure.real]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hm (by linarith)

/-- Budget of the sampling estimator, with the bad-set term, at the three corners of the combined domain
(`up ≤ 1`, reserve `3/2000`): `α = 0.707, μ = 1/16` (`ρeff = 1.06e-3`, `β = 2.6e-4`);
`α = 0.3, μ = 1/2` (`6.8e-4`, `5.5e-5`); `α = 0.09, μ = 1/2` (`6.3e-4`, `7.3e-6`). -/
theorem sampling_budget_corners :
    let u : ℝ := (2:ℝ)⁻¹ ^ 24
    ((106 / 100000 + u * (1 + 106 / 100000)) * 1 + (1 + u) * (26 / 100000) ≤ 3 / 2000) ∧
    ((68 / 100000 + u * (1 + 68 / 100000)) * 1 + (1 + u) * (55 / 1000000) ≤ 3 / 2000) ∧
    ((63 / 100000 + u * (1 + 63 / 100000)) * 1 + (1 + u) * (73 / 10000000) ≤ 3 / 2000) := by
  intro u
  simp only [u]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end MtlxSpec.LobeError
