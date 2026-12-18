import MtlxSpec.Extension.LightBsdfSpectral

/-!
EXT-SUPPORT: EXT-004 — biophysical skin albedo of the spectral LightBSDF.

Design: `doc/design/lightbsdf-spectral.md`, section "Skin subsurface". Reference implementation:
LightRT `skin.h` (`lbs_skin_albedo`); fit: `lightusd-assets/skin`. The closed form is rational in
the optical coefficients, so it is a computable `def` over `ℚ`:

```
Te  = 1 / (1 + τ + τ²/2 + τ³/6)         τ = P d μ_ae   (epidermis optical depth)
Rd  = R0 (1 - v) / (1 + K1 v + K2 v²)    v = √(μ_ad / (μ_ad + μ_sd))   (diffusion variable of the dermis)
ρ   = Te² Rd + B (1 - Te²) (1 - v)²
```

The renderer takes one square root to form `v`; every statement below is about the rational form in
`v ∈ [0,1]` (named `u` in the theorems), and `albedo_antitone_blood` relates it to the absorption through
`v² = uOf μ_ad μ_sd`.

Proved, for the constants `R0, B ∈ [0,1]`, `K1, K2, ≥ 0` (the fitted ones):
* `albedo_mem01`: ρ ∈ [0,1] for every `τ ≥ 0`, `u ∈ [0,1]`;
* `albedo_antitone_u`: ρ is non-increasing in the dermal variable, hence in blood volume
  (`albedo_antitone_blood`: blood absorbs more than bloodless tissue);
* `albedo_antitone_tau`: ρ is non-increasing in τ when `B (1+K1+K2) ≤ R0` (the fit satisfies it),
  hence in melanin (`albedo_antitone_melanin`: melanin absorbs more than bloodless tissue);
* limits: `albedo_tau_zero` (no epidermal absorption: the dermal albedo), `albedo_u_zero`,
  `albedo_u_one` (an opaque-absorbing dermis returns nothing), `albedo_opaque` (a dark epidermis
  returns at most `B + 36/τ⁶`);
* `skin_energy`: a skin colour mixed into the subsurface slot keeps the per-wavelength energy bound.

No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.LightBsdfSkin

open MtlxSpec.LightBsdf MtlxSpec.LightBsdfSpectral

/-- The fitted constants of the skin model. -/
structure SkinCoef where
  R0 : ℚ
  K1 : ℚ
  K2 : ℚ
  B : ℚ

/-- Admissible constants: `R0, B` in [0,1], `K1, K2` non-negative. -/
structure SkinCoef.Valid (c : SkinCoef) : Prop where
  R0_nn : 0 ≤ c.R0
  R0_le : c.R0 ≤ 1
  K1_nn : 0 ≤ c.K1
  K2_nn : 0 ≤ c.K2
  B_nn : 0 ≤ c.B
  B_le : c.B ≤ 1

/-- SPEC: EXT-004 skin. Denominator of the rational Beer-Lambert transmittance. -/
def den (τ : ℚ) : ℚ := 1 + τ + τ ^ 2 / 2 + τ ^ 3 / 6

/-- SPEC: EXT-004 skin. One-way epidermal transmittance at optical depth `τ`. -/
def te (τ : ℚ) : ℚ := 1 / den τ

/-- SPEC: EXT-004 skin. Dermal absorption fraction `μ_a / (μ_a + μ_s')`. -/
def uOf (μa μs : ℚ) : ℚ := μa / (μa + μs)

/-- SPEC: EXT-004 skin. Dermal diffuse reflectance. -/
def rd (c : SkinCoef) (u : ℚ) : ℚ := c.R0 * (1 - u) / (1 + c.K1 * u + c.K2 * u ^ 2)

/-- SPEC: EXT-004 skin. Skin albedo: two passes through the epidermis over the dermis, plus the
epidermal back-scatter share `B` of what the epidermis does not transmit. -/
def albedo (c : SkinCoef) (τ u : ℚ) : ℚ :=
  te τ ^ 2 * rd c u + c.B * (1 - te τ ^ 2) * (1 - u) ^ 2

/-- SPEC: EXT-004 skin. Epidermal optical depth from the path factor `P`, the thickness `d` and
the absorption `μ_ae = f μ_mel + (1 - f) μ_base` of the epidermis. -/
def tauOf (P d f μmel μbase : ℚ) : ℚ := P * d * (f * μmel + (1 - f) * μbase)

/-- SPEC: EXT-004 skin. Dermal absorption `f_b μ_blood + (1 - f_b) μ_base`. -/
def muD (fb μblood μbase : ℚ) : ℚ := fb * μblood + (1 - fb) * μbase

/-! ### Transmittance -/

theorem den_ge_one {τ : ℚ} (h : 0 ≤ τ) : 1 ≤ den τ := by
  unfold den
  have : 0 ≤ τ ^ 2 / 2 := by positivity
  have : 0 ≤ τ ^ 3 / 6 := by positivity
  linarith

theorem te_pos {τ : ℚ} (h : 0 ≤ τ) : 0 < te τ := by
  unfold te
  exact div_pos one_pos (lt_of_lt_of_le one_pos (den_ge_one h))

theorem te_le_one {τ : ℚ} (h : 0 ≤ τ) : te τ ≤ 1 := by
  unfold te
  rw [div_le_one (lt_of_lt_of_le one_pos (den_ge_one h))]
  exact den_ge_one h

theorem den_mono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) : den a ≤ den b := by
  have hb : 0 ≤ b := le_trans ha hab
  have key : den b - den a =
      (b - a) * (1 + (a + b) / 2 + (a ^ 2 + a * b + b ^ 2) / 6) := by unfold den; ring
  have h1 : 0 ≤ (b - a) := sub_nonneg.2 hab
  have h2 : 0 ≤ 1 + (a + b) / 2 + (a ^ 2 + a * b + b ^ 2) / 6 := by positivity
  have := mul_nonneg h1 h2
  linarith

theorem te_antitone {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) : te b ≤ te a := by
  unfold te
  exact one_div_le_one_div_of_le (lt_of_lt_of_le one_pos (den_ge_one ha)) (den_mono ha hab)

/-- A dark epidermis lets almost nothing through: `Te ≤ 6 / τ³`. -/
theorem te_le_cube {τ : ℚ} (h : 0 < τ) : te τ ≤ 6 / τ ^ 3 := by
  unfold te den
  have hp : 0 < τ ^ 3 / 6 := by positivity
  have h1 : τ ^ 3 / 6 ≤ 1 + τ + τ ^ 2 / 2 + τ ^ 3 / 6 := by
    have : 0 ≤ τ ^ 2 / 2 := by positivity
    linarith
  have := one_div_le_one_div_of_le hp h1
  calc 1 / (1 + τ + τ ^ 2 / 2 + τ ^ 3 / 6) ≤ 1 / (τ ^ 3 / 6) := this
    _ = 6 / τ ^ 3 := by field_simp

/-! ### Dermal reflectance -/

theorem rd_den_pos {c : SkinCoef} (hc : c.Valid) {u : ℚ} (hu : 0 ≤ u) :
    0 < 1 + c.K1 * u + c.K2 * u ^ 2 := by
  have : 0 ≤ c.K1 * u := mul_nonneg hc.K1_nn hu
  have : 0 ≤ c.K2 * u ^ 2 := mul_nonneg hc.K2_nn (by positivity)
  linarith

theorem rd_nonneg {c : SkinCoef} (hc : c.Valid) {u : ℚ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ rd c u := by
  unfold rd
  exact div_nonneg (mul_nonneg hc.R0_nn (by linarith)) (rd_den_pos hc h0).le

theorem rd_le_R0 {c : SkinCoef} (hc : c.Valid) {u : ℚ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : rd c u ≤ c.R0 := by
  unfold rd
  rw [div_le_iff₀ (rd_den_pos hc h0)]
  have hd : 1 ≤ 1 + c.K1 * u + c.K2 * u ^ 2 := by
    have : 0 ≤ c.K1 * u := mul_nonneg hc.K1_nn h0
    have : 0 ≤ c.K2 * u ^ 2 := mul_nonneg hc.K2_nn (by positivity)
    linarith
  have h2 : c.R0 * (1 - u) ≤ c.R0 * 1 := mul_le_mul_of_nonneg_left (by linarith) hc.R0_nn
  have h3 : c.R0 * 1 ≤ c.R0 * (1 + c.K1 * u + c.K2 * u ^ 2) := mul_le_mul_of_nonneg_left hd hc.R0_nn
  linarith

theorem rd_antitone {c : SkinCoef} (hc : c.Valid) {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    rd c b ≤ rd c a := by
  unfold rd
  have hb0 : 0 ≤ b := le_trans ha hab
  rw [div_le_div_iff₀ (rd_den_pos hc hb0) (rd_den_pos hc ha)]
  -- R0 (1-b) Da ≤ R0 (1-a) Db
  have h1 : c.K1 * a ≤ c.K1 * b := mul_le_mul_of_nonneg_left hab hc.K1_nn
  have h2 : c.K2 * a ^ 2 ≤ c.K2 * b ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hc.K2_nn
  have hDa : 0 < 1 + c.K1 * a + c.K2 * a ^ 2 := rd_den_pos hc ha
  have hDab : 1 + c.K1 * a + c.K2 * a ^ 2 ≤ 1 + c.K1 * b + c.K2 * b ^ 2 := by linarith
  have hnum : (1 - b) ≤ (1 - a) := by linarith
  have hnb : 0 ≤ 1 - b := by linarith
  have : (1 - b) * (1 + c.K1 * a + c.K2 * a ^ 2) ≤ (1 - a) * (1 + c.K1 * b + c.K2 * b ^ 2) :=
    mul_le_mul hnum hDab hDa.le (by linarith)
  nlinarith [hc.R0_nn, mul_le_mul_of_nonneg_left this hc.R0_nn]

/-! ### Albedo -/

theorem albedo_mem01 {c : SkinCoef} (hc : c.Valid) {τ u : ℚ} (ht : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ albedo c τ u ∧ albedo c τ u ≤ 1 := by
  have hT0 : 0 ≤ te τ ^ 2 := by positivity
  have hT1 : te τ ^ 2 ≤ 1 := by
    have := te_le_one ht; have := te_pos ht
    nlinarith
  have hw0 : 0 ≤ (1 - u) ^ 2 := by positivity
  have hw1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
  have hr0 := rd_nonneg hc hu0 hu1
  have hr1 : rd c u ≤ 1 := le_trans (rd_le_R0 hc hu0 hu1) hc.R0_le
  unfold albedo
  constructor
  · have : 0 ≤ c.B * (1 - te τ ^ 2) * (1 - u) ^ 2 :=
      mul_nonneg (mul_nonneg hc.B_nn (by linarith)) hw0
    have : 0 ≤ te τ ^ 2 * rd c u := mul_nonneg hT0 hr0
    linarith
  · have h1 : te τ ^ 2 * rd c u ≤ te τ ^ 2 := by nlinarith
    have hBw : c.B * (1 - u) ^ 2 ≤ 1 := by nlinarith [hc.B_nn, hc.B_le]
    have h2 : c.B * (1 - te τ ^ 2) * (1 - u) ^ 2 ≤ 1 - te τ ^ 2 := by
      have : c.B * (1 - te τ ^ 2) * (1 - u) ^ 2 = (1 - te τ ^ 2) * (c.B * (1 - u) ^ 2) := by ring
      rw [this]
      nlinarith
    linarith

theorem albedo_antitone_u {c : SkinCoef} (hc : c.Valid) {τ a b : ℚ} (ht : 0 ≤ τ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) : albedo c τ b ≤ albedo c τ a := by
  have hT0 : 0 ≤ te τ ^ 2 := by positivity
  have hT1 : te τ ^ 2 ≤ 1 := by
    have := te_le_one ht; have := te_pos ht
    nlinarith
  have hr := rd_antitone hc ha hab hb
  have hw : (1 - b) ^ 2 ≤ (1 - a) ^ 2 := by nlinarith
  unfold albedo
  have h1 : te τ ^ 2 * rd c b ≤ te τ ^ 2 * rd c a := mul_le_mul_of_nonneg_left hr hT0
  have h2 : c.B * (1 - te τ ^ 2) * (1 - b) ^ 2 ≤ c.B * (1 - te τ ^ 2) * (1 - a) ^ 2 :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg hc.B_nn (by linarith))
  linarith

/-- The epidermis term is monotone when the back-scatter share is below the dermal reflectance. -/
theorem albedo_antitone_tau {c : SkinCoef} (hc : c.Valid) (hB : c.B * (1 + c.K1 + c.K2) ≤ c.R0)
    {a b u : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    albedo c b u ≤ albedo c a u := by
  have hb : 0 ≤ b := le_trans ha hab
  have hTab : te b ^ 2 ≤ te a ^ 2 := by
    have := te_antitone ha hab; have := te_pos hb
    nlinarith
  -- rd ≥ B (1-u)^2
  have hD := rd_den_pos hc hu0
  have hrd : c.B * (1 - u) ^ 2 ≤ rd c u := by
    unfold rd
    rw [le_div_iff₀ hD]
    have hDle : 1 + c.K1 * u + c.K2 * u ^ 2 ≤ 1 + c.K1 + c.K2 := by
      have : c.K1 * u ≤ c.K1 := by nlinarith [hc.K1_nn]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have : c.K2 * u ^ 2 ≤ c.K2 := mul_le_of_le_one_right hc.K2_nn hu2
      linarith
    have h1 : c.B * (1 - u) ^ 2 * (1 + c.K1 * u + c.K2 * u ^ 2) ≤ c.B * (1 - u) * (1 + c.K1 + c.K2) := by
      have e : c.B * (1 - u) ^ 2 * (1 + c.K1 * u + c.K2 * u ^ 2) =
          (c.B * (1 - u)) * ((1 - u) * (1 + c.K1 * u + c.K2 * u ^ 2)) := by ring
      rw [e]
      have hBu : 0 ≤ c.B * (1 - u) := mul_nonneg hc.B_nn (by linarith)
      have : (1 - u) * (1 + c.K1 * u + c.K2 * u ^ 2) ≤ 1 + c.K1 + c.K2 := by
        have : (1 - u) * (1 + c.K1 * u + c.K2 * u ^ 2) ≤ 1 * (1 + c.K1 + c.K2) :=
          mul_le_mul (by linarith) hDle hD.le (by norm_num)
        linarith
      exact mul_le_mul_of_nonneg_left this hBu
    have h2 : c.B * (1 - u) * (1 + c.K1 + c.K2) ≤ c.B * (1 + c.K1 + c.K2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [hc.B_nn]) (by linarith [hc.K1_nn, hc.K2_nn])
    have h3 : c.R0 * (1 - u) ≥ c.B * (1 - u) * (1 + c.K1 + c.K2) := by
      have : c.B * (1 - u) * (1 + c.K1 + c.K2) = (1 - u) * (c.B * (1 + c.K1 + c.K2)) := by ring
      rw [this]
      nlinarith
    nlinarith
  have key : ∀ t : ℚ, albedo c t u =
      c.B * (1 - u) ^ 2 + te t ^ 2 * (rd c u - c.B * (1 - u) ^ 2) := fun t => by
    unfold albedo; ring
  rw [key a, key b]
  have : 0 ≤ rd c u - c.B * (1 - u) ^ 2 := by linarith
  nlinarith

/-! ### Biology: melanin and blood -/

theorem tauOf_mono_melanin {P d μmel μbase f₁ f₂ : ℚ} (hP : 0 ≤ P) (hd : 0 ≤ d)
    (hm : μbase ≤ μmel) (h12 : f₁ ≤ f₂) :
    tauOf P d f₁ μmel μbase ≤ tauOf P d f₂ μmel μbase := by
  unfold tauOf
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hP hd)
  nlinarith

theorem tauOf_nonneg {P d μmel μbase f : ℚ} (hP : 0 ≤ P) (hd : 0 ≤ d) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hmel : 0 ≤ μmel) (hbase : 0 ≤ μbase) : 0 ≤ tauOf P d f μmel μbase := by
  unfold tauOf
  exact mul_nonneg (mul_nonneg hP hd)
    (add_nonneg (mul_nonneg hf0 hmel) (mul_nonneg (by linarith) hbase))

/-- More melanin never brightens the skin (melanin absorbs at least as much as bloodless tissue). -/
theorem albedo_antitone_melanin {c : SkinCoef} (hc : c.Valid) (hB : c.B * (1 + c.K1 + c.K2) ≤ c.R0)
    {P d μmel μbase f₁ f₂ u : ℚ} (hP : 0 ≤ P) (hd : 0 ≤ d) (hbase : 0 ≤ μbase) (hm : μbase ≤ μmel)
    (hf1 : 0 ≤ f₁) (h12 : f₁ ≤ f₂) (hf2 : f₂ ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    albedo c (tauOf P d f₂ μmel μbase) u ≤ albedo c (tauOf P d f₁ μmel μbase) u :=
  albedo_antitone_tau hc hB
    (tauOf_nonneg hP hd hf1 (le_trans h12 hf2) (le_trans hbase hm) hbase)
    (tauOf_mono_melanin hP hd hm h12) hu0 hu1

theorem uOf_mem {μa μs : ℚ} (ha : 0 ≤ μa) (hs : 0 < μs) : 0 ≤ uOf μa μs ∧ uOf μa μs ≤ 1 := by
  unfold uOf
  have hpos : 0 < μa + μs := by linarith
  exact ⟨div_nonneg ha hpos.le, (div_le_one hpos).2 (by linarith)⟩

theorem uOf_mono {a b μs : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 < μs) : uOf a μs ≤ uOf b μs := by
  unfold uOf
  have hb : 0 ≤ b := le_trans ha hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem muD_mono {fb₁ fb₂ μblood μbase : ℚ} (hb : μbase ≤ μblood) (h : fb₁ ≤ fb₂) :
    muD fb₁ μblood μbase ≤ muD fb₂ μblood μbase := by
  unfold muD; nlinarith

theorem muD_nonneg {fb μblood μbase : ℚ} (h0 : 0 ≤ fb) (h1 : fb ≤ 1) (hb : 0 ≤ μblood) (hbase : 0 ≤ μbase) :
    0 ≤ muD fb μblood μbase := by
  unfold muD
  exact add_nonneg (mul_nonneg h0 hb) (mul_nonneg (by linarith) hbase)

/-- More blood never brightens the skin (blood absorbs at least as much as bloodless tissue). The
dermal variable is `v = √(uOf μ_ad μ_sd)`, given here by `v² = uOf …` with `v ≥ 0`. -/
theorem albedo_antitone_blood {c : SkinCoef} (hc : c.Valid) {τ fb₁ fb₂ μblood μbase μs v₁ v₂ : ℚ}
    (ht : 0 ≤ τ) (hs : 0 < μs) (hbase : 0 ≤ μbase) (hbl : μbase ≤ μblood)
    (hf1 : 0 ≤ fb₁) (h12 : fb₁ ≤ fb₂) (hf2 : fb₂ ≤ 1) (hv1 : 0 ≤ v₁) (hv2 : 0 ≤ v₂)
    (e1 : v₁ ^ 2 = uOf (muD fb₁ μblood μbase) μs) (e2 : v₂ ^ 2 = uOf (muD fb₂ μblood μbase) μs) :
    albedo c τ v₂ ≤ albedo c τ v₁ := by
  have m1 := muD_nonneg hf1 (le_trans h12 hf2) (le_trans hbase hbl) hbase
  have m2 := muD_nonneg (le_trans hf1 h12) hf2 (le_trans hbase hbl) hbase
  have hu : v₁ ^ 2 ≤ v₂ ^ 2 := by rw [e1, e2]; exact uOf_mono m1 (muD_mono hbl h12) hs
  have hv : v₁ ≤ v₂ := by nlinarith
  have hu2 : v₂ ^ 2 ≤ 1 := by rw [e2]; exact (uOf_mem m2 hs).2
  have hv2le : v₂ ≤ 1 := by nlinarith
  exact albedo_antitone_u hc ht hv1 hv hv2le

/-! ### Limits -/

/-- No epidermal absorption: the albedo is the dermal reflectance. (`u` below is the dermal variable.) -/
theorem albedo_tau_zero (c : SkinCoef) (u : ℚ) : albedo c 0 u = rd c u := by
  simp [albedo, te, den]

/-- A non-absorbing dermis: only the epidermal filter and back-scatter remain. -/
theorem albedo_u_zero (c : SkinCoef) (τ : ℚ) :
    albedo c τ 0 = te τ ^ 2 * c.R0 + c.B * (1 - te τ ^ 2) := by
  simp [albedo, rd]

/-- A dermis that absorbs everything returns only the epidermal term... which vanishes. -/
theorem albedo_u_one (c : SkinCoef) (τ : ℚ) : albedo c τ 1 = 0 := by
  simp [albedo, rd]

/-- A dark epidermis returns at most its back-scatter share plus a `36/τ⁶` leak. -/
theorem albedo_opaque {c : SkinCoef} (hc : c.Valid) {τ u : ℚ} (ht : 0 < τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    albedo c τ u ≤ c.B + 36 / τ ^ 6 := by
  have hT0 : 0 ≤ te τ ^ 2 := by positivity
  have hT1 : te τ ≤ 6 / τ ^ 3 := te_le_cube ht
  have hT2 : te τ ^ 2 ≤ 36 / τ ^ 6 := by
    have := pow_le_pow_left₀ (te_pos ht.le).le hT1 2
    calc te τ ^ 2 ≤ (6 / τ ^ 3) ^ 2 := this
      _ = 36 / τ ^ 6 := by field_simp; ring
  have hr1 : rd c u ≤ 1 := le_trans (rd_le_R0 hc hu0 hu1) hc.R0_le
  have hr0 := rd_nonneg hc hu0 hu1
  have hw1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
  have hw0 : 0 ≤ (1 - u) ^ 2 := by positivity
  have hBw : c.B * (1 - u) ^ 2 ≤ c.B := by nlinarith [hc.B_nn]
  unfold albedo
  have h1 : te τ ^ 2 * rd c u ≤ te τ ^ 2 := by nlinarith
  have hT1' : te τ ^ 2 ≤ 1 := by
    have := te_le_one ht.le; have := te_pos ht.le
    nlinarith
  have h2 : c.B * (1 - te τ ^ 2) * (1 - u) ^ 2 ≤ c.B := by
    have e : c.B * (1 - te τ ^ 2) * (1 - u) ^ 2 = (1 - te τ ^ 2) * (c.B * (1 - u) ^ 2) := by ring
    rw [e]
    nlinarith [hc.B_nn]
  linarith

/-! ### Energy -/

/-- A convex mix of two reflectances in [0,1]. -/
theorem skinMix_mem {w a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : 0 ≤ (1 - w) * a + w * b ∧ (1 - w) * a + w * b ≤ 1 := by
  constructor <;> nlinarith

/-- **A skin colour in the subsurface slot keeps the energy bound at every wavelength.** The lane
parameters of a hero set with the subsurface colour replaced by any per-channel colour `ρ` (the
skin albedo at the channel's wavelength, mixed with the authored colour) still have directional
albedo in [0,1] in every channel: the model's own clamp handles the colour, so the lobe
conservation of `lightBsdf_energy` does not depend on how the colour was produced. -/
theorem skin_energy (U : SplitSumUpper) (W : ThinWall) (p : SpecParams) (nm : Fin 3 → ℝ)
    (ρ : Fin 3 → ℝ) (w : ℝ) (inside : Bool) (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < Real.pi / 2) (i : Fin 3) :
    let q : Params := { p.lane nm with
      subsurface_color := fun j => (1 - w) * (p.lane nm).subsurface_color j + w * ρ j }
    0 ≤ (surface U W q inside θo ho0 ho1 i).energy ∧ (surface U W q inside θo ho0 ho1 i).energy ≤ 1 :=
  lightBsdf_energy U W _ inside θo ho0 ho1 i

end MtlxSpec.LightBsdfSkin

namespace MtlxSpec.LightBsdfSkin

/-! ### The shipped constants -/

/-- SPEC: EXT-004 skin. The constants of LightRT `skin_tables.inc` (version 2), as printed there:
R0 8.074573e-01, K1 2.668522e+00, K2 0, B 5.578033e-02. -/
def fittedCoef : SkinCoef where
  R0 := 8074573 / 10000000
  K1 := 2668522 / 1000000
  K2 := 0
  B := 5578033 / 100000000

theorem fittedCoef_valid : fittedCoef.Valid where
  R0_nn := by norm_num [fittedCoef]
  R0_le := by norm_num [fittedCoef]
  K1_nn := by norm_num [fittedCoef]
  K2_nn := by norm_num [fittedCoef]
  B_nn := by norm_num [fittedCoef]
  B_le := by norm_num [fittedCoef]

/-- The hypothesis of `albedo_antitone_tau` holds for the shipped constants. -/
theorem fittedCoef_backscatter : fittedCoef.B * (1 + fittedCoef.K1 + fittedCoef.K2) ≤ fittedCoef.R0 := by
  norm_num [fittedCoef]

/-- With the shipped constants, more melanin never brightens the skin. -/
theorem fitted_antitone_melanin {P d μmel μbase f₁ f₂ u : ℚ} (hP : 0 ≤ P) (hd : 0 ≤ d) (hbase : 0 ≤ μbase)
    (hm : μbase ≤ μmel) (hf1 : 0 ≤ f₁) (h12 : f₁ ≤ f₂) (hf2 : f₂ ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    albedo fittedCoef (tauOf P d f₂ μmel μbase) u ≤ albedo fittedCoef (tauOf P d f₁ μmel μbase) u :=
  albedo_antitone_melanin fittedCoef_valid fittedCoef_backscatter hP hd hbase hm hf1 h12 hf2 hu0 hu1

end MtlxSpec.LightBsdfSkin

namespace MtlxSpec.LightBsdfSkin

/-! ### Strict monotonicity and identifiability (the RGB inversion)

The inversion `lightusd-assets/skin/scripts/skin_invert.py` recovers skin parameters from colour. These
statements say when that is well posed in one parameter: with the others fixed, the albedo at a single
wavelength determines the melanin fraction (`albedo_injective_melanin`) and the blood fraction
(`albedo_injective_blood`). Three colour channels against four parameters is not covered: that is why the
inversion uses a prior. -/

theorem te_strictAnti {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) : te b < te a := by
  unfold te
  have hb : 0 ≤ b := le_trans ha hab.le
  have key : den b - den a = (b - a) * (1 + (a + b) / 2 + (a ^ 2 + a * b + b ^ 2) / 6) := by unfold den; ring
  have h2 : 0 < 1 + (a + b) / 2 + (a ^ 2 + a * b + b ^ 2) / 6 := by positivity
  have hlt : den a < den b := by nlinarith [mul_pos (sub_pos.2 hab) h2]
  exact one_div_lt_one_div_of_lt (lt_of_lt_of_le one_pos (den_ge_one ha)) hlt

/-- With `B (1 + K1 + K2) < R0` the dermal term strictly exceeds the back-scatter term below `u = 1`. -/
theorem rd_gt_backscatter {c : SkinCoef} (hc : c.Valid) (hB : c.B * (1 + c.K1 + c.K2) < c.R0) {u : ℚ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) : c.B * (1 - u) ^ 2 < rd c u := by
  unfold rd
  have hD := rd_den_pos hc hu0
  rw [lt_div_iff₀ hD]
  have hDle : (1 - u) * (1 + c.K1 * u + c.K2 * u ^ 2) ≤ 1 + c.K1 + c.K2 := by
    have : c.K1 * u ≤ c.K1 := by nlinarith [hc.K1_nn]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have : c.K2 * u ^ 2 ≤ c.K2 := mul_le_of_le_one_right hc.K2_nn hu2
    have hDle' : 1 + c.K1 * u + c.K2 * u ^ 2 ≤ 1 + c.K1 + c.K2 := by linarith
    have := mul_le_mul (show 1 - u ≤ 1 by linarith) hDle' hD.le (by norm_num)
    linarith
  have hpos : 0 < 1 - u := by linarith
  have h1 : c.B * ((1 - u) * (1 + c.K1 * u + c.K2 * u ^ 2)) ≤ c.B * (1 + c.K1 + c.K2) :=
    mul_le_mul_of_nonneg_left hDle hc.B_nn
  have e : c.B * (1 - u) ^ 2 * (1 + c.K1 * u + c.K2 * u ^ 2) =
      (1 - u) * (c.B * ((1 - u) * (1 + c.K1 * u + c.K2 * u ^ 2))) := by ring
  rw [e]
  have : c.B * ((1 - u) * (1 + c.K1 * u + c.K2 * u ^ 2)) < c.R0 := lt_of_le_of_lt h1 hB
  nlinarith

theorem albedo_strictAnti_tau {c : SkinCoef} (hc : c.Valid) (hB : c.B * (1 + c.K1 + c.K2) < c.R0)
    {a b u : ℚ} (ha : 0 ≤ a) (hab : a < b) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    albedo c b u < albedo c a u := by
  have hb : 0 ≤ b := le_trans ha hab.le
  have hT : te b ^ 2 < te a ^ 2 := by
    have h1 := te_strictAnti ha hab; have h2 := te_pos hb
    nlinarith
  have hr := rd_gt_backscatter hc hB hu0 hu1
  have key : ∀ t : ℚ, albedo c t u = c.B * (1 - u) ^ 2 + te t ^ 2 * (rd c u - c.B * (1 - u) ^ 2) :=
    fun t => by unfold albedo; ring
  rw [key a, key b]
  nlinarith [mul_lt_mul_of_pos_right hT (sub_pos.2 hr)]

theorem albedo_injective_tau {c : SkinCoef} (hc : c.Valid) (hB : c.B * (1 + c.K1 + c.K2) < c.R0)
    {a b u : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (h : albedo c a u = albedo c b u) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (ne_of_gt (albedo_strictAnti_tau hc hB ha hlt hu0 hu1))
  · exact heq
  · exact absurd h (ne_of_lt (albedo_strictAnti_tau hc hB hb hgt hu0 hu1))

/-- With the other parameters fixed (path factor and thickness positive, melanin absorbing more than
bloodless tissue at this wavelength, dermis not fully absorbing), the albedo at one wavelength
determines the melanin fraction. -/
theorem albedo_injective_melanin {c : SkinCoef} (hc : c.Valid) (hB : c.B * (1 + c.K1 + c.K2) < c.R0)
    {P d μmel μbase f₁ f₂ u : ℚ} (hP : 0 < P) (hd : 0 < d) (hbase : 0 ≤ μbase) (hm : μbase < μmel)
    (h1 : 0 ≤ f₁) (h1' : f₁ ≤ 1) (h2 : 0 ≤ f₂) (h2' : f₂ ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (h : albedo c (tauOf P d f₁ μmel μbase) u = albedo c (tauOf P d f₂ μmel μbase) u) : f₁ = f₂ := by
  have ht := albedo_injective_tau hc hB (tauOf_nonneg hP.le hd.le h1 h1' (by linarith) hbase)
    (tauOf_nonneg hP.le hd.le h2 h2' (by linarith) hbase) hu0 hu1 h
  unfold tauOf at ht
  have hPd : 0 < P * d := mul_pos hP hd
  have : (f₁ - f₂) * (μmel - μbase) = 0 := by
    have := mul_left_cancel₀ hPd.ne' ht; linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

theorem rd_strictAnti {c : SkinCoef} (hc : c.Valid) (hR : 0 < c.R0) {a b : ℚ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : rd c b < rd c a := by
  unfold rd
  have hb0 : 0 ≤ b := le_trans ha hab.le
  have hDa := rd_den_pos hc ha; have hDb := rd_den_pos hc hb0
  rw [div_lt_div_iff₀ hDb hDa]
  have h1 : c.K1 * a ≤ c.K1 * b := mul_le_mul_of_nonneg_left hab.le hc.K1_nn
  have h2 : c.K2 * a ^ 2 ≤ c.K2 * b ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le 2) hc.K2_nn
  have hDab : 1 + c.K1 * a + c.K2 * a ^ 2 ≤ 1 + c.K1 * b + c.K2 * b ^ 2 := by linarith
  have s1 : (1 - b) * (1 + c.K1 * a + c.K2 * a ^ 2) ≤ (1 - b) * (1 + c.K1 * b + c.K2 * b ^ 2) :=
    mul_le_mul_of_nonneg_left hDab (by linarith)
  have s2 : (1 - b) * (1 + c.K1 * b + c.K2 * b ^ 2) < (1 - a) * (1 + c.K1 * b + c.K2 * b ^ 2) :=
    mul_lt_mul_of_pos_right (by linarith) hDb
  nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt s1 s2) hR]

theorem albedo_strictAnti_u {c : SkinCoef} (hc : c.Valid) (hR : 0 < c.R0) {τ a b : ℚ} (ht : 0 ≤ τ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : albedo c τ b < albedo c τ a := by
  have hT0 : 0 < te τ ^ 2 := by have := te_pos ht; positivity
  have hT1 : te τ ^ 2 ≤ 1 := by have := te_le_one ht; have := te_pos ht; nlinarith
  have hr := rd_strictAnti hc hR ha hab hb
  have hw : (1 - b) ^ 2 ≤ (1 - a) ^ 2 := by nlinarith
  unfold albedo
  have h1 : te τ ^ 2 * rd c b < te τ ^ 2 * rd c a := mul_lt_mul_of_pos_left hr hT0
  have h2 : c.B * (1 - te τ ^ 2) * (1 - b) ^ 2 ≤ c.B * (1 - te τ ^ 2) * (1 - a) ^ 2 :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg hc.B_nn (by linarith))
  linarith

/-- With the other parameters fixed, the albedo at one wavelength determines the blood fraction (blood
absorbing more than bloodless tissue at this wavelength; `v` the dermal variable, `v² = uOf …`). -/
theorem albedo_injective_blood {c : SkinCoef} (hc : c.Valid) (hR : 0 < c.R0) {τ fb₁ fb₂ μblood μbase μs v₁ v₂ : ℚ}
    (ht : 0 ≤ τ) (hs : 0 < μs) (hbase : 0 ≤ μbase) (hbl : μbase < μblood)
    (h1 : 0 ≤ fb₁) (h1' : fb₁ ≤ 1) (h2 : 0 ≤ fb₂) (h2' : fb₂ ≤ 1) (hv1 : 0 ≤ v₁) (hv2 : 0 ≤ v₂)
    (e1 : v₁ ^ 2 = uOf (muD fb₁ μblood μbase) μs) (e2 : v₂ ^ 2 = uOf (muD fb₂ μblood μbase) μs)
    (h : albedo c τ v₁ = albedo c τ v₂) : fb₁ = fb₂ := by
  have hb0 : 0 ≤ μblood := le_trans hbase hbl.le
  have m1 := muD_nonneg h1 h1' hb0 hbase; have m2 := muD_nonneg h2 h2' hb0 hbase
  have v1le : v₁ ≤ 1 := by have := (uOf_mem m1 hs).2; nlinarith
  have v2le : v₂ ≤ 1 := by have := (uOf_mem m2 hs).2; nlinarith
  have hv : v₁ = v₂ := by
    rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
    · exact absurd h (ne_of_gt (albedo_strictAnti_u hc hR ht hv1 hlt v2le))
    · exact heq
    · exact absurd h (ne_of_lt (albedo_strictAnti_u hc hR ht hv2 hgt v1le))
  have hu : uOf (muD fb₁ μblood μbase) μs = uOf (muD fb₂ μblood μbase) μs := by rw [← e1, ← e2, hv]
  unfold uOf at hu
  rw [div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt (by linarith))] at hu
  have hs0 : μs * (muD fb₁ μblood μbase - muD fb₂ μblood μbase) = 0 := by linear_combination hu
  have hm : muD fb₁ μblood μbase = muD fb₂ μblood μbase := by
    rcases mul_eq_zero.1 hs0 with h0 | h0
    · linarith
    · linarith
  unfold muD at hm
  have : (fb₁ - fb₂) * (μblood - μbase) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- The shipped constants satisfy the strict hypothesis, so the injectivity statements apply. -/
theorem fittedCoef_backscatter_strict :
    fittedCoef.B * (1 + fittedCoef.K1 + fittedCoef.K2) < fittedCoef.R0 ∧ 0 < fittedCoef.R0 := by
  norm_num [fittedCoef]

end MtlxSpec.LightBsdfSkin

namespace MtlxSpec.LightBsdfSkin

/-! ### Blood packaging

Blood confined in vessels of diameter `D` absorbs as `μ (1 - exp (-μ D)) / (μ D) = (1 - exp (-μ D)) / D`
(Verkruysse et al. 1997, slab form) instead of `μ`. The skin model takes the dermal blood absorption as
an input (`muD`), so every statement above holds with the packaged value; these two say that packaging
never increases the absorption and keeps it increasing in the homogeneous absorption, which is what the
blood monotonicity and identifiability statements need of their input. Over `ℝ` (the factor is not
rational); the C code evaluates it with `expf`. -/

/-- The packaged absorption of blood with homogeneous absorption `μ` in vessels of diameter `D`. -/
noncomputable def packed (D μ : ℝ) : ℝ := (1 - Real.exp (-(μ * D))) / D

theorem packed_le {D μ : ℝ} (hD : 0 < D) (hμ : 0 ≤ μ) : packed D μ ≤ μ := by
  unfold packed
  rw [div_le_iff₀ hD]
  have := Real.add_one_le_exp (-(μ * D))
  linarith

theorem packed_nonneg {D μ : ℝ} (hD : 0 < D) (hμ : 0 ≤ μ) : 0 ≤ packed D μ := by
  unfold packed
  apply div_nonneg _ hD.le
  have : Real.exp (-(μ * D)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  linarith

theorem packed_strictMono {D : ℝ} (hD : 0 < D) : StrictMono (packed D) := by
  intro a b hab
  unfold packed
  apply div_lt_div_of_pos_right _ hD
  have : Real.exp (-(b * D)) < Real.exp (-(a * D)) := Real.exp_lt_exp.2 (by nlinarith)
  linarith

end MtlxSpec.LightBsdfSkin

namespace MtlxSpec.LightBsdfSkin

open MtlxSpec.LightBsdfSpectral Finset

/-- **Fluorescent skin does not create energy.** On a finite set of wavelength cells `ι`, a subsurface
colour that mixes an authored colour `col ∈ [0,1]` with the skin albedo at each cell (optical depth
`τ j ≥ 0`, dermal variable `u j ∈ [0,1]`) by `w ∈ [0,1]` is a reflectance in [0,1], so
`fluor_total_energy` applies: total outgoing radiance is at most the non-fluorescent reflection, which
is at most the incident radiance. -/
theorem skin_fluor_energy {ι : Type*} [Fintype ι] {c : SkinCoef} (hc : c.Valid) (τ u : ι → ℚ)
    (ht : ∀ j, 0 ≤ τ j) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (col : ι → ℝ) (hcol : ∀ j, 0 ≤ col j ∧ col j ≤ 1)
    (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1) (a L E : ι → ℝ) (Φ : ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hL : ∀ i, 0 ≤ L i) (hE1 : ∑ j, E j = 1) (hΦ : 0 ≤ Φ ∧ Φ ≤ 1) :
    let ρ : ι → ℝ := fun j => (1 - w) * col j + w * (albedo c (τ j) (u j) : ℝ)
    ∑ j, fluorOut a ρ L E Φ j ≤ ∑ j, ρ j * L j ∧ ∑ j, ρ j * L j ≤ ∑ j, L j := by
  intro ρ
  apply fluor_total_energy a ρ L E Φ _ ha hL hE1 hΦ
  intro j
  obtain ⟨h0, h1⟩ := albedo_mem01 hc (ht j) (hu j).1 (hu j).2
  have s0 : (0 : ℝ) ≤ (albedo c (τ j) (u j) : ℝ) := by exact_mod_cast h0
  have s1 : (albedo c (τ j) (u j) : ℝ) ≤ 1 := by exact_mod_cast h1
  obtain ⟨c0, c1⟩ := hcol j
  constructor
  · show 0 ≤ (1 - w) * col j + w * _
    nlinarith [mul_nonneg (sub_nonneg.2 hw.2) c0, mul_nonneg hw.1 s0]
  · show (1 - w) * col j + w * _ ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 hw.2), mul_le_mul_of_nonneg_left s1 hw.1]

end MtlxSpec.LightBsdfSkin
