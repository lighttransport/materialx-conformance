import MtlxSpec.Extension.LightBsdfSkin

/-!
EXT-SUPPORT: EXT-004 — the skin lobe's angular factor, and what reflectance says about melanin
versus epidermis thickness.

**Historical angular baseline.** The sixth-power model multiplies the skin share of the cosine lobe by `f(μ_i) f(μ_o)`,
`f(μ) = (1 - a (1 - μ)⁶) / (1 - a/28)` (`a = 0.970`), so that the
uncapped lobe approximates the packaged MC angular ratios. Proved here: `f ≥ 0`, `f ≤ 1/(1 - a/28)`
(`angF_mem`); its cosine-weighted mean `∫₀¹ 2 μ f(μ) dμ` is exactly 1 (`angF_mean`), so the isolated factor preserves
the cosine average before clipping; and the directional albedo `ρ f(μ_o)` of the skin
lobe is at most 1 for the shipped constants, because `ρ ≤ R0` (`albedo_le_R0`) and
`R0 / (1 - a/28) ≤ 1` (`skin_angular_energy`).

**Melanin column.** The epidermal depth `tauOf P d f μmel μbase` depends on thickness `d` and
melanin `f` through the column `d f` and the bloodless baseline only: at equal column, two
epidermides differ by `P (d₂ - d₁) μbase` (`tauOf_same_column`), and without baseline absorption
they are indistinguishable at every wavelength (`albedo_same_column_no_base`). Measured
(lightusd-assets `skin/reports/identifiability.md`): along the column the albedo moves by at most
0.0086, below the model's 0.012 RMS error on measured skin.
No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.LightBsdfSkinAngular

open MtlxSpec.LightBsdfSkin

/-- SPEC: EXT-004 skin. Historical `lbs_skin_angular`: the angular factor of the skin lobe. -/
def angF (a μ : ℚ) : ℚ := (1 - a * (1 - μ) ^ 6) / (1 - a / 28)

/-- SPEC: EXT-004 skin. The former angular constant, retained for comparison. -/
def angA : ℚ := 970 / 1000

theorem angF_mem {a μ : ℚ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    0 ≤ angF a μ ∧ angF a μ ≤ 1 / (1 - a / 28) := by
  have hp0 : 0 ≤ (1 - μ) ^ 6 := pow_nonneg (by linarith) 6
  have hp1 : (1 - μ) ^ 6 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hd : 0 < 1 - a / 28 := by linarith
  unfold angF
  constructor
  · apply div_nonneg _ hd.le
    nlinarith
  · apply div_le_div_of_nonneg_right _ hd.le
    nlinarith

/-- `f(μ_i) f(μ_o)` is symmetric: the factor itself is reciprocal. -/
theorem angF_symm (a μi μo : ℚ) : angF a μi * angF a μo = angF a μo * angF a μi := mul_comm _ _

/-- Normalizing at normal incidence cancels the cosine-mean correction. -/
theorem angF_normal_ratio {a : ℚ} (ha : a ≤ 1) (μ : ℚ) :
    angF a μ / angF a 1 = 1 - a * (1 - μ) ^ 6 := by
  have hd : 1 - a / 28 ≠ 0 := by linarith
  have hd28 : 28 - a ≠ 0 := by linarith
  simp only [angF, sub_self, zero_pow (by decide : 6 ≠ 0), mul_zero, sub_zero]
  field_simp

/-- A nonnegative angular coefficient cannot recover a deficit already present
in the normalized pass-through ratio T of the shared layers. -/
theorem angular_ratio_le_through {a T : ℚ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 ≤ T) (μ : ℚ) :
    T * (angF a μ / angF a 1) ≤ T := by
  rw [angF_normal_ratio ha1]
  exact mul_le_of_le_one_right ht (sub_le_self _ (mul_nonneg ha (by positivity)))

/-- In the former view-only model, swapping the directions in the cosine-divided skin term exposes the difference
in view-only transmission. The two angular factors cancel from the symmetry test
when nonzero. T includes any coat transmission. -/
theorem skin_swap_difference (ρ Ti To a μi μo : ℚ) :
    ρ * To * angF a μi * angF a μo - ρ * Ti * angF a μo * angF a μi =
      ρ * (To - Ti) * angF a μi * angF a μo := by ring

theorem integral_two_mul_one_sub_pow :
    ∫ x in (0 : ℝ)..1, 2 * x * (1 - x) ^ 6 = 1 / 28 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -(2 / 7) * x * (1 - x) ^ 7 - 2 / 56 * (1 - x) ^ 8)
        (2 * x * (1 - x) ^ 6) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow 7
    have h2 := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow 8
    have h3 := (((hasDerivAt_id x).const_mul (-(2 / 7) : ℝ)).mul h1).sub (h2.const_mul (2 / 56 : ℝ))
    convert h3 using 1
    · ext y; simp only [id, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    · simp only [id]; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

/-- **The angular factor has cosine-weighted mean 1.** -/
theorem angF_mean (a : ℚ) (ha : a < 28) :
    ∫ x in (0 : ℝ)..1, 2 * x * ((1 - (a : ℝ) * (1 - x) ^ 6) / (1 - (a : ℝ) / 28)) = 1 := by
  have hd : (1 : ℝ) - a / 28 ≠ 0 := by
    have : (a : ℝ) < 28 := by exact_mod_cast ha
    intro h; linarith [show (a : ℝ) / 28 = 1 by linarith]
  have e : (fun x : ℝ => 2 * x * ((1 - (a : ℝ) * (1 - x) ^ 6) / (1 - (a : ℝ) / 28))) =
      fun x => (1 / (1 - (a : ℝ) / 28)) * (2 * x - (a : ℝ) * (2 * x * (1 - x) ^ 6)) := by
    ext x; field_simp
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by
      apply Continuous.intervalIntegrable; fun_prop) (by
      apply Continuous.intervalIntegrable; fun_prop)]
  have h2 : ∫ x in (0 : ℝ)..1, 2 * x = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  have h3 : ∫ x in (0 : ℝ)..1, (a : ℝ) * (2 * x * (1 - x) ^ 6) = (a : ℝ) / 28 := by
    rw [intervalIntegral.integral_const_mul, integral_two_mul_one_sub_pow]; ring
  rw [h2, h3]
  have h28 : (28 : ℝ) - a ≠ 0 := by
    have : (a : ℝ) < 28 := by exact_mod_cast ha
    linarith
  field_simp

/-- **Directional albedo of the skin lobe.** The lobe `ρ/π f(μ_o) f(μ_i) μ_i`, integrated over the incident
hemisphere (`∫ dω = 2π ∫₀¹ dμ_i`), returns `ρ f(μ_o)`. In LightRT the lobe also carries the specular and coat
pass-through weights, each in `[0, 1]`, which only lower it. -/
theorem skin_lobe_directional (a : ℚ) (ha : a < 28) (ρ fo : ℝ) :
    ∫ x in (0 : ℝ)..1, 2 * x * (ρ * fo * ((1 - (a : ℝ) * (1 - x) ^ 6) / (1 - (a : ℝ) / 28))) = ρ * fo := by
  have e : (fun x : ℝ => 2 * x * (ρ * fo * ((1 - (a : ℝ) * (1 - x) ^ 6) / (1 - (a : ℝ) / 28)))) =
      fun x => (ρ * fo) * (2 * x * ((1 - (a : ℝ) * (1 - x) ^ 6) / (1 - (a : ℝ) / 28))) := by
    ext x; ring
  rw [e, intervalIntegral.integral_const_mul, angF_mean a ha, mul_one]

/-- With back-scatter at most `R0`, the skin albedo is at most `R0`. -/
theorem albedo_le_R0 {c : SkinCoef} (hc : c.Valid) (hB : c.B ≤ c.R0) {τ u : ℚ} (ht : 0 ≤ τ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : albedo c τ u ≤ c.R0 := by
  have hT0 : 0 ≤ te τ ^ 2 := by positivity
  have hT1 : te τ ^ 2 ≤ 1 := by
    have := te_le_one ht; have := te_pos ht
    nlinarith
  have hw0 : 0 ≤ (1 - u) ^ 2 := by positivity
  have hw1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
  have hr := rd_le_R0 hc hu0 hu1
  unfold albedo
  have h1 : te τ ^ 2 * rd c u ≤ te τ ^ 2 * c.R0 := mul_le_mul_of_nonneg_left hr hT0
  have h2 : c.B * (1 - te τ ^ 2) * (1 - u) ^ 2 ≤ c.R0 * (1 - te τ ^ 2) := by
    have : c.B * (1 - u) ^ 2 ≤ c.R0 := by nlinarith [hc.B_nn]
    nlinarith
  nlinarith

/-- Directional bound for the former sixth-power profile. -/
theorem skin_angular_bound {τ u μ : ℚ} (ht : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    albedo fittedCoef τ u * angF angA μ ≤ 837 / 1000 := by
  obtain ⟨hf0, hf1⟩ := angF_mem (a := angA) (by norm_num [angA]) (by norm_num [angA]) h0 h1
  have hA1 := albedo_le_R0 fittedCoef_valid (by norm_num [fittedCoef]) ht hu0 hu1
  calc albedo fittedCoef τ u * angF angA μ ≤ fittedCoef.R0 * (1 / (1 - angA / 28)) :=
        mul_le_mul hA1 hf1 hf0 (by norm_num [fittedCoef])
    _ ≤ 837 / 1000 := by norm_num [fittedCoef, angA]

/-- **No energy from the angular factor.** For the baseline constants, the skin lobe's directional
albedo `ρ f(μ_o)` (the incident integral of `f(μ_i)` is 1 by `angF_mean`) is in `[0, 1]`. -/
theorem skin_angular_energy {τ u μ : ℚ} (ht : 0 ≤ τ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (h0 : 0 ≤ μ)
    (h1 : μ ≤ 1) :
    0 ≤ albedo fittedCoef τ u * angF angA μ ∧ albedo fittedCoef τ u * angF angA μ ≤ 1 := by
  obtain ⟨hf0, hf1⟩ := angF_mem (a := angA) (by norm_num [angA]) (by norm_num [angA]) h0 h1
  have hA0 := (albedo_mem01 fittedCoef_valid ht hu0 hu1).1
  exact ⟨mul_nonneg hA0 hf0, (skin_angular_bound ht hu0 hu1 h0 h1).trans (by norm_num)⟩

/-- SPEC: EXT-004 skin. Cosine-divided skin contribution times π, before material
mixing. Ti, To and Tn include coat and specular transmission in the incoming,
outgoing and normal directions. -/
def reciprocalSkin (ρ Ti To Tn μi μo : ℚ) : ℚ :=
  min (min Ti To) (Tn * ρ * (angF angA μi * angF angA μo))

theorem reciprocalSkin_swap (ρ Ti To Tn μi μo : ℚ) :
    reciprocalSkin ρ Ti To Tn μi μo = reciprocalSkin ρ To Ti Tn μo μi := by
  unfold reciprocalSkin
  rw [min_comm Ti To, mul_comm (angF angA μi)]

/-- The coefficient stays inside both layer budgets, even when either is zero. -/
theorem reciprocalSkin_budget {ρ Ti To Tn μi μo : ℚ}
    (hr : 0 ≤ ρ) (hi : 0 ≤ Ti) (ho : 0 ≤ To) (hn : 0 ≤ Tn)
    (i0 : 0 ≤ μi) (i1 : μi ≤ 1) (o0 : 0 ≤ μo) (o1 : μo ≤ 1) :
    0 ≤ reciprocalSkin ρ Ti To Tn μi μo ∧ reciprocalSkin ρ Ti To Tn μi μo ≤ min Ti To := by
  have fi := (angF_mem (a := angA) (by norm_num [angA]) (by norm_num [angA]) i0 i1).1
  have fo := (angF_mem (a := angA) (by norm_num [angA]) (by norm_num [angA]) o0 o1).1
  exact ⟨le_min (le_min hi ho) (mul_nonneg (mul_nonneg hn hr) (mul_nonneg fi fo)), min_le_left _ _⟩

/-! ### Composition of reflected energy budgets -/

/-- SPEC: EXT-004. Directional energy of a two-way linear material mix. -/
def mixEnergy (x y w : ℚ) : ℚ := (1 - w) * x + w * y

theorem mixEnergy_le {x y w u : ℚ} (hx : x ≤ u) (hy : y ≤ u)
    (h0 : 0 ≤ w) (h1 : w ≤ 1) : mixEnergy x y w ≤ u := by
  unfold mixEnergy
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left hy h0]

/-- SPEC: EXT-004. One channel of integrated elastic reflection. Each input
already includes its own applicable pass-through weights. The metal and glass
branches include their compensation lobes. -/
def layeredReturn (coat spec metal glass base sub skin m t s w : ℚ) : ℚ :=
  coat + mixEnergy (mixEnergy (spec + mixEnergy base (mixEnergy sub skin w) s) glass t) metal m

/-- With C the remaining budget after coat and D the remaining budget after
coat and dielectric reflection, the complete mixture fits in one. These are
integrated lobe hypotheses, not an assertion of numerical GGX quadrature. -/
theorem layeredReturn_le_one {coat spec metal glass base sub skin C D m t s w : ℚ}
    (hc : coat + C ≤ 1) (hs : spec + D ≤ C) (hm : metal ≤ C) (hg : glass ≤ C)
    (hb : base ≤ D) (hu : sub ≤ D) (hk : skin ≤ D)
    (mm : m ∈ Set.Icc (0 : ℚ) 1) (tt : t ∈ Set.Icc (0 : ℚ) 1)
    (ss : s ∈ Set.Icc (0 : ℚ) 1) (ww : w ∈ Set.Icc (0 : ℚ) 1) :
    layeredReturn coat spec metal glass base sub skin m t s w ≤ 1 := by
  have h := mixEnergy_le hb (mixEnergy_le hu hk ww.1 ww.2) ss.1 ss.2
  have hd := (add_le_add_right h spec).trans hs
  exact (add_le_add_right (mixEnergy_le (mixEnergy_le hd hg tt.1 tt.2) hm mm.1 mm.2) coat).trans hc

/-- The final min selects an existing finite operand, with no additional
roundoff. Absolute input errors therefore enter by max, not sum. -/
theorem cap_stability {Ti To target ti to' x e : ℚ}
    (hi : |ti - Ti| ≤ e) (ho : |to' - To| ≤ e) (hx : |x - target| ≤ e) :
    |min (min ti to') x - min (min Ti To) target| ≤ e := by
  rw [abs_le] at hi ho hx ⊢
  rcases hi with ⟨hi, hi'⟩
  rcases ho with ⟨ho, ho'⟩
  rcases hx with ⟨hx, hx'⟩
  constructor
  · rw [le_sub_iff_add_le]
    have h := min_le_left (min Ti To) target
    have a := h.trans (min_le_left Ti To)
    have b := h.trans (min_le_right Ti To)
    have c := min_le_right (min Ti To) target
    exact le_min (le_min (by linarith) (by linarith)) (by linarith)
  · rw [sub_le_comm]
    have h := min_le_left (min ti to') x
    have a := h.trans (min_le_left ti to')
    have b := h.trans (min_le_right ti to')
    have c := min_le_right (min ti to') x
    exact le_min (le_min (by linarith) (by linarith)) (by linarith)

/-! ### Melanin column -/

/-- At equal melanin column `d₁ f₁ = d₂ f₂`, the epidermal depths differ only through the baseline. -/
theorem tauOf_same_column {P d₁ f₁ d₂ f₂ μmel μbase : ℚ} (h : d₁ * f₁ = d₂ * f₂) :
    tauOf P d₂ f₂ μmel μbase - tauOf P d₁ f₁ μmel μbase = P * (d₂ - d₁) * μbase := by
  unfold tauOf
  linear_combination (P * μbase - P * μmel) * h

/-- Without baseline absorption, an epidermis `k` times thicker with `1/k` the melanin gives the same
depth, so the same albedo at every wavelength: reflectance fixes only the column. -/
theorem albedo_same_column_no_base (c : SkinCoef) {P d f μmel k u : ℚ} (hk : k ≠ 0) :
    albedo c (tauOf P (k * d) (f / k) μmel 0) u = albedo c (tauOf P d f μmel 0) u := by
  congr 1
  unfold tauOf
  field_simp
  ring

end MtlxSpec.LightBsdfSkinAngular
