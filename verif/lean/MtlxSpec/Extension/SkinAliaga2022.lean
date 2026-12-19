import MtlxSpec.Extension.LightBsdfSkin

/-!
EXT-SUPPORT: EXT-004 skin — the optical model of Aliaga, Hery, Xia, "Estimation of Spectral Biophysical
Skin Properties from Captured RGB Albedo", Computer Graphics Forum 41(2), 2022 (arXiv:2201.10695),
Sec. 3.1 and Appendix A (Table 2), and its relation to `MtlxSpec.LightBsdfSkin`.

The chromophore spectra (eumelanin, pheomelanin, haemoglobin, bilirubin, β-carotene, baseline) and
the Mie factor `(λ/500)^-b` are real powers or tables, so they enter as values; everything the paper
composes from them is a computable `def` over `ℚ`.

What this file establishes:
* Eq. 1 (`chromAbs = V p ε / w`) and Table 2 (`hbAbs = 2.303 p ε / w`) disagree by the factor 2.303
  for haemoglobin (`eq1_table2_disagree`): the printed Eq. 1 omits the decadic factor that Table 2
  applies. (Table 2 also attributes it to "ln(0)"; ln 10 = 2.302585….)
* The stated g(λ) = 0.62 + 0.29e-3 λ gives 0.7302 at 380 nm and 0.8462 at 780 nm
  (`gAniso_380`, `gAniso_780`); the text's "0.84 at 780 nm" is not its value (`gAniso_780_ne_text`).
  On 380-780 nm, 0 < g < 1, so μ_s = μ_s' / (1 - g) is defined (`gAniso_mem`).
* Eq. 2: μ_s'(λ_r) = a (`musp_ref`); μ_s' is positive and non-increasing in λ (`musp_pos`,
  `musp_antitone`, `rayleigh_antitone`).
* The layer compositions are convex mixes (`muaEpi_mem`), monotone in melanin and blood volume when
  the pigment absorbs more than what it displaces (`muaEpi_mono`, `muaDerm_mono`).
* Implementation link: our epidermal depth `tauOf` and dermal absorption `muD` are the paper's
  compositions with β-carotene and bilirubin set to zero, eumelanin share φ_m and oxygen saturation
  S = 1 - φ_h (`tauOf_eq_paper`, `muD_eq_paper`); the omitted chromophores contribute exactly
  `V_b (μ_bil + μ_βc,d)` and `(1 - V_m) μ_βc,e` (`muaDerm_omitted`, `muaEpi_omitted`); the
  NIST-calibrated dermis (bloodless absorption scaled by `kb`) is the paper's with `kb μ_base`, and
  differs in the baseline-only comparison for nonzero baseline, Vb ≠ 1 and `kb ≠ 1` (`muD_calibrated_ne_paper`).

No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.SkinAliaga2022

open MtlxSpec.LightBsdfSkin

/-! ### Eq. 1 and Table 2 -/

/-- SPEC: arXiv:2201.10695 Eq. 1, one chromophore: `V p ε / w` (cm⁻¹ for p in g/L, ε in cm⁻¹/M,
w in g/mol). -/
def chromAbs (V p ε w : ℚ) : ℚ := V * p * ε / w

/-- SPEC: arXiv:2201.10695 Table 2, haemoglobin: `2.303 p ε / w`. -/
def hbAbs (p ε w : ℚ) : ℚ := 2303 / 1000 * p * ε / w

/-- SPEC: arXiv:2201.10695 Eq. 1 and Appendix A, extinction convention.
Supply 1 for the printed equation or a rational approximation to ln(10) for decadic data. -/
def scaledAbs (k p ε w : ℚ) : ℚ := k * chromAbs 1 p ε w

theorem scaledAbs_volume (k V p ε w : ℚ) :
    V * scaledAbs k p ε w = k * chromAbs V p ε w := by
  unfold scaledAbs chromAbs
  ring

theorem hbAbs_eq_scaled (p ε w : ℚ) : hbAbs p ε w = 2303 / 1000 * chromAbs 1 p ε w := by
  unfold hbAbs chromAbs; ring

/-- Eq. 1 as printed and Table 2 give different haemoglobin absorption for any non-zero data. -/
theorem eq1_table2_disagree {p ε w : ℚ} (hp : p ≠ 0) (hε : ε ≠ 0) (hw : w ≠ 0) :
    hbAbs p ε w ≠ chromAbs 1 p ε w := by
  intro h
  rw [hbAbs_eq_scaled] at h
  have h0 : chromAbs 1 p ε w = 0 := by linarith
  unfold chromAbs at h0
  have : (1 : ℚ) * p * ε / w ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero hp) hε) hw
  exact this h0

/-! ### Layer absorption (Sec. 3.1.2) -/

/-- SPEC: arXiv:2201.10695 Sec. 3.1.2, epidermis:
`μ_ae = V_m (φ_m μ_eu + (1 - φ_m) μ_ph) + (1 - V_m)(μ_βc + μ_base)`. -/
def muaEpi (Vm φm μeu μph μbc μbase : ℚ) : ℚ :=
  Vm * (φm * μeu + (1 - φm) * μph) + (1 - Vm) * (μbc + μbase)

/-- SPEC: arXiv:2201.10695 Sec. 3.1.2, dermis:
`μ_ad = V_b (φ_h μ_hb + (1 - φ_h) μ_hbO2 + μ_bil + μ_βc) + (1 - V_b) μ_base` (φ_h: deoxy share). -/
def muaDerm (Vb φh μhb μhbo2 μbil μbc μbase : ℚ) : ℚ :=
  Vb * (φh * μhb + (1 - φh) * μhbo2 + μbil + μbc) + (1 - Vb) * μbase

/-- A convex mix stays between its ends. -/
theorem mix_mem {V a b : ℚ} (h0 : 0 ≤ V) (h1 : V ≤ 1) :
    min a b ≤ V * a + (1 - V) * b ∧ V * a + (1 - V) * b ≤ max a b := by
  have ha := min_le_left a b; have hb := min_le_right a b
  have ha' := le_max_left a b; have hb' := le_max_right a b
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 ha), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb),
    mul_nonneg h0 (sub_nonneg.2 ha'), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb')]

/-- The epidermis absorbs between its melanin mix and its melanin-free tissue. -/
theorem muaEpi_mem {Vm φm μeu μph μbc μbase : ℚ} (h0 : 0 ≤ Vm) (h1 : Vm ≤ 1) :
    min (φm * μeu + (1 - φm) * μph) (μbc + μbase) ≤ muaEpi Vm φm μeu μph μbc μbase ∧
      muaEpi Vm φm μeu μph μbc μbase ≤ max (φm * μeu + (1 - φm) * μph) (μbc + μbase) :=
  mix_mem h0 h1

theorem muaEpi_mono {V₁ V₂ φm μeu μph μbc μbase : ℚ} (h : V₁ ≤ V₂)
    (hm : μbc + μbase ≤ φm * μeu + (1 - φm) * μph) :
    muaEpi V₁ φm μeu μph μbc μbase ≤ muaEpi V₂ φm μeu μph μbc μbase := by
  unfold muaEpi; nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.2 hm)]

theorem muaDerm_mono {V₁ V₂ φh μhb μhbo2 μbil μbc μbase : ℚ} (h : V₁ ≤ V₂)
    (hb : μbase ≤ φh * μhb + (1 - φh) * μhbo2 + μbil + μbc) :
    muaDerm V₁ φh μhb μhbo2 μbil μbc μbase ≤ muaDerm V₂ φh μhb μhbo2 μbil μbc μbase := by
  unfold muaDerm; nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.2 hb)]

/-! ### Scattering (Sec. 3.1.3) -/

/-- SPEC: arXiv:2201.10695 Eq. 2 with `xr = (λ/λ_r)^-4` and `xm = (λ/λ_r)^-b_Mie`. -/
def musp (a fRay xr xm : ℚ) : ℚ := a * (fRay * xr + (1 - fRay) * xm)

/-- SPEC: arXiv:2201.10695 Eq. 2, the Rayleigh factor `(λ/500)^-4`. -/
def rayleigh (l : ℚ) : ℚ := (500 / l) ^ 4

/-- SPEC: arXiv:2201.10695 Sec. 3.1.3, `g ≈ 0.62 + λ 0.29e-3`. -/
def gAniso (l : ℚ) : ℚ := 62 / 100 + l * 29 / 100000

theorem rayleigh_ref : rayleigh 500 = 1 := by norm_num [rayleigh]

/-- `a` is the reduced scattering at the reference wavelength. -/
theorem musp_ref (a fRay : ℚ) : musp a fRay (rayleigh 500) 1 = a := by
  simp [musp, rayleigh_ref]

theorem musp_pos {a fRay xr xm : ℚ} (ha : 0 < a) (f0 : 0 ≤ fRay) (f1 : fRay ≤ 1) (hr : 0 < xr) (hm : 0 < xm) :
    0 < musp a fRay xr xm := by
  unfold musp
  rcases eq_or_lt_of_le f0 with h | h
  · subst h; simpa using mul_pos ha hm
  · exact mul_pos ha (by nlinarith [mul_pos h hr, mul_nonneg (sub_nonneg.2 f1) hm.le])

theorem musp_antitone {a fRay r₁ r₂ m₁ m₂ : ℚ} (ha : 0 ≤ a) (f0 : 0 ≤ fRay) (f1 : fRay ≤ 1)
    (hr : r₂ ≤ r₁) (hm : m₂ ≤ m₁) : musp a fRay r₂ m₂ ≤ musp a fRay r₁ m₁ := by
  unfold musp
  apply mul_le_mul_of_nonneg_left _ ha
  nlinarith [mul_le_mul_of_nonneg_left hr f0, mul_le_mul_of_nonneg_left hm (sub_nonneg.2 f1)]

theorem rayleigh_antitone {l₁ l₂ : ℚ} (h0 : 0 < l₁) (h : l₁ ≤ l₂) : rayleigh l₂ ≤ rayleigh l₁ := by
  unfold rayleigh
  have h2 : 0 < l₂ := lt_of_lt_of_le h0 h
  have : 500 / l₂ ≤ 500 / l₁ := div_le_div_of_nonneg_left (by norm_num) h0 h
  exact pow_le_pow_left₀ (by positivity) this 4

theorem gAniso_380 : gAniso 380 = 7302 / 10000 := by norm_num [gAniso]
theorem gAniso_780 : gAniso 780 = 8462 / 10000 := by norm_num [gAniso]

/-- The text says g reaches 0.84 at 780 nm; the stated formula gives 0.8462. -/
theorem gAniso_780_ne_text : gAniso 780 ≠ 84 / 100 := by norm_num [gAniso]

theorem gAniso_mem {l : ℚ} (h0 : 380 ≤ l) (h1 : l ≤ 780) : 0 < gAniso l ∧ gAniso l < 1 := by
  unfold gAniso; constructor <;> nlinarith

/-! ### Relation to the shipped model -/

/-- Our epidermal optical depth is the paper's epidermis without β-carotene. -/
theorem tauOf_eq_paper (P d Vm φm μeu μph μbase : ℚ) :
    tauOf P d Vm (φm * μeu + (1 - φm) * μph) μbase = P * d * muaEpi Vm φm μeu μph 0 μbase := by
  unfold tauOf muaEpi; ring

/-- Our dermal absorption is the paper's dermis without bilirubin and β-carotene, with
oxygen saturation `S = 1 - φ_h`. -/
theorem muD_eq_paper (Vb S μhb μhbo2 μbase : ℚ) :
    muD Vb (S * μhbo2 + (1 - S) * μhb) μbase = muaDerm Vb (1 - S) μhb μhbo2 0 0 μbase := by
  unfold muD muaDerm; ring

/-- What the omitted chromophores add in the dermis. -/
theorem muaDerm_omitted (Vb φh μhb μhbo2 μbil μbc μbase : ℚ) :
    muaDerm Vb φh μhb μhbo2 μbil μbc μbase - muaDerm Vb φh μhb μhbo2 0 0 μbase = Vb * (μbil + μbc) := by
  unfold muaDerm; ring

/-- What the omitted β-carotene adds in the epidermis. -/
theorem muaEpi_omitted (Vm φm μeu μph μbc μbase : ℚ) :
    muaEpi Vm φm μeu μph μbc μbase - muaEpi Vm φm μeu μph 0 μbase = (1 - Vm) * μbc := by
  unfold muaEpi; ring

/-- Changing only the minor pigments' extinction convention leaves Hb untouched. -/
theorem derm_minor_delta (V φ hb oxy bil bc base k : ℚ) :
    muaDerm V φ hb oxy (k * bil) (k * bc) base - muaDerm V φ hb oxy bil bc base =
      V * (k - 1) * (bil + bc) := by
  unfold muaDerm
  ring

theorem epi_minor_delta (V φ eu ph bc base k : ℚ) :
    muaEpi V φ eu ph (k * bc) base - muaEpi V φ eu ph bc base =
      (1 - V) * (k - 1) * bc := by
  unfold muaEpi
  ring

/-- Full v3 dermal difference with packaged blood supplied as a coefficient.
No claim about the exponential approximation or the sign of the net difference. -/
theorem derm_v3_delta (V S hb oxy bil bc base kb packed : ℚ) :
    muD V packed (kb * base) - muaDerm V (1 - S) hb oxy bil bc base =
      V * (packed - (S * oxy + (1 - S) * hb) - bil - bc) + (1 - V) * (kb - 1) * base := by
  unfold muD muaDerm
  ring

/-- The baseline-only change differs from the reduced paper composition for kb ≠ 1,
non-zero baseline and Vb ≠ 1. -/
theorem muD_calibrated_ne_paper {Vb S μhb μhbo2 μbase kb : ℚ} (hV : Vb ≠ 1) (hb : μbase ≠ 0) (hk : kb ≠ 1) :
    muD Vb (S * μhbo2 + (1 - S) * μhb) (kb * μbase) ≠ muaDerm Vb (1 - S) μhb μhbo2 0 0 μbase := by
  rw [← muD_eq_paper]
  unfold muD
  intro h
  have h2 : (1 - Vb) * μbase * (kb - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hV (by linarith)
    · exact hb h4
  · exact hk (by linarith)

end MtlxSpec.SkinAliaga2022
