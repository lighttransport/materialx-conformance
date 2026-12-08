import MtlxSpec.ThinFilmSubstrate

/-!
# Airy reflectance of a lossless dielectric thin film
SPEC: MaterialX.PBRSpec.md L572-590
`dielectric_bsdf` with `thinfilm_thickness > 0` modulates its Fresnel term with the Airy
reflectance of a film between two dielectric interfaces (reference: `mx_fresnel_airy`, a
Belcour–Barla series). Per polarization, with real amplitude reflection coefficients `a = r₁₂`,
`b = r₂₃` and round-trip phase `φ` (`c = cos φ`), the coherent sum of all internal
reflections is

  `R = (a² + b² + 2abc) / (1 + a²b² + 2abc)`,  `T = (1-a²)(1-b²) / (1 + a²b² + 2abc)`.

`airyReflectance_eq_normSq` identifies `R` with `|(a + b e^{iφ}) / (1 + ab e^{iφ})|²`.
For `a², b² ≤ 1` with `(ab)² < 1`, `airy_energy` proves `R + T = 1`, and
`airyReflectance_range` proves `0 ≤ R ≤ 1`. `airyIncoherent` is the phase-free (zeroth)
term of the reference series, `R₁₂ + (1-R₁₂)² R₂₃ / (1 - R₁₂R₂₃)`, and also lies in `[0,1]`.
-/
namespace MtlxSpec
open Complex

/-- SPEC: MaterialX.PBRSpec.md L572-590. Common Airy denominator. -/
noncomputable def airyDenom (a b c : ℝ) : ℝ := 1 + a^2*b^2 + 2*a*b*c

/-- SPEC: MaterialX.PBRSpec.md L572-590. Airy film reflectance for one polarization. -/
noncomputable def airyReflectance (a b c : ℝ) : ℝ := (a^2 + b^2 + 2*a*b*c) / airyDenom a b c

/-- SPEC: MaterialX.PBRSpec.md L572-590. Airy film transmittance for one polarization
(power, including the substrate admittance ratio). -/
noncomputable def airyTransmittance (a b c : ℝ) : ℝ := (1-a^2)*(1-b^2) / airyDenom a b c

theorem airyDenom_pos {a b c : ℝ} (hab : (a*b)^2 < 1) (hc : c^2 ≤ 1) : 0 < airyDenom a b c := by
  unfold airyDenom
  nlinarith [sq_nonneg (a*b + c), sq_nonneg (a*b - c), sq_nonneg (a*b*c + 1),
    mul_nonneg (sq_nonneg (a*b)) (sub_nonneg.mpr hc)]

theorem airy_energy {a b c : ℝ} (hab : (a*b)^2 < 1) (hc : c^2 ≤ 1) :
    airyReflectance a b c + airyTransmittance a b c = 1 := by
  have h := (airyDenom_pos hab hc).ne'
  unfold airyReflectance airyTransmittance
  rw [← add_div, div_eq_one_iff_eq h]
  unfold airyDenom; ring

theorem airyTransmittance_nonneg {a b c : ℝ} (ha : a^2 ≤ 1) (hb : b^2 ≤ 1)
    (hab : (a*b)^2 < 1) (hc : c^2 ≤ 1) : 0 ≤ airyTransmittance a b c :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) (airyDenom_pos hab hc).le

theorem airyReflectance_range {a b c : ℝ} (ha : a^2 ≤ 1) (hb : b^2 ≤ 1)
    (hab : (a*b)^2 < 1) (hc : c^2 ≤ 1) :
    0 ≤ airyReflectance a b c ∧ airyReflectance a b c ≤ 1 := by
  refine ⟨div_nonneg ?_ (airyDenom_pos hab hc).le, ?_⟩
  · nlinarith [sq_nonneg (a + b*c), mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hc)]
  · linarith [airy_energy hab hc, airyTransmittance_nonneg ha hb hab hc]

/-- The closed form is the squared modulus of the summed amplitude series. -/
theorem airyReflectance_eq_normSq (a b φ : ℝ) :
    airyReflectance a b (Real.cos φ) =
      Complex.normSq ((a + b * exp (φ * I)) / (1 + a * b * exp (φ * I))) := by
  rw [Complex.normSq_div]
  have he : exp (φ * I) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hs := Real.sin_sq_add_cos_sq φ
  have h1 : Complex.normSq (a + b * exp (φ * I)) = a^2 + b^2 + 2*a*b*Real.cos φ := by
    rw [he, Complex.normSq_apply]; simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination b^2 * hs
  have h2 : Complex.normSq (1 + a * b * exp (φ * I)) = airyDenom a b (Real.cos φ) := by
    rw [he, Complex.normSq_apply]; simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im]
    unfold airyDenom; linear_combination (a*b)^2 * hs
  rw [h1, h2]; rfl

/-- SPEC: MaterialX.PBRSpec.md L572-590. Phase-free term of the reference Airy series. -/
noncomputable def airyIncoherent (R12 R23 : ℝ) : ℝ := R12 + (1-R12)^2*R23 / (1 - R12*R23)

theorem airyIncoherent_eq {R12 R23 : ℝ} (h : R12*R23 < 1) :
    airyIncoherent R12 R23 = 1 - (1-R12)*(1-R23) / (1 - R12*R23) := by
  have : (1 - R12*R23) ≠ 0 := by linarith
  unfold airyIncoherent; field_simp; ring

theorem airyIncoherent_range {R12 R23 : ℝ} (h1 : 0 ≤ R12 ∧ R12 ≤ 1) (h2 : 0 ≤ R23 ∧ R23 ≤ 1)
    (h : R12*R23 < 1) : 0 ≤ airyIncoherent R12 R23 ∧ airyIncoherent R12 R23 ≤ 1 := by
  have hd : 0 < 1 - R12*R23 := by linarith
  rw [airyIncoherent_eq h]
  constructor
  · rw [sub_nonneg, div_le_one hd]; nlinarith
  · have : 0 ≤ (1-R12)*(1-R23) / (1 - R12*R23) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
    linarith

/-- Exact rational Airy reflectance for drift-checked vectors. -/
def airyReflectanceQ (a b c : ℚ) : ℚ := (a^2 + b^2 + 2*a*b*c) / (1 + a^2*b^2 + 2*a*b*c)

theorem airyReflectanceQ_cast (a b c : ℚ) :
    ((airyReflectanceQ a b c : ℚ) : ℝ) = airyReflectance a b c := by
  simp [airyReflectanceQ, airyReflectance, airyDenom]

/-- Vectors: in phase (`c = 1`) the film acts as one interface `((a+b)/(1+ab))²`; at
`c = -1` (quarter-wave) a matched film `a = b` is antireflective. -/
theorem airyReflectanceQ_vectors :
    airyReflectanceQ (1/5) (1/5) 1 = 100/676 ∧
    airyReflectanceQ (1/5) (1/5) (-1) = 0 ∧
    airyReflectanceQ (1/5) (-1/10) 0 = 125/2501 ∧
    airyReflectanceQ (1/2) (1/3) (1/2) = 19/43 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [airyReflectanceQ]

end MtlxSpec
