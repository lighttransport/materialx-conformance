import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Passive thin-film admittance and channel reflection
SPEC: MaterialX.PBRSpec.md L572-590
A lossless film transforms a passive substrate admittance by a real transfer
matrix. Nonnegative real part is preserved, hence reflected power is in [0,1].
The transfer statement includes propagating and evanescent parameterizations;
no assumptions about a sampled RGB fit are used.
-/
namespace MtlxSpec
open Complex

/-- SPEC: MaterialX.PBRSpec.md L572-590. Reflection amplitude at a channel interface. -/
noncomputable def admittanceReflection (incident : ℝ) (substrate : ℂ) : ℂ :=
  ((incident:ℂ)-substrate)/((incident:ℂ)+substrate)

theorem admittance_power_difference (a : ℝ) (y : ℂ) :
    normSq ((a:ℂ)+y)-normSq ((a:ℂ)-y)=4*a*y.re := by
  simp [normSq_apply]
  ring

/-- A passive substrate cannot amplify reflected power. -/
theorem admittanceReflection_power_le_one (a : ℝ) (y : ℂ)
    (ha : 0 ≤ a) (hy : 0 ≤ y.re) (hd : (a:ℂ)+y ≠ 0) :
    normSq (admittanceReflection a y) ≤ 1 := by
  unfold admittanceReflection
  rw [normSq_div, div_le_one (normSq_pos.mpr hd)]
  have h := admittance_power_difference a y
  nlinarith [mul_nonneg ha hy]

/-- Real transfer coefficients: the imaginary off-diagonal entries express the
phase propagation of a lossless film. Common positive matrix scaling is allowed. -/
noncomputable def filmAdmittance (a b c d : ℝ) (y : ℂ) : ℂ :=
  ((a:ℂ)*y+I*(b:ℂ))/(I*(c:ℂ)*y+(d:ℂ))

theorem filmAdmittance_real (a b c d : ℝ) (y : ℂ) :
    (filmAdmittance a b c d y).re =
      (a*d+b*c)*y.re/normSq (I*(c:ℂ)*y+(d:ℂ)) := by
  unfold filmAdmittance
  simp only [div_re, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_im, add_im]
  ring

/-- The transfer map preserves the passive (right-half-plane) domain. -/
theorem filmAdmittance_passive (a b c d : ℝ) (y : ℂ)
    (hy : 0 ≤ y.re) (hdet : 0 ≤ a*d+b*c) :
    0 ≤ (filmAdmittance a b c d y).re := by
  rw [filmAdmittance_real]
  exact div_nonneg (mul_nonneg hdet hy) (normSq_nonneg _)

/-- Propagating film transfer coefficients preserve passivity for every phase. -/
theorem film_propagating_passive (phase admittance : ℝ) (y : ℂ)
    (hy : 0 ≤ y.re) (hn : admittance ≠ 0) :
    0 ≤ (filmAdmittance (Real.cos phase) (-admittance*Real.sin phase)
      (-Real.sin phase/admittance) (Real.cos phase) y).re := by
  apply filmAdmittance_passive _ _ _ _ y hy
  have he : Real.cos phase*Real.cos phase+
      (-admittance*Real.sin phase)*(-Real.sin phase/admittance)=1 := by
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq phase]
  rw [he]
  norm_num

/-- Stable evanescent parameterization uses tanh(beta) rather than overflowing
cosh/sinh; its nonnegative determinant is sufficient for passivity. -/
theorem film_evanescent_passive (t κ : ℝ) (y : ℂ) (hy : 0 ≤ y.re)
    (hκ : κ ≠ 0) (ht : -1 ≤ t ∧ t ≤ 1) :
    0 ≤ (filmAdmittance 1 (κ*t) (-t/κ) 1 y).re := by
  apply filmAdmittance_passive _ _ _ _ y hy
  have he : (1:ℝ)*1+(κ*t)*(-t/κ)=1-t^2 := by field_simp; ring
  rw [he]
  nlinarith [sq_nonneg t]

/-- Per-channel film-reflection bound, provided the nondegenerate outer interface
is evaluated using passive transfer coefficients. -/
theorem film_reflected_power_le_one (incident a b c d : ℝ) (y : ℂ)
    (hi : 0 ≤ incident) (hy : 0 ≤ y.re) (hdet : 0 ≤ a*d+b*c)
    (hd : (incident:ℂ)+filmAdmittance a b c d y ≠ 0) :
    normSq (admittanceReflection incident (filmAdmittance a b c d y)) ≤ 1 :=
  admittanceReflection_power_le_one incident _ hi (filmAdmittance_passive _ _ _ _ y hy hdet) hd

end MtlxSpec
