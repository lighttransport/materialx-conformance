import MtlxSpec.Extension.LightBsdfHalfPush
import MtlxSpec.Extension.LightBsdfHalfCap

/-! EXT-SUPPORT: EXT-003 — the visible-normal density of the `lb_half` sampler.

`lchange_pos` and `lchange_neg` are the `ℝ≥0∞` forms of `change_pos` and `change_neg`, which is the form of
`cap_law`. They are joined with `cap_law` in the theorems below. -/

namespace MtlxSpec.LightBsdf.HalfDensity

open MeasureTheory Set Real
open scoped ENNReal
open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.HalfChange MtlxSpec.LightBsdf.HalfPush

theorem lchange_pos {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in reflectMap a b c₀ '' Sp a b c₀, g q =
      ∫⁻ p in Sp a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 * cZ a b c₀ p.1 p.2 / Nz p.1 p.2) *
        g (reflectMap a b c₀ p) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (ℝ × ℝ))
    (measurableSet_Sp a b c₀) (f := reflectMap a b c₀) (f' := reflectDeriv a b c₀)
    (fun p hp => (hasFDerivAt_reflectMap a b c₀ hp.1).hasFDerivWithinAt) (injOn_Sp hs) g]
  refine setLIntegral_congr_fun (measurableSet_Sp a b c₀) fun p hp => ?_
  rw [det_reflectDeriv a b c₀ hp.1, abs_of_pos]
  have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 hp.1
  have := hp.2.1; have := hp.2.2
  positivity

theorem lchange_neg {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in reflectMap a b c₀ '' Sm a b c₀, g q =
      ∫⁻ p in Sm a b c₀, ENNReal.ofReal (-(4 * tdot a b c₀ p.1 p.2 * cZ a b c₀ p.1 p.2 / Nz p.1 p.2)) *
        g (reflectMap a b c₀ p) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (ℝ × ℝ))
    (measurableSet_Sm a b c₀) (f := reflectMap a b c₀) (f' := reflectDeriv a b c₀)
    (fun p hp => (hasFDerivAt_reflectMap a b c₀ hp.1).hasFDerivWithinAt) (injOn_Sm hs) g]
  refine setLIntegral_congr_fun (measurableSet_Sm a b c₀) fun p hp => ?_
  rw [det_reflectDeriv a b c₀ hp.1, abs_of_neg]
  have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 hp.1
  have h1 := hp.2.1; have h2 := hp.2.2
  have : 4 * tdot a b c₀ p.1 p.2 * cZ a b c₀ p.1 p.2 < 0 := by nlinarith
  exact div_neg_of_neg_of_pos this hN

open MtlxSpec.LightBsdf.HalfCap

/-- An integrand that may depend on the sign of `z`: `g₊` for `z > 0`, `g₋` otherwise. -/
noncomputable def Gpm (gp gm : ℝ × ℝ → ℝ≥0∞) (z φ : ℝ) : ℝ≥0∞ :=
  if 0 < z then gp (capXY z φ) else gm (capXY z φ)

theorem Gpm_periodic (gp gm : ℝ × ℝ → ℝ≥0∞) (z x : ℝ) :
    Gpm gp gm z (x + 2 * π) = Gpm gp gm z x := by
  unfold Gpm; split_ifs
  · exact capXY_periodic gp z x
  · exact capXY_periodic gm z x

/-- **The cap law with a sign-dependent integrand** (`z > 0` is the disk, `z < 0` the band). -/
theorem cap_law_pm (gp gm : ℝ × ℝ → ℝ≥0∞) (hgp : Measurable gp) (hgm : Measurable gm) {sz : ℝ}
    (h0 : 0 < sz) (h1 : sz ≤ 1) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, Gpm gp gm (1 - (1 + sz) * p.2) (2 * π * p.1) =
      ENNReal.ofReal ((2 * π)⁻¹ * (1 + sz)⁻¹) *
        ((∫⁻ q in {q : ℝ × ℝ | q.1 * q.1 + q.2 * q.2 < 1}, wCz q * gp q) +
          ∫⁻ q in {q : ℝ × ℝ | Real.sqrt (1 - sz * sz) * Real.sqrt (1 - sz * sz) < q.1 * q.1 + q.2 * q.2 ∧
            q.1 * q.1 + q.2 * q.2 < 1}, wCz q * gm q) := by
  have hsz : -1 < sz := by linarith
  have hmeas : Measurable fun p : ℝ × ℝ => Gpm gp gm (1 - (1 + sz) * p.2) (2 * π * p.1) := by
    have hc : Measurable fun p : ℝ × ℝ => capXY (1 - (1 + sz) * p.2) (2 * π * p.1) :=
      measurable_capXY.comp (show Measurable fun p : ℝ × ℝ => (1 - (1 + sz) * p.2, 2 * π * p.1) by fun_prop)
    unfold Gpm
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (hgp.comp hc) (hgm.comp hc)
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hmeas.aemeasurable]
  have inner : ∀ u2 : ℝ, ∫⁻ u1 in Ioo (0 : ℝ) 1, Gpm gp gm (1 - (1 + sz) * u2) (2 * π * u1) =
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ φ in Ioo (-π) π, Gpm gp gm (1 - (1 + sz) * u2) φ := fun u2 => by
    rw [lintegral_turn (fun φ => Gpm gp gm (1 - (1 + sz) * u2) φ),
      lintegral_shift _ (Gpm_periodic gp gm _)]
  have hpos : ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ φ in Ioo (-π) π, Gpm gp gm z φ =
      ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ φ in Ioo (-π) π, gp (capXY z φ) :=
    setLIntegral_congr_fun measurableSet_Ioo fun z hz =>
      setLIntegral_congr_fun measurableSet_Ioo fun φ _ => by simp [Gpm, hz.1]
  have hneg : ∫⁻ z in Ioo (-sz) 0, ∫⁻ φ in Ioo (-π) π, Gpm gp gm z φ =
      ∫⁻ z in Ioo (-sz) 0, ∫⁻ φ in Ioo (-π) π, gm (capXY z φ) :=
    setLIntegral_congr_fun measurableSet_Ioo fun z hz =>
      setLIntegral_congr_fun measurableSet_Ioo fun φ _ => by simp [Gpm, not_lt.2 hz.2.le]
  rw [lintegral_congr fun u2 => inner u2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_height (fun z => ∫⁻ φ in Ioo (-π) π, Gpm gp gm z φ) hsz,
    lintegral_Ioo_split _ (by linarith : -sz ≤ (0 : ℝ)) (by norm_num : (0 : ℝ) < 1),
    hpos, hneg, half_pos gp hgp, half_neg gm hgm h0 h1, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [add_comm]
  rfl

end MtlxSpec.LightBsdf.HalfDensity
