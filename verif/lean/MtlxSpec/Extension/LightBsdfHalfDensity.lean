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

/-- The half-vector `(c + s) / ‖c + s‖` of `c = (q, cz)` and the view `s = (a, b, c₀)`, in disk coordinates. -/
noncomputable def hvAt (a b c₀ : ℝ) (q : ℝ × ℝ) (cz : ℝ) : ℝ × ℝ :=
  ((q.1 + a) / Real.sqrt ((q.1 + a) ^ 2 + (q.2 + b) ^ 2 + (cz + c₀) ^ 2),
   (q.2 + b) / Real.sqrt ((q.1 + a) ^ 2 + (q.2 + b) ^ 2 + (cz + c₀) ^ 2))

/-- The half-vector of the upper cap point `(q, +√(1 - |q|²))`. -/
noncomputable def hvp (a b c₀ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  hvAt a b c₀ q (Real.sqrt (1 - (q.1 * q.1 + q.2 * q.2)))

/-- The half-vector of the lower cap point `(q, -√(1 - |q|²))`. -/
noncomputable def hvm (a b c₀ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  hvAt a b c₀ q (-Real.sqrt (1 - (q.1 * q.1 + q.2 * q.2)))

theorem measurable_hvp (a b c₀ : ℝ) : Measurable (hvp a b c₀) := by
  unfold hvp hvAt; fun_prop

theorem measurable_hvm (a b c₀ : ℝ) : Measurable (hvm a b c₀) := by
  unfold hvm hvAt; fun_prop

/-- **The half-vector map inverts the reflection map:** for a normal `n = (x, y, N)` with `n·s > 0`, the
half-vector of `c = R(n)` is `n`. -/
theorem hv_R {a b c₀ x y : ℝ} (hd : 0 < 1 - x * x - y * y)
    (ht : 0 < tdot a b c₀ x y) :
    hvAt a b c₀ (reflectMap a b c₀ (x, y)) (cZ a b c₀ x y) = (x, y) := by
  have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
  have e1 : cX a b c₀ x y + a = 2 * tdot a b c₀ x y * x := by unfold cX; ring
  have e2 : cY a b c₀ x y + b = 2 * tdot a b c₀ x y * y := by unfold cY; ring
  have e3 : cZ a b c₀ x y + c₀ = 2 * tdot a b c₀ x y * Nz x y := by unfold cZ; ring
  generalize tdot a b c₀ x y = t at ht e1 e2 e3
  generalize Nz x y = N at hN2 e1 e2 e3
  have hL : (2 * t * x) ^ 2 + (2 * t * y) ^ 2 + (2 * t * N) ^ 2 = (2 * t) ^ 2 := by
    linear_combination (4 * t ^ 2) * hN2
  unfold hvAt reflectMap
  simp only [e1, e2, e3, hL, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * t)]
  ext <;> simp <;> field_simp

theorem sqrt_R_pos {a b c₀ x y : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (hd : 0 < 1 - x * x - y * y)
    (hz : 0 < cZ a b c₀ x y) :
    Real.sqrt (1 - (cX a b c₀ x y * cX a b c₀ x y + cY a b c₀ x y * cY a b c₀ x y)) = cZ a b c₀ x y := by
  have u := reflect_unit hs hd
  rw [show 1 - (cX a b c₀ x y * cX a b c₀ x y + cY a b c₀ x y * cY a b c₀ x y) =
    cZ a b c₀ x y * cZ a b c₀ x y by nlinarith [u]]
  exact Real.sqrt_mul_self hz.le

theorem sqrt_R_neg {a b c₀ x y : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (hd : 0 < 1 - x * x - y * y)
    (hz : cZ a b c₀ x y < 0) :
    Real.sqrt (1 - (cX a b c₀ x y * cX a b c₀ x y + cY a b c₀ x y * cY a b c₀ x y)) = -cZ a b c₀ x y := by
  have u := reflect_unit hs hd
  rw [show 1 - (cX a b c₀ x y * cX a b c₀ x y + cY a b c₀ x y * cY a b c₀ x y) =
    (-cZ a b c₀ x y) * (-cZ a b c₀ x y) by nlinarith [u]]
  exact Real.sqrt_mul_self (by linarith)

/-- **The disk is the image of `Sp`, and the half-vector undoes the reflection there.** -/
theorem disk_to_Sp {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (hc₀ : 0 < c₀) (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in {q : ℝ × ℝ | q.1 * q.1 + q.2 * q.2 < 1}, wCz q * f (hvp a b c₀ q) =
      ∫⁻ p in Sp a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2) * f p := by
  rw [← image_pos hs hc₀, lchange_pos hs (fun q => wCz q * f (hvp a b c₀ q))]
  refine setLIntegral_congr_fun (measurableSet_Sp a b c₀) fun p hp => ?_
  obtain ⟨x, y⟩ := p
  obtain ⟨hd, ht, hz⟩ := hp
  have hN : 0 < Nz x y := Real.sqrt_pos.2 hd
  have hsq := sqrt_R_pos hs hd hz
  have hv : hvp a b c₀ (reflectMap a b c₀ (x, y)) = (x, y) := by
    unfold hvp; simp only [reflectMap]; rw [hsq]; exact hv_R hd ht
  have hw : wCz (reflectMap a b c₀ (x, y)) = ENNReal.ofReal (cZ a b c₀ x y)⁻¹ := by
    unfold wCz; simp only [reflectMap]; rw [hsq]
  simp only []
  rw [hv, hw, ← mul_assoc, ← ENNReal.ofReal_mul (by have := ht; have := hz; positivity)]
  congr 2
  field_simp

/-- **The band is the image of `Sm`, and the half-vector of the lower cap point undoes the reflection.** -/
theorem band_to_Sm {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (hc₀ : 0 < c₀) (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in {q : ℝ × ℝ | Real.sqrt (1 - c₀ * c₀) * Real.sqrt (1 - c₀ * c₀) < q.1 * q.1 + q.2 * q.2 ∧
        q.1 * q.1 + q.2 * q.2 < 1}, wCz q * f (hvm a b c₀ q) =
      ∫⁻ p in Sm a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2) * f p := by
  have hc1 : 0 ≤ 1 - c₀ * c₀ := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hset : {q : ℝ × ℝ | Real.sqrt (1 - c₀ * c₀) * Real.sqrt (1 - c₀ * c₀) < q.1 * q.1 + q.2 * q.2 ∧
        q.1 * q.1 + q.2 * q.2 < 1} = reflectMap a b c₀ '' Sm a b c₀ := by
    rw [image_neg hs hc₀]
    ext q
    simp only [Set.mem_ofPred_eq, Real.mul_self_sqrt hc1]
    exact and_comm
  rw [hset, lchange_neg hs (fun q => wCz q * f (hvm a b c₀ q))]
  refine setLIntegral_congr_fun (measurableSet_Sm a b c₀) fun p hp => ?_
  obtain ⟨x, y⟩ := p
  obtain ⟨hd, ht, hz⟩ := hp
  have hN : 0 < Nz x y := Real.sqrt_pos.2 hd
  have hsq := sqrt_R_neg hs hd hz
  have hv : hvm a b c₀ (reflectMap a b c₀ (x, y)) = (x, y) := by
    unfold hvm; simp only [reflectMap]; rw [hsq, neg_neg]; exact hv_R hd ht
  have hw : wCz (reflectMap a b c₀ (x, y)) = ENNReal.ofReal (-cZ a b c₀ x y)⁻¹ := by
    unfold wCz; simp only [reflectMap]; rw [hsq]
  simp only []
  rw [hv, hw, ← mul_assoc, ← ENNReal.ofReal_mul (by
    have : 4 * tdot a b c₀ x y * cZ a b c₀ x y / Nz x y < 0 := by
      have : 4 * tdot a b c₀ x y * cZ a b c₀ x y < 0 := by nlinarith
      exact div_neg_of_neg_of_pos this hN
    linarith)]
  congr 2
  have hne : cZ a b c₀ x y ≠ 0 := hz.ne
  field_simp

/-- **The law of the sampled half-vector.** With `s = (a, b, c₀)` a unit view with `c₀ > 0`, the half-vector
`n = (c + s)/‖c + s‖` of the cap point `c` drawn by `lb_half` has, for every measurable `f`,
`E[f(n_x, n_y)] = (2π(1 + c₀))⁻¹ ∫_{Sp ∪ Sm} (4 t / N) f(x, y) dx dy`,
with `t = n·s` and `N = n_z`. The measure `dx dy / N` is the area on the sphere, so the density with respect
to solid angle is `2 (n·s) / (π (1 + c₀))` on the hemisphere. -/
theorem half_density {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (hc₀ : 0 < c₀) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Gpm (fun q => f (hvp a b c₀ q)) (fun q => f (hvm a b c₀ q)) (1 - (1 + c₀) * p.2) (2 * π * p.1) =
      ENNReal.ofReal ((2 * π)⁻¹ * (1 + c₀)⁻¹) *
        ((∫⁻ p in Sp a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2) * f p) +
          ∫⁻ p in Sm a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2) * f p) := by
  have h1 : c₀ ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rw [cap_law_pm (fun q => f (hvp a b c₀ q)) (fun q => f (hvm a b c₀ q))
    (hf.comp (measurable_hvp a b c₀)) (hf.comp (measurable_hvm a b c₀)) hc₀ h1]
  rw [disk_to_Sp hs hc₀ f, band_to_Sm hs hc₀ f]

/-- **Total mass.** `∫_{Sp ∪ Sm} (4 t / N) dx dy = 2π (1 + c₀)`: the density integrates to one. -/
theorem half_density_mass {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (hc₀ : 0 < c₀) :
    (∫⁻ p in Sp a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2)) +
      ∫⁻ p in Sm a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2) =
      ENNReal.ofReal (2 * π * (1 + c₀)) := by
  have h := half_density hs hc₀ (fun _ => 1) measurable_const
  have hG : ∀ z φ : ℝ, Gpm (fun q => (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) (hvp a b c₀ q))
      (fun q => (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) (hvm a b c₀ q)) z φ = 1 := fun z φ => by
    unfold Gpm; split_ifs <;> rfl
  simp only [hG, mul_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
  have hvol : (volume : Measure (ℝ × ℝ)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  rw [hvol, one_mul] at h
  have hK : 0 < (2 * π)⁻¹ * (1 + c₀)⁻¹ := by positivity
  have key := h.symm
  calc _ = ENNReal.ofReal ((2 * π)⁻¹ * (1 + c₀)⁻¹)⁻¹ *
        (ENNReal.ofReal ((2 * π)⁻¹ * (1 + c₀)⁻¹) * _) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hK.le), inv_mul_cancel₀ hK.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (2 * π * (1 + c₀)) := by
        rw [key, mul_one, mul_inv, inv_inv, inv_inv]

end MtlxSpec.LightBsdf.HalfDensity
