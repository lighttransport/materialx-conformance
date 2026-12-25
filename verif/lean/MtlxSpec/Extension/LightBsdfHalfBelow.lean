import MtlxSpec.Extension.LightBsdfHalfVndf

/-! EXT-SUPPORT: EXT-003 — the visible-normal sampler for views below the horizon.

Inside the microsurface walk a collision is often seen from below (`v_z < 0`), which
`LightBsdfHalfDensity` and `LightBsdfHalfVndf` exclude. The sampled cap `z > -s_z` then lies in the
upper hemisphere: the band term is empty and the image of the reflection map is the disk of radius
`√(1 - s_z²)`. The same density formulas result (`half_density_below`, `vndf_law_any`). The only
view left out is the one from straight below, `W + v_z = 0`, which has no projected area. -/

namespace MtlxSpec.LightBsdf.HalfBelow

open MeasureTheory Set Real
open scoped ENNReal
open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.HalfStretch MtlxSpec.LightBsdf.HalfChange
open MtlxSpec.LightBsdf.HalfDensity MtlxSpec.LightBsdf.HalfPush MtlxSpec.LightBsdf.HalfCap
open MtlxSpec.LightBsdf.HalfVndf

/-- SPEC: MaterialX.PBRSpec.md L319-330. For `c₀ ≤ 0` no normal of the upper hemisphere with
`n·s > 0` reflects `s` downward. -/
theorem Sm_empty {a b c₀ : ℝ} (hc₀ : c₀ ≤ 0) : Sm a b c₀ = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p ⟨hd, ht, hz⟩ => ?_
  have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 hd
  have e : cZ a b c₀ p.1 p.2 = 2 * tdot a b c₀ p.1 p.2 * Nz p.1 p.2 - c₀ := rfl
  have := mul_pos ht hN
  linarith

/-- SPEC: MaterialX.PBRSpec.md L319-330. For `c₀ ≤ 0` the image of `Sp` is the disk of radius
`√(1 - c₀²)`. -/
theorem image_below {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (hc₀ : c₀ ≤ 0) :
    reflectMap a b c₀ '' Sp a b c₀ = {q | q.1 * q.1 + q.2 * q.2 < 1 - c₀ * c₀} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hd, ht, hz⟩, rfl⟩
    have u := reflect_unit hs hd
    have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 hd
    have e : cZ a b c₀ p.1 p.2 = 2 * tdot a b c₀ p.1 p.2 * Nz p.1 p.2 - c₀ := rfl
    have hlt : -c₀ < cZ a b c₀ p.1 p.2 := by have := mul_pos ht hN; linarith
    have hsq : c₀ * c₀ < cZ a b c₀ p.1 p.2 * cZ a b c₀ p.1 p.2 := by
      nlinarith [mul_self_lt_mul_self (neg_nonneg.2 hc₀) hlt]
    simp only [reflectMap, mem_ofPred_eq]
    nlinarith [u]
  · intro hq
    simp only [mem_ofPred_eq] at hq
    have hr : 0 < 1 - q.1 * q.1 - q.2 * q.2 := by nlinarith [mul_self_nonneg c₀]
    have hcz : 0 < Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) := Real.sqrt_pos.2 hr
    have hsq : Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) * Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) =
        1 - q.1 * q.1 - q.2 * q.2 := Real.mul_self_sqrt hr.le
    have hlt : -c₀ < Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) := by
      rw [Real.lt_sqrt (neg_nonneg.2 hc₀)]; nlinarith
    obtain ⟨p, hd, ht, h1, h2, h3⟩ := reflect_surj (a := a) (b := b) (c₀ := c₀) (q1 := q.1)
      (q2 := q.2) (cz := Real.sqrt (1 - q.1 * q.1 - q.2 * q.2)) hs (by linarith) (by linarith)
    exact ⟨p, ⟨hd, ht, by rw [h3]; exact hcz⟩, by simp [reflectMap, h1, h2]⟩

/-- SPEC: MaterialX.PBRSpec.md L319-330. The disk integral is the integral over `Sp`. -/
theorem disk_below {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (hc₀ : c₀ ≤ 0)
    (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in {q : ℝ × ℝ | q.1 * q.1 + q.2 * q.2 < 1 - c₀ * c₀}, wCz q * f (hvp a b c₀ q) =
      ∫⁻ p in Sp a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2) * f p := by
  rw [← image_below hs hc₀, lchange_pos hs (fun q => wCz q * f (hvp a b c₀ q))]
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

/-- SPEC: MaterialX.PBRSpec.md L319-330. **The law of the sampled half-vector from below**: the
formula of `half_density`, for `-1 < c₀ ≤ 0`. -/
theorem half_density_below {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (h1 : -1 < c₀)
    (hc₀ : c₀ ≤ 0) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Gpm (fun q => f (hvp a b c₀ q)) (fun q => f (hvm a b c₀ q)) (1 - (1 + c₀) * p.2) (2 * π * p.1) =
      ENNReal.ofReal ((2 * π)⁻¹ * (1 + c₀)⁻¹) *
        ((∫⁻ p in Sp a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2) * f p) +
          ∫⁻ p in Sm a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2) * f p) := by
  set gp := fun q => f (hvp a b c₀ q) with hgp
  set gm := fun q => f (hvm a b c₀ q) with hgm
  have mp : Measurable gp := hf.comp (measurable_hvp a b c₀)
  have mm : Measurable gm := hf.comp (measurable_hvm a b c₀)
  have hmeas : Measurable fun p : ℝ × ℝ => Gpm gp gm (1 - (1 + c₀) * p.2) (2 * π * p.1) := by
    have hc : Measurable fun p : ℝ × ℝ => capXY (1 - (1 + c₀) * p.2) (2 * π * p.1) :=
      measurable_capXY.comp
        (show Measurable fun p : ℝ × ℝ => (1 - (1 + c₀) * p.2, 2 * π * p.1) by fun_prop)
    unfold Gpm
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (mp.comp hc) (mm.comp hc)
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hmeas.aemeasurable]
  have inner : ∀ u2 : ℝ, ∫⁻ u1 in Ioo (0 : ℝ) 1, Gpm gp gm (1 - (1 + c₀) * u2) (2 * π * u1) =
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ φ in Ioo (-π) π, Gpm gp gm (1 - (1 + c₀) * u2) φ := fun u2 => by
    rw [lintegral_turn (fun φ => Gpm gp gm (1 - (1 + c₀) * u2) φ),
      lintegral_shift _ (Gpm_periodic gp gm _)]
  rw [lintegral_congr fun u2 => inner u2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_height (fun z => ∫⁻ φ in Ioo (-π) π, Gpm gp gm z φ) h1, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), Sm_empty hc₀, Measure.restrict_empty, lintegral_zero_measure,
    add_zero]
  congr 1
  -- the heights above `-c₀` are the points of the small disk
  set D : Set (ℝ × ℝ) := {q | q.1 * q.1 + q.2 * q.2 < 1 - c₀ * c₀} with hD
  have mD : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have key : ∫⁻ z in Ioo (-c₀) 1, ∫⁻ φ in Ioo (-π) π, Gpm gp gm z φ =
      ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ φ in Ioo (-π) π, D.indicator gp (capXY z φ) := by
    have sub : Ioo (-c₀) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left (neg_nonneg.2 hc₀)
    have e : ∀ z ∈ Ioo (0 : ℝ) 1, (∫⁻ φ in Ioo (-π) π, D.indicator gp (capXY z φ)) =
        (Ioo (-c₀) 1).indicator (fun z => ∫⁻ φ in Ioo (-π) π, Gpm gp gm z φ) z := by
      intro z hz
      have hz2 : 0 ≤ 1 - z * z := by nlinarith [hz.1, hz.2]
      have hmem : ∀ φ, capXY z φ ∈ D ↔ z ∈ Ioo (-c₀) 1 := by
        intro φ
        have e : (capXY z φ).1 * (capXY z φ).1 + (capXY z φ).2 * (capXY z φ).2 = 1 - z * z := by
          unfold capXY
          have h1 := Real.mul_self_sqrt hz2
          have h2 := Real.sin_sq_add_cos_sq φ
          linear_combination (cos φ ^ 2 + sin φ ^ 2) * h1 + (1 - z * z) * h2
        simp only [hD, mem_ofPred_eq, e, mem_Ioo, hz.2, and_true]
        constructor
        · intro h
          by_contra hc
          have := mul_self_le_mul_self hz.1.le (not_lt.1 hc)
          nlinarith
        · intro h
          have := mul_self_lt_mul_self (neg_nonneg.2 hc₀) h
          nlinarith
      by_cases h : z ∈ Ioo (-c₀) 1
      · rw [indicator_of_mem h]
        refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
        rw [indicator_of_mem ((hmem φ).2 h)]
        simp [Gpm, hz.1]
      · rw [indicator_of_notMem h]
        have : ∀ φ, D.indicator gp (capXY z φ) = 0 := fun φ =>
          indicator_of_notMem (mt (hmem φ).1 h) _
        simp [this]
    rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 sub]
  have hDsub : D ⊆ {q : ℝ × ℝ | q.1 * q.1 + q.2 * q.2 < 1} := fun q hq => by
    simp only [hD, mem_ofPred_eq] at hq ⊢
    nlinarith [mul_self_nonneg c₀]
  rw [key, half_pos _ (mp.indicator mD)]
  refine Eq.trans ?_ (disk_below hs hc₀ f)
  have : ∀ q, wCz q * D.indicator gp q = D.indicator (fun q => wCz q * gp q) q := fun q => by
    by_cases h : q ∈ D <;> simp [h]
  simp only [this]
  rw [lintegral_indicator mD, Measure.restrict_restrict mD, inter_eq_left.2 hDsub]

/-- SPEC: MaterialX.PBRSpec.md L319-330. The law of the sampled half-vector for every view but the
one from straight below. -/
theorem half_density_any {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (h1 : -1 < c₀)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Gpm (fun q => f (hvp a b c₀ q)) (fun q => f (hvm a b c₀ q)) (1 - (1 + c₀) * p.2) (2 * π * p.1) =
      ENNReal.ofReal ((2 * π)⁻¹ * (1 + c₀)⁻¹) *
        ((∫⁻ p in Sp a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2) * f p) +
          ∫⁻ p in Sm a b c₀, ENNReal.ofReal (4 * tdot a b c₀ p.1 p.2 / Nz p.1 p.2) * f p) := by
  rcases lt_or_ge 0 c₀ with h | h
  · exact half_density hs h f hf
  · exact half_density_below hs h1 h f hf

/-- SPEC: MaterialX.PBRSpec.md L319-330. `vndf_identity` for any view with `W + v_z > 0`. -/
theorem vndf_identity_any {a vx vy vz x y : ℝ} (ha : 0 < a) (hW : 0 < Wv a vx vy vz)
    (hz : 0 < Wv a vx vy vz + vz) (hd : 0 < 1 - x * x - y * y) :
    (2 * π * (1 + vz / Wv a vx vy vz))⁻¹ *
        (4 * tdot (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) x y / Nz x y) =
      a * a / Lq a x y ^ 4 * vndfXY a vx vy vz (stretchMap a (x, y)) := by
  have hL := Lq_pos ha hd
  have hLs := Lq_sq ha hd
  have hN : 0 < Nz x y := Real.sqrt_pos.2 hd
  have hNs : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
  have hNz := Nz_stretch ha hd
  have hq : a * a * (Nz x y / Lq a x y) ^ 2 +
      ((a * x / Lq a x y) * (a * x / Lq a x y) + (a * y / Lq a x y) * (a * y / Lq a x y)) =
      a * a / (Lq a x y * Lq a x y) := by
    field_simp
    nlinarith [hLs, hNs]
  unfold vndfXY
  rw [hNz]
  simp only [stretchMap, stretchX, stretchY, hq]
  unfold tdot
  have h0 := hz.ne'
  have h1 := hW.ne'
  generalize Nz x y = N at *
  generalize Lq a x y = L at *
  generalize Wv a vx vy vz = W at *
  field_simp
  ring

/-- SPEC: MaterialX.PBRSpec.md L319-330. **The sampler draws the GGX visible normals** of any view
with `W + v_z > 0`, above the horizon or below it. -/
theorem vndf_law_any {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < Wv a vx vy vz + vz)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Gpm (fun q => f (stretchMap a (hvp (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz)
              (vz / Wv a vx vy vz) q)))
          (fun q => f (stretchMap a (hvm (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz)
              (vz / Wv a vx vy vz) q)))
          (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1) =
      (∫⁻ q in stretchMap a '' Sp (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz),
          ENNReal.ofReal (vndfXY a vx vy vz q) * f q) +
        ∫⁻ q in stretchMap a '' Sm (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz),
          ENNReal.ofReal (vndfXY a vx vy vz q) * f q := by
  have habs : |vz| ≤ Wv a vx vy vz := by
    unfold Wv
    rw [← Real.sqrt_mul_self_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg (mul_self_nonneg a)
      (add_nonneg (mul_self_nonneg vx) (mul_self_nonneg vy))))
  have hW : 0 < Wv a vx vy vz := by linarith [le_abs_self vz]
  have hWs : Wv a vx vy vz * Wv a vx vy vz = a * a * (vx * vx + vy * vy) + vz * vz :=
    Real.mul_self_sqrt (add_nonneg (mul_nonneg (mul_self_nonneg a)
      (add_nonneg (mul_self_nonneg vx) (mul_self_nonneg vy))) (mul_self_nonneg vz))
  have hs : (a * vx / Wv a vx vy vz) * (a * vx / Wv a vx vy vz) +
      (a * vy / Wv a vx vy vz) * (a * vy / Wv a vx vy vz) +
      (vz / Wv a vx vy vz) * (vz / Wv a vx vy vz) = 1 := by
    have := hW.ne'
    field_simp; nlinarith [hWs]
  have hc : -1 < vz / Wv a vx vy vz := by
    rw [lt_div_iff₀ hW]; linarith
  have hpt : ∀ S : Set (ℝ × ℝ), MeasurableSet S → S ⊆ Dk →
      ∫⁻ p in S, ENNReal.ofReal (2 * π * (1 + vz / Wv a vx vy vz))⁻¹ *
        (ENNReal.ofReal (4 * tdot (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz)
          (vz / Wv a vx vy vz) p.1 p.2 / Nz p.1 p.2) * f (stretchMap a p)) =
      ∫⁻ q in stretchMap a '' S, ENNReal.ofReal (vndfXY a vx vy vz q) * f q := by
    intro S hSm hSD
    rw [lchange_stretch ha hSm hSD (fun q => ENNReal.ofReal (vndfXY a vx vy vz q) * f q)]
    refine setLIntegral_congr_fun hSm fun p hp => ?_
    have hd : 0 < 1 - p.1 * p.1 - p.2 * p.2 := hSD hp
    obtain ⟨x, y⟩ := p
    have hid := vndf_identity_any (vx := vx) (vy := vy) (vz := vz) ha hW hz hd
    have hK : 0 ≤ (2 * π * (1 + vz / Wv a vx vy vz))⁻¹ := by
      have : 0 < 1 + vz / Wv a vx vy vz := by linarith
      positivity
    have hL := Lq_pos ha hd
    have hV : 0 ≤ a * a / Lq a x y ^ 4 := by positivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul hK, ← mul_assoc, ← ENNReal.ofReal_mul hV]
    simp only []
    rw [hid]
  rw [half_density_any hs hc (fun p => f (stretchMap a p)) (hf.comp (measurable_stretchMap a)),
    ← mul_inv, mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hpt _ (measurableSet_Sp _ _ _) (fun p hp => hp.1), hpt _ (measurableSet_Sm _ _ _) (fun p hp => hp.1)]

end MtlxSpec.LightBsdf.HalfBelow
