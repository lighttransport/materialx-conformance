import Mathlib

/-! EXT-SUPPORT: EXT-003 — polar coordinates on the unit disk, for the cap law of the `lb_half` sampler.

`lintegral_disk_polar`: `∫_{x² + y² < 1} G = ∫_{(0,1) × (-π, π)} r G(r cos φ, r sin φ) dr dφ`, from Mathlib's
`lintegral_comp_polarCoord_symm`. -/

namespace MtlxSpec.LightBsdf.HalfCap

open MeasureTheory Set Real
open scoped ENNReal

theorem lintegral_disk_polar (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in {q : ℝ × ℝ | q.1 * q.1 + q.2 * q.2 < 1}, G q =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 * G (p.1 * cos p.2, p.1 * sin p.2) := by
  set D : Set (ℝ × ℝ) := {q | q.1 * q.1 + q.2 * q.2 < 1} with hD
  have hDm : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have h1 := lintegral_comp_polarCoord_symm (D.indicator G)
  rw [← lintegral_indicator hDm, ← h1]
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
  have hbox : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) := measurableSet_Ioo.prod measurableSet_Ioo
  have htm : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hsymm : ∀ p : ℝ × ℝ, polarCoord.symm p = (p.1 * cos p.2, p.1 * sin p.2) := fun p => rfl
  have key : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (D.indicator G) (polarCoord.symm p) =
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π).indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * G (p.1 * cos p.2, p.1 * sin p.2)) p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hsq : (p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) = p.1 * p.1 := by
      nlinarith [sin_sq_add_cos_sq p.2]
    by_cases h : p.1 < 1
    · have hmem : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π := ⟨⟨hp1, h⟩, hp.2⟩
      have hD' : polarCoord.symm p ∈ D := by
        rw [hsymm]
        change (p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) < 1
        rw [hsq]; nlinarith
      rw [indicator_of_mem hmem, indicator_of_mem hD', hsymm]
      simp
    · have hmem : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π := fun hh => h hh.1.2
      have hD' : polarCoord.symm p ∉ D := by
        rw [hsymm]
        change ¬ ((p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) < 1)
        rw [hsq]; nlinarith
      rw [indicator_of_notMem hmem, indicator_of_notMem hD']
      simp
  rw [setLIntegral_congr_fun htm key, lintegral_indicator hbox, Measure.restrict_restrict hbox,
    inter_eq_left.2 hsub]

/-- **The azimuth `φ = 2π u₁`.** `∫_{(0,1)} G(2π u) du = (2π)⁻¹ ∫_{(0, 2π)} G φ dφ`. -/
theorem lintegral_turn (G : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo (0 : ℝ) 1, G (2 * π * u) =
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ φ in Ioo (0 : ℝ) (2 * π), G φ := by
  have hπ : 0 < 2 * π := by positivity
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun u : ℝ => 2 * π * u)
    (f' := fun _ => 2 * π) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun u _ => ((hasDerivAt_id' u).const_mul (2 * π)).hasDerivWithinAt.congr_deriv (by simp))
    (fun u _ v _ h => by simpa [hπ.ne'] using h) G
  have himg : (fun u : ℝ => 2 * π * u) '' Ioo (0 : ℝ) 1 = Ioo 0 (2 * π) := by
    ext φ
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; constructor <;> nlinarith
    · rintro ⟨h0, h1⟩
      exact ⟨φ / (2 * π), ⟨by positivity, by rw [div_lt_one hπ]; exact h1⟩, by field_simp⟩
  rw [himg] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [abs_of_pos hπ]
  refine lintegral_congr fun u => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hπ.ne', ENNReal.ofReal_one,
    one_mul]

/-- The integral over `(a, c)` is the sum over `(a, b)` and `(b, c)`: the point `b` is a null set. -/
theorem lintegral_Ioo_split (G : ℝ → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    ∫⁻ x in Ioo a c, G x = (∫⁻ x in Ioo a b, G x) + ∫⁻ x in Ioo b c, G x := by
  have h1 : ∫⁻ x in Ioc a b, G x = ∫⁻ x in Ioo a b, G x :=
    (setLIntegral_congr (Ioo_ae_eq_Ioc (a := a) (b := b))).symm
  rw [← Ioc_union_Ioo_eq_Ioo hab hbc, lintegral_union measurableSet_Ioo
    (Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)), h1]

/-- **The azimuth range.** For `2π`-periodic `G`, `∫_{(0,2π)} G = ∫_{(-π,π)} G`. -/
theorem lintegral_shift (G : ℝ → ℝ≥0∞) (hper : ∀ x, G (x + 2 * π) = G x) :
    ∫⁻ φ in Ioo (0 : ℝ) (2 * π), G φ = ∫⁻ φ in Ioo (-π) π, G φ := by
  have hπ : 0 < π := Real.pi_pos
  have hBC : ∫⁻ x in Ioo π (2 * π), G x = ∫⁻ x in Ioo (-π) 0, G x := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x : ℝ => x + 2 * π)
      (f' := fun _ => 1) (s := Ioo (-π) 0) measurableSet_Ioo
      (fun x _ => ((hasDerivAt_id' x).add_const (2 * π)).hasDerivWithinAt)
      (fun x _ y _ h => by simpa using h) G
    have himg : (fun x : ℝ => x + 2 * π) '' Ioo (-π) 0 = Ioo π (2 * π) := by
      ext y
      constructor
      · rintro ⟨x, ⟨h0, h1⟩, rfl⟩; constructor <;> linarith
      · rintro ⟨h0, h1⟩; exact ⟨y - 2 * π, ⟨by linarith, by linarith⟩, by ring⟩
    rw [himg] at h
    rw [h]
    simp only [abs_one, ENNReal.ofReal_one, one_mul]
    exact lintegral_congr fun x => hper x
  rw [lintegral_Ioo_split G (by linarith : (0 : ℝ) ≤ π) (by linarith : π < 2 * π),
    lintegral_Ioo_split G (by linarith : -π ≤ (0 : ℝ)) (by linarith : (0 : ℝ) < π), hBC]
  exact add_comm (G := ℝ≥0∞) _ _

/-- **The height `z = 1 - (1 + s_z) u₂`.** For `s_z > -1`:
`∫_{(0,1)} H(1 - (1 + s_z) u) du = (1 + s_z)⁻¹ ∫_{(-s_z, 1)} H z dz`, so `z` is uniform on `[-s_z, 1]`. -/
theorem lintegral_height (H : ℝ → ℝ≥0∞) {sz : ℝ} (hsz : -1 < sz) :
    ∫⁻ u in Ioo (0 : ℝ) 1, H (1 - (1 + sz) * u) =
      ENNReal.ofReal (1 + sz)⁻¹ * ∫⁻ z in Ioo (-sz) 1, H z := by
  have hk : 0 < 1 + sz := by linarith
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun u : ℝ => 1 - (1 + sz) * u)
    (f' := fun _ => -(1 + sz)) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun u _ => (((hasDerivAt_id' u).const_mul (1 + sz)).const_sub 1).hasDerivWithinAt.congr_deriv
      (by simp))
    (fun u _ v _ h => by simpa [hk.ne'] using h) H
  have himg : (fun u : ℝ => 1 - (1 + sz) * u) '' Ioo (0 : ℝ) 1 = Ioo (-sz) 1 := by
    ext z
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; constructor <;> nlinarith
    · rintro ⟨h0, h1⟩
      refine ⟨(1 - z) / (1 + sz), ⟨by apply div_pos <;> linarith, ?_⟩, by field_simp; ring⟩
      rw [div_lt_one hk]; linarith
  rw [himg] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [abs_neg, abs_of_pos hk]
  refine lintegral_congr fun u => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hk.ne', ENNReal.ofReal_one,
    one_mul]

end MtlxSpec.LightBsdf.HalfCap
