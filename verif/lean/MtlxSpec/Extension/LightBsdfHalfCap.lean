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

theorem hasDerivAt_sqrt_one_sub {r : ℝ} (h : 0 < 1 - r * r) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t * t)) (-r / Real.sqrt (1 - r * r)) r := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t * t) (-(2 * r)) r := by
    have := ((hasDerivAt_id' r).mul (hasDerivAt_id' r)).const_sub 1
    convert this using 1; ring
  have h2 := h1.sqrt h.ne'
  have e : -(2 * r) / (2 * Real.sqrt (1 - r * r)) = -r / Real.sqrt (1 - r * r) := by
    have : Real.sqrt (1 - r * r) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    field_simp
  rw [e] at h2
  exact h2

/-- **`z > 0`:** with `z = √(1 - r²)`, `∫_{(0,1)} H(z) dz = ∫_{(0,1)} (r/√(1 - r²)) H(√(1 - r²)) dr`. -/
theorem lintegral_z_pos (H : ℝ → ℝ≥0∞) :
    ∫⁻ z in Ioo (0 : ℝ) 1, H z =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r / Real.sqrt (1 - r * r)) * H (Real.sqrt (1 - r * r)) := by
  have hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < 1 - r * r := fun r hr => by nlinarith [hr.1, hr.2]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun r : ℝ => Real.sqrt (1 - r * r))
    (f' := fun r => -r / Real.sqrt (1 - r * r)) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun r hr => (hasDerivAt_sqrt_one_sub (hpos r hr)).hasDerivWithinAt)
    (fun r hr r' hr' h => by
      have e := congrArg (fun t => t ^ 2) h
      simp only [Real.sq_sqrt (hpos r hr).le, Real.sq_sqrt (hpos r' hr').le] at e
      nlinarith [hr.1, hr'.1]) H
  have himg : (fun r : ℝ => Real.sqrt (1 - r * r)) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Real.sqrt_pos.2 (hpos r hr), by rw [Real.sqrt_lt' one_pos]; nlinarith [hr.1]⟩
    · rintro ⟨h0, h1⟩
      refine ⟨Real.sqrt (1 - z * z), ⟨Real.sqrt_pos.2 (by nlinarith), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' one_pos]; nlinarith
      · simp only []
        rw [Real.mul_self_sqrt (by nlinarith)]
        rw [show 1 - (1 - z * z) = z * z by ring, Real.sqrt_mul_self h0.le]
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hs : 0 < Real.sqrt (1 - r * r) := Real.sqrt_pos.2 (hpos r hr)
  rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith [hr.1]) hs), neg_div', neg_neg]

/-- **`z < 0`:** with `z = -√(1 - r²)` and `ρ = √(1 - s_z²)`,
`∫_{(-s_z,0)} H(z) dz = ∫_{(ρ,1)} (r/√(1 - r²)) H(-√(1 - r²)) dr`. -/
theorem lintegral_z_neg (H : ℝ → ℝ≥0∞) {c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ ≤ 1) :
    ∫⁻ z in Ioo (-c₀) 0, H z =
      ∫⁻ r in Ioo (Real.sqrt (1 - c₀ * c₀)) 1,
        ENNReal.ofReal (r / Real.sqrt (1 - r * r)) * H (-Real.sqrt (1 - r * r)) := by
  set ρ := Real.sqrt (1 - c₀ * c₀) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ * ρ = 1 - c₀ * c₀ := Real.mul_self_sqrt (by nlinarith)
  have hpos : ∀ r ∈ Ioo ρ 1, 0 < 1 - r * r := fun r hr => by nlinarith [hr.1, hr.2]
  have hr0 : ∀ r ∈ Ioo ρ 1, 0 < r := fun r hr => lt_of_le_of_lt hρ0 hr.1
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun r : ℝ => -Real.sqrt (1 - r * r))
    (f' := fun r => r / Real.sqrt (1 - r * r)) (s := Ioo ρ 1) measurableSet_Ioo
    (fun r hr => by
      have := (hasDerivAt_sqrt_one_sub (hpos r hr)).neg
      exact (this.congr_deriv (by ring)).hasDerivWithinAt)
    (fun r hr r' hr' h => by
      have e := congrArg (fun t => t ^ 2) (neg_inj.1 h)
      simp only [Real.sq_sqrt (hpos r hr).le, Real.sq_sqrt (hpos r' hr').le] at e
      nlinarith [hr0 r hr, hr0 r' hr']) H
  have himg : (fun r : ℝ => -Real.sqrt (1 - r * r)) '' Ioo ρ 1 = Ioo (-c₀) 0 := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hs : 0 < Real.sqrt (1 - r * r) := Real.sqrt_pos.2 (hpos r hr)
      refine ⟨?_, by linarith⟩
      have : Real.sqrt (1 - r * r) < c₀ := by
        rw [Real.sqrt_lt' h0]; nlinarith [hr.1, hρ2, hρ0]
      linarith
    · rintro ⟨hz0, hz1⟩
      have hz2 : z * z < c₀ * c₀ := by nlinarith
      have hz3 : 0 < z * z := by nlinarith
      refine ⟨Real.sqrt (1 - z * z), ⟨?_, ?_⟩, ?_⟩
      · exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
      · rw [Real.sqrt_lt' one_pos]; nlinarith
      · simp only []
        rw [Real.mul_self_sqrt (by nlinarith)]
        rw [show 1 - (1 - z * z) = (-z) * (-z) by ring, Real.sqrt_mul_self (by linarith)]
        ring
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hs : 0 < Real.sqrt (1 - r * r) := Real.sqrt_pos.2 (hpos r hr)
  rw [abs_of_pos (div_pos (hr0 r hr) hs)]

/-- **Polar coordinates on an annulus** `ρ² < x² + y² < 1`, `0 ≤ ρ`. -/
theorem lintegral_annulus_polar (G : ℝ × ℝ → ℝ≥0∞) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ q in {q : ℝ × ℝ | ρ * ρ < q.1 * q.1 + q.2 * q.2 ∧ q.1 * q.1 + q.2 * q.2 < 1}, G q =
      ∫⁻ p in Ioo ρ 1 ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 * G (p.1 * cos p.2, p.1 * sin p.2) := by
  set D : Set (ℝ × ℝ) := {q | ρ * ρ < q.1 * q.1 + q.2 * q.2 ∧ q.1 * q.1 + q.2 * q.2 < 1} with hD
  have hDm : MeasurableSet D := by
    have h1 : MeasurableSet {q : ℝ × ℝ | ρ * ρ < q.1 * q.1 + q.2 * q.2} :=
      measurableSet_lt measurable_const (by fun_prop)
    have h2 : MeasurableSet {q : ℝ × ℝ | q.1 * q.1 + q.2 * q.2 < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact h1.inter h2
  have h1 := lintegral_comp_polarCoord_symm (D.indicator G)
  rw [← lintegral_indicator hDm, ← h1]
  have hsub : Ioo ρ 1 ×ˢ Ioo (-π) π ⊆ polarCoord.target :=
    fun p hp => ⟨lt_of_le_of_lt hρ hp.1.1, hp.2⟩
  have hbox : MeasurableSet (Ioo ρ 1 ×ˢ Ioo (-π) π) := measurableSet_Ioo.prod measurableSet_Ioo
  have htm : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hsymm : ∀ p : ℝ × ℝ, polarCoord.symm p = (p.1 * cos p.2, p.1 * sin p.2) := fun p => rfl
  have key : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (D.indicator G) (polarCoord.symm p) =
        (Ioo ρ 1 ×ˢ Ioo (-π) π).indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * G (p.1 * cos p.2, p.1 * sin p.2)) p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hsq : (p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) = p.1 * p.1 := by
      nlinarith [sin_sq_add_cos_sq p.2]
    by_cases h : ρ < p.1 ∧ p.1 < 1
    · have hmem : p ∈ Ioo ρ 1 ×ˢ Ioo (-π) π := ⟨⟨h.1, h.2⟩, hp.2⟩
      have hD' : polarCoord.symm p ∈ D := by
        rw [hsymm]
        change ρ * ρ < (p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) ∧
          (p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) < 1
        rw [hsq]; constructor <;> nlinarith [h.1, h.2]
      rw [indicator_of_mem hmem, indicator_of_mem hD', hsymm]
      simp
    · have hmem : p ∉ Ioo ρ 1 ×ˢ Ioo (-π) π := fun hh => h ⟨hh.1.1, hh.1.2⟩
      have hD' : polarCoord.symm p ∉ D := by
        rw [hsymm]
        change ¬ (ρ * ρ < (p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) ∧
          (p.1 * cos p.2) * (p.1 * cos p.2) + (p.1 * sin p.2) * (p.1 * sin p.2) < 1)
        rw [hsq]
        rintro ⟨ha, hb⟩
        exact h ⟨by nlinarith, by nlinarith⟩
      rw [indicator_of_notMem hmem, indicator_of_notMem hD']
      simp
  rw [setLIntegral_congr_fun htm key, lintegral_indicator hbox, Measure.restrict_restrict hbox,
    inter_eq_left.2 hsub]

/-- The cap point `(r cos φ, r sin φ)` with `r = √(1 - z²)`, as a function of `(z, φ)`. -/
noncomputable def capXY (z φ : ℝ) : ℝ × ℝ :=
  (Real.sqrt (1 - z * z) * cos φ, Real.sqrt (1 - z * z) * sin φ)

theorem capXY_periodic (g : ℝ × ℝ → ℝ≥0∞) (z x : ℝ) :
    g (capXY z (x + 2 * π)) = g (capXY z x) := by
  simp [capXY, cos_add_two_pi, sin_add_two_pi]

theorem measurable_capXY : Measurable (fun p : ℝ × ℝ => capXY p.1 p.2) := by
  unfold capXY; fun_prop

theorem sqrt_one_sub_sq {r : ℝ} (h : 0 < 1 - r * r) :
    Real.sqrt (1 - Real.sqrt (1 - r * r) * Real.sqrt (1 - r * r)) = Real.sqrt (r * r) := by
  rw [Real.mul_self_sqrt h.le]; congr 1; ring

/-- The weight `1 / c_z = 1 / √(1 - x² - y²)` of the cap law on the unit disk. -/
noncomputable def wCz (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (1 - (q.1 * q.1 + q.2 * q.2)))⁻¹

theorem measurable_wCz : Measurable wCz := by
  unfold wCz; fun_prop

theorem capXY_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    capXY (Real.sqrt (1 - r * r)) φ = (r * cos φ, r * sin φ) := by
  have h : 0 < 1 - r * r := by nlinarith [hr.1, hr.2]
  have := sqrt_one_sub_sq h
  simp only [capXY, this, Real.sqrt_mul_self hr.1.le]

theorem capXY_neg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    capXY (-Real.sqrt (1 - r * r)) φ = (r * cos φ, r * sin φ) := by
  have h : 0 < 1 - r * r := by nlinarith [hr.1, hr.2]
  have := sqrt_one_sub_sq h
  simp only [capXY, neg_mul_neg, this, Real.sqrt_mul_self hr.1.le]

theorem wCz_polar {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    ENNReal.ofReal (r / Real.sqrt (1 - r * r)) =
      ENNReal.ofReal r * wCz (r * cos φ, r * sin φ) := by
  have hsq : (r * cos φ) * (r * cos φ) + (r * sin φ) * (r * sin φ) = r * r := by
    nlinarith [sin_sq_add_cos_sq φ]
  unfold wCz
  simp only [hsq]
  rw [← ENNReal.ofReal_mul hr.1.le, div_eq_mul_inv]

/-- **Upper half of the cap law:** `∫_{z ∈ (0,1)} ∫_{φ ∈ (-π,π)} g(capXY z φ) = ∫_{disk} g / c_z`. -/
theorem half_pos (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ φ in Ioo (-π) π, g (capXY z φ) =
      ∫⁻ q in {q : ℝ × ℝ | q.1 * q.1 + q.2 * q.2 < 1}, wCz q * g q := by
  rw [lintegral_z_pos (fun z => ∫⁻ φ in Ioo (-π) π, g (capXY z φ)), lintegral_disk_polar, Measure.volume_eq_prod,
    setLIntegral_prod _ (by
      refine Measurable.aemeasurable ?_
      have := measurable_wCz.comp (show Measurable fun p : ℝ × ℝ => (p.1 * cos p.2, p.1 * sin p.2) by fun_prop)
      exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul (this.mul (hg.comp (by fun_prop))))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  rw [capXY_pos hr, wCz_polar hr φ, mul_assoc]

/-- **Lower half of the cap law:** with `ρ = √(1 - c₀²)`,
`∫_{z ∈ (-c₀,0)} ∫_{φ ∈ (-π,π)} g(capXY z φ) = ∫_{ρ² < |q|² < 1} g / c_z`. -/
theorem half_neg (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) {c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ ≤ 1) :
    ∫⁻ z in Ioo (-c₀) 0, ∫⁻ φ in Ioo (-π) π, g (capXY z φ) =
      ∫⁻ q in {q : ℝ × ℝ | Real.sqrt (1 - c₀ * c₀) * Real.sqrt (1 - c₀ * c₀) < q.1 * q.1 + q.2 * q.2 ∧
        q.1 * q.1 + q.2 * q.2 < 1}, wCz q * g q := by
  rw [lintegral_z_neg (fun z => ∫⁻ φ in Ioo (-π) π, g (capXY z φ)) h0 h1,
    lintegral_annulus_polar _ (Real.sqrt_nonneg _), Measure.volume_eq_prod,
    setLIntegral_prod _ (by
      refine Measurable.aemeasurable ?_
      have := measurable_wCz.comp (show Measurable fun p : ℝ × ℝ => (p.1 * cos p.2, p.1 * sin p.2) by fun_prop)
      exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul (this.mul (hg.comp (by fun_prop))))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (Real.sqrt_nonneg _) hr.1, hr.2⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  rw [capXY_neg hr', wCz_polar hr' φ, mul_assoc]

/-- **The cap law in `(c_x, c_y)` coordinates.** For `0 < s_z ≤ 1`, a measurable `g` and the sampler's
`z = 1 - (1 + s_z) u₂`, `φ = 2π u₁` with `(u₁, u₂)` uniform on the unit square:
`E[g(c_x, c_y)] = (2π (1 + s_z))⁻¹ (∫_{disk} g/c_z + ∫_{ρ² < |q|² < 1} g/c_z)`, `ρ = √(1 - s_z²)`. -/
theorem cap_law (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) {sz : ℝ} (h0 : 0 < sz) (h1 : sz ≤ 1) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, g (capXY (1 - (1 + sz) * p.2) (2 * π * p.1)) =
      ENNReal.ofReal ((2 * π)⁻¹ * (1 + sz)⁻¹) *
        ((∫⁻ q in {q : ℝ × ℝ | q.1 * q.1 + q.2 * q.2 < 1}, wCz q * g q) +
          ∫⁻ q in {q : ℝ × ℝ | Real.sqrt (1 - sz * sz) * Real.sqrt (1 - sz * sz) < q.1 * q.1 + q.2 * q.2 ∧
            q.1 * q.1 + q.2 * q.2 < 1}, wCz q * g q) := by
  have hsz : -1 < sz := by linarith
  have hmeas : Measurable fun p : ℝ × ℝ => g (capXY (1 - (1 + sz) * p.2) (2 * π * p.1)) :=
    hg.comp (measurable_capXY.comp
      (show Measurable fun p : ℝ × ℝ => (1 - (1 + sz) * p.2, 2 * π * p.1) by fun_prop))
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hmeas.aemeasurable]
  have inner : ∀ u2 : ℝ, ∫⁻ u1 in Ioo (0 : ℝ) 1, g (capXY (1 - (1 + sz) * u2) (2 * π * u1)) =
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ φ in Ioo (-π) π, g (capXY (1 - (1 + sz) * u2) φ) := fun u2 => by
    rw [lintegral_turn (fun φ => g (capXY (1 - (1 + sz) * u2) φ)),
      lintegral_shift _ (capXY_periodic g _)]
  rw [lintegral_congr fun u2 => inner u2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_height (fun z => ∫⁻ φ in Ioo (-π) π, g (capXY z φ)) hsz,
    lintegral_Ioo_split _ (by linarith : -sz ≤ (0 : ℝ)) (by norm_num : (0 : ℝ) < 1),
    half_pos g hg, half_neg g hg h0 h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [add_comm]
  rfl

end MtlxSpec.LightBsdf.HalfCap
