import MtlxSpec.Extension.LightBsdfHalfChange

/-! EXT-SUPPORT: EXT-003 — change of variables for the reflection map: images and integrals.

For a unit `s = (a, b, c₀)` with `c₀ > 0`, the reflection `n ↦ c = 2 (n·s) n - s` maps the normals of the
upper hemisphere with `n·s > 0` and `c_z > 0` (`Sp`) onto the open unit disk of `(c_x, c_y)`, and those with
`c_z < 0` (`Sm`) onto the band `1 - c₀² < c_x² + c_y² < 1` (`image_pos`, `image_neg`). On each part the map is
injective with determinant `±4 t c_z / N`, so the change-of-variables theorem gives
`∫_{image} g = ∫_{S} (4 t |c_z| / N) g(R p) dp` (`change_pos`, `change_neg`). -/

namespace MtlxSpec.LightBsdf.HalfPush

open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.HalfChange MeasureTheory

/-- **Every unit `c` with `c_z + c₀ > 0` is the reflection of `s` about a normal of the upper hemisphere
with `n·s > 0`:** `n = (c + s)/‖c + s‖`. -/
theorem reflect_surj {a b c₀ q1 q2 cz : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1)
    (hc : q1 * q1 + q2 * q2 + cz * cz = 1) (hpos : 0 < cz + c₀) :
    ∃ p : ℝ × ℝ, 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ 0 < tdot a b c₀ p.1 p.2 ∧
      cX a b c₀ p.1 p.2 = q1 ∧ cY a b c₀ p.1 p.2 = q2 ∧ cZ a b c₀ p.1 p.2 = cz := by
  set S : ℝ := (q1 + a) ^ 2 + (q2 + b) ^ 2 + (cz + c₀) ^ 2 with hS
  have hSpos : 0 < S := by positivity
  set L : ℝ := Real.sqrt S with hL
  have hLpos : 0 < L := Real.sqrt_pos.2 hSpos
  have hL2 : L * L = S := Real.mul_self_sqrt hSpos.le
  have hSe : S = 2 + 2 * (q1 * a + q2 * b + cz * c₀) := by rw [hS]; nlinarith [hs, hc]
  set nx := (q1 + a) / L with hnx
  set ny := (q2 + b) / L with hny
  set nz := (cz + c₀) / L with hnz
  have hnzpos : 0 < nz := div_pos hpos hLpos
  have hunit : nx * nx + ny * ny + nz * nz = 1 := by
    rw [hnx, hny, hnz]; field_simp; nlinarith [hL2, hS]
  have hd : 0 < 1 - nx * nx - ny * ny := by nlinarith [mul_pos hnzpos hnzpos]
  have hN : Nz nx ny = nz := by
    unfold Nz
    rw [show 1 - nx * nx - ny * ny = nz * nz by linarith]
    exact Real.sqrt_mul_self hnzpos.le
  have ht : tdot a b c₀ nx ny = L / 2 := by
    unfold tdot; rw [hN, hnx, hny, hnz]
    field_simp
    nlinarith [hL2, hSe]
  refine ⟨(nx, ny), hd, ?_, ?_, ?_, ?_⟩
  · simp only []; rw [ht]; positivity
  · simp only []; unfold cX; rw [ht, hnx]; field_simp; ring
  · simp only []; unfold cY; rw [ht, hny]; field_simp; ring
  · simp only []; unfold cZ; rw [ht, hN, hnz]; field_simp; ring

/-- Normals of the upper hemisphere with `n·s > 0` whose reflection has `c_z > 0`, resp. `c_z < 0`. -/
def Sp (a b c₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ 0 < tdot a b c₀ p.1 p.2 ∧ 0 < cZ a b c₀ p.1 p.2}

def Sm (a b c₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ 0 < tdot a b c₀ p.1 p.2 ∧ cZ a b c₀ p.1 p.2 < 0}

/-- **The image of `Sp` is the open unit disk.** -/
theorem image_pos {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (hc₀ : 0 < c₀) :
    reflectMap a b c₀ '' Sp a b c₀ = {q | q.1 * q.1 + q.2 * q.2 < 1} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hd, ht, hz⟩, rfl⟩
    have u := reflect_unit hs hd
    simp only [reflectMap, Set.mem_ofPred_eq]
    nlinarith [sq_nonneg (cX a b c₀ p.1 p.2), sq_nonneg (cY a b c₀ p.1 p.2), mul_pos hz hz]
  · intro hq
    simp only [Set.mem_ofPred_eq] at hq
    have hr : 0 < 1 - q.1 * q.1 - q.2 * q.2 := by linarith
    have hcz : 0 < Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) := Real.sqrt_pos.2 hr
    have hsq : Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) * Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) =
        1 - q.1 * q.1 - q.2 * q.2 := Real.mul_self_sqrt hr.le
    obtain ⟨p, hd, ht, h1, h2, h3⟩ := reflect_surj (a := a) (b := b) (c₀ := c₀) (q1 := q.1) (q2 := q.2)
      (cz := Real.sqrt (1 - q.1 * q.1 - q.2 * q.2)) hs (by linarith) (by linarith)
    exact ⟨p, ⟨hd, ht, by rw [h3]; exact hcz⟩, by simp [reflectMap, h1, h2]⟩

/-- **The image of `Sm` is the band `1 - c₀² < c_x² + c_y² < 1`.** -/
theorem image_neg {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (hc₀ : 0 < c₀) :
    reflectMap a b c₀ '' Sm a b c₀ =
      {q | q.1 * q.1 + q.2 * q.2 < 1 ∧ 1 - c₀ * c₀ < q.1 * q.1 + q.2 * q.2} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hd, ht, hz⟩, rfl⟩
    have u := reflect_unit hs hd
    have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 hd
    have hzc : cZ a b c₀ p.1 p.2 + c₀ = 2 * tdot a b c₀ p.1 p.2 * Nz p.1 p.2 := by unfold cZ; ring
    have hpos : 0 < cZ a b c₀ p.1 p.2 + c₀ := by rw [hzc]; positivity
    simp only [reflectMap, Set.mem_ofPred_eq]
    constructor
    · nlinarith [sq_nonneg (cX a b c₀ p.1 p.2), sq_nonneg (cY a b c₀ p.1 p.2), mul_pos_of_neg_of_neg hz hz]
    · nlinarith [mul_pos hpos hc₀, mul_neg_of_neg_of_pos hz hc₀]
  · rintro ⟨hq1, hq2⟩
    have hr : 0 < 1 - q.1 * q.1 - q.2 * q.2 := by linarith
    have hcz : 0 < Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) := Real.sqrt_pos.2 hr
    have hsq : Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) * Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) =
        1 - q.1 * q.1 - q.2 * q.2 := Real.mul_self_sqrt hr.le
    have hlt : Real.sqrt (1 - q.1 * q.1 - q.2 * q.2) < c₀ := by
      rw [Real.sqrt_lt' hc₀]; nlinarith
    obtain ⟨p, hd, ht, h1, h2, h3⟩ := reflect_surj (a := a) (b := b) (c₀ := c₀) (q1 := q.1) (q2 := q.2)
      (cz := -Real.sqrt (1 - q.1 * q.1 - q.2 * q.2)) hs (by nlinarith) (by linarith)
    exact ⟨p, ⟨hd, ht, by rw [h3]; linarith⟩, by simp [reflectMap, h1, h2]⟩

theorem measurable_tdot (a b c₀ : ℝ) : Measurable (fun p : ℝ × ℝ => tdot a b c₀ p.1 p.2) := by
  unfold tdot Nz; fun_prop

theorem measurable_cZ (a b c₀ : ℝ) : Measurable (fun p : ℝ × ℝ => cZ a b c₀ p.1 p.2) := by
  unfold cZ tdot Nz; fun_prop

theorem measurableSet_Sp (a b c₀ : ℝ) : MeasurableSet (Sp a b c₀) := by
  have h1 : Measurable (fun p : ℝ × ℝ => 1 - p.1 * p.1 - p.2 * p.2) := by fun_prop
  exact ((measurableSet_lt measurable_const h1).inter
    ((measurableSet_lt measurable_const (measurable_tdot a b c₀)).inter
      (measurableSet_lt measurable_const (measurable_cZ a b c₀))))

theorem measurableSet_Sm (a b c₀ : ℝ) : MeasurableSet (Sm a b c₀) := by
  have h1 : Measurable (fun p : ℝ × ℝ => 1 - p.1 * p.1 - p.2 * p.2) := by fun_prop
  exact ((measurableSet_lt measurable_const h1).inter
    ((measurableSet_lt measurable_const (measurable_tdot a b c₀)).inter
      (measurableSet_lt (measurable_cZ a b c₀) measurable_const)))

theorem injOn_Sp {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) :
    Set.InjOn (reflectMap a b c₀) (Sp a b c₀) := by
  rintro ⟨x, y⟩ ⟨hd, ht, hz⟩ ⟨x', y'⟩ ⟨hd', ht', hz'⟩ h
  simp only [reflectMap, Prod.mk.injEq] at h
  have := reflect_injOn hs hd hd' ht ht' (mul_pos hz hz').le h.1 h.2
  exact Prod.ext this.1 this.2

theorem injOn_Sm {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) :
    Set.InjOn (reflectMap a b c₀) (Sm a b c₀) := by
  rintro ⟨x, y⟩ ⟨hd, ht, hz⟩ ⟨x', y'⟩ ⟨hd', ht', hz'⟩ h
  simp only [reflectMap, Prod.mk.injEq] at h
  have := reflect_injOn hs hd hd' ht ht' (mul_pos_of_neg_of_neg hz hz').le h.1 h.2
  exact Prod.ext this.1 this.2

/-- **Change of variables on `Sp`:** `∫_{disk} g = ∫_{Sp} (4 t c_z / N) g(R p) dp`. -/
theorem change_pos {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (g : ℝ × ℝ → ℝ) :
    ∫ q in reflectMap a b c₀ '' Sp a b c₀, g q =
      ∫ p in Sp a b c₀, (4 * tdot a b c₀ p.1 p.2 * cZ a b c₀ p.1 p.2 / Nz p.1 p.2) *
        g (reflectMap a b c₀ p) := by
  have := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ × ℝ))
    (measurableSet_Sp a b c₀) (f := reflectMap a b c₀) (f' := reflectDeriv a b c₀)
    (fun p hp => (hasFDerivAt_reflectMap a b c₀ hp.1).hasFDerivWithinAt) (injOn_Sp hs) g
  rw [this]
  refine setIntegral_congr_fun (measurableSet_Sp a b c₀) fun p hp => ?_
  simp only [smul_eq_mul]
  rw [det_reflectDeriv a b c₀ hp.1, abs_of_pos]
  have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 hp.1
  have := hp.2.1; have := hp.2.2
  positivity

/-- **Change of variables on `Sm`:** `∫_{band} g = ∫_{Sm} (-4 t c_z / N) g(R p) dp`. -/
theorem change_neg {a b c₀ : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (g : ℝ × ℝ → ℝ) :
    ∫ q in reflectMap a b c₀ '' Sm a b c₀, g q =
      ∫ p in Sm a b c₀, (-(4 * tdot a b c₀ p.1 p.2 * cZ a b c₀ p.1 p.2 / Nz p.1 p.2)) *
        g (reflectMap a b c₀ p) := by
  have := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ × ℝ))
    (measurableSet_Sm a b c₀) (f := reflectMap a b c₀) (f' := reflectDeriv a b c₀)
    (fun p hp => (hasFDerivAt_reflectMap a b c₀ hp.1).hasFDerivWithinAt) (injOn_Sm hs) g
  rw [this]
  refine setIntegral_congr_fun (measurableSet_Sm a b c₀) fun p hp => ?_
  simp only [smul_eq_mul]
  rw [det_reflectDeriv a b c₀ hp.1, abs_of_neg]
  have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 hp.1
  have h1 := hp.2.1; have h2 := hp.2.2
  have : 4 * tdot a b c₀ p.1 p.2 * cZ a b c₀ p.1 p.2 < 0 := by nlinarith
  exact div_neg_of_neg_of_pos this hN

end MtlxSpec.LightBsdf.HalfPush
