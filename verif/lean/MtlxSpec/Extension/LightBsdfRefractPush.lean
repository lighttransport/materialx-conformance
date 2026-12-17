import MtlxSpec.Extension.LightBsdfRefractJacobian
import MtlxSpec.Extension.LightBsdfHalfPush

/-! EXT-SUPPORT: EXT-003 — injectivity, image and change of variables of the refraction map.

On `Sr` (normals `n` with `v·n > 0` whose refraction exists and points down) the map `n ↦ T_{x,y}` is injective
for `η > 0`, `η ≠ 1` (`injOn_Sr`): `m (η t + √k) = η² - 1` fixes the sign of `m`, and `m n = T + η v`. At `η = 1`
the map is constant, `T = -v`. `image_Sr` describes the image: the directions `T = (q, -√(1 - |q|²))` whose
generalized half-vector `w = σ (T + η v)`, `σ = sign(η - 1)`, has `w_z > 0`, `v·w > 0` and `T·w < 0`.
`lchange_refract` is the change of variables with the weight `m² (-T_z) / (N √k)`. -/

namespace MtlxSpec.LightBsdf.RefractPush

open MeasureTheory Set
open scoped ENNReal
open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.HalfChange MtlxSpec.LightBsdf.RefractJacobian

/-- The normals that face the view and refract it downwards. -/
def Sr (η a b c₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ 0 < tdot a b c₀ p.1 p.2 ∧ 0 < kk η a b c₀ p.1 p.2 ∧
    tZ η a b c₀ p.1 p.2 < 0}

/-- `m (η t + √k) = η² - 1`. -/
theorem mm_mul (η a b c₀ x y : ℝ) (hk : 0 ≤ kk η a b c₀ x y) :
    mm η a b c₀ x y * (η * tdot a b c₀ x y + Real.sqrt (kk η a b c₀ x y)) = η ^ 2 - 1 := by
  have hc : Real.sqrt (kk η a b c₀ x y) ^ 2 = 1 - η ^ 2 * (1 - tdot a b c₀ x y ^ 2) := by
    rw [Real.sq_sqrt hk]; rfl
  unfold mm
  linear_combination (-1 : ℝ) * hc

/-- `σ m > 0`, with `σ = 1` for `η > 1` and `σ = -1` for `η < 1`. -/
theorem sigma_mm_pos {η a b c₀ x y σ : ℝ} (hη : 0 < η) (hσ : σ ^ 2 = 1) (hση : 0 < σ * (η - 1))
    (ht : 0 < tdot a b c₀ x y) (hk : 0 < kk η a b c₀ x y) : 0 < σ * mm η a b c₀ x y := by
  have hD : 0 < η * tdot a b c₀ x y + Real.sqrt (kk η a b c₀ x y) :=
    add_pos (mul_pos hη ht) (Real.sqrt_pos.2 hk)
  have h := mm_mul η a b c₀ x y hk.le
  have h2 : 0 < σ * mm η a b c₀ x y * (η * tdot a b c₀ x y + Real.sqrt (kk η a b c₀ x y)) := by
    have e : σ * mm η a b c₀ x y * (η * tdot a b c₀ x y + Real.sqrt (kk η a b c₀ x y)) =
        σ * (η - 1) * (η + 1) := by
      rw [mul_assoc, h]; ring
    rw [e]; exact mul_pos hση (by linarith)
  exact pos_of_mul_pos_left h2 hD.le

theorem exists_sigma {η : ℝ} (hη1 : η ≠ 1) : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * (η - 1) := by
  rcases lt_or_gt_of_ne hη1 with h | h
  · exact ⟨-1, by norm_num, by linarith⟩
  · exact ⟨1, by norm_num, by linarith⟩

/-- **Injectivity** of the refraction map on `Sr`. -/
theorem injOn_Sr {η a b c₀ : ℝ} (hη : 0 < η) (hη1 : η ≠ 1) (hs : a * a + b * b + c₀ * c₀ = 1) :
    InjOn (refractMap η a b c₀) (Sr η a b c₀) := by
  rintro ⟨x, y⟩ ⟨hd, ht, hk, hz⟩ ⟨x', y'⟩ ⟨hd', ht', hk', hz'⟩ he
  simp only [] at hd ht hk hz hd' ht' hk' hz'
  obtain ⟨σ, hσ, hση⟩ := exists_sigma hη1
  have hX : tX η a b c₀ x y = tX η a b c₀ x' y' := congrArg Prod.fst he
  have hY : tY η a b c₀ x y = tY η a b c₀ x' y' := congrArg Prod.snd he
  have u := refract_unit hs hd hk.le
  have u' := refract_unit hs hd' hk'.le
  have hZ : tZ η a b c₀ x y = tZ η a b c₀ x' y' := by
    have hsq : tZ η a b c₀ x y ^ 2 = tZ η a b c₀ x' y' ^ 2 := by
      rw [hX, hY] at u; linarith
    have := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
    rw [abs_of_neg hz, abs_of_neg hz'] at this
    linarith
  have hm := sigma_mm_pos hη hσ hση ht hk
  have hm' := sigma_mm_pos hη hσ hση ht' hk'
  have e1 : mm η a b c₀ x y * x = mm η a b c₀ x' y' * x' := by unfold tX at hX; linarith
  have e2 : mm η a b c₀ x y * y = mm η a b c₀ x' y' * y' := by unfold tY at hY; linarith
  have e3 : mm η a b c₀ x y * Nz x y = mm η a b c₀ x' y' * Nz x' y' := by unfold tZ at hZ; linarith
  have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
  have hN2' : Nz x' y' * Nz x' y' = 1 - x' * x' - y' * y' := Real.mul_self_sqrt hd'.le
  have hmm : mm η a b c₀ x y = mm η a b c₀ x' y' := by
    have h1 : x * x + y * y + Nz x y * Nz x y = 1 := by linarith
    have h1' : x' * x' + y' * y' + Nz x' y' * Nz x' y' = 1 := by linarith
    have hsq : mm η a b c₀ x y ^ 2 = mm η a b c₀ x' y' ^ 2 := by
      linear_combination (mm η a b c₀ x y * x + mm η a b c₀ x' y' * x') * e1 +
        (mm η a b c₀ x y * y + mm η a b c₀ x' y' * y') * e2 +
        (mm η a b c₀ x y * Nz x y + mm η a b c₀ x' y' * Nz x' y') * e3 -
        mm η a b c₀ x y ^ 2 * h1 + mm η a b c₀ x' y' ^ 2 * h1'
    have hsq' : (σ * mm η a b c₀ x y) ^ 2 = (σ * mm η a b c₀ x' y') ^ 2 := by
      rw [mul_pow, mul_pow, hsq]
    have := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq'
    rw [abs_of_pos hm, abs_of_pos hm'] at this
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    exact mul_left_cancel₀ hσ0 this
  have hm0 : mm η a b c₀ x' y' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm'; exact lt_irrefl _ hm'
  rw [hmm] at e1 e2
  exact Prod.ext (mul_left_cancel₀ hm0 e1) (mul_left_cancel₀ hm0 e2)

/-- **The image of `Sr`.** -/
theorem image_Sr {η a b c₀ σ : ℝ} (hη : 0 < η) (hσ : σ ^ 2 = 1) (hση : 0 < σ * (η - 1))
    (hs : a * a + b * b + c₀ * c₀ = 1) :
    refractMap η a b c₀ '' Sr η a b c₀ =
      {q | 0 < 1 - q.1 * q.1 - q.2 * q.2 ∧
        0 < σ * (-Nz q.1 q.2 + η * c₀) ∧
        0 < σ * (a * (q.1 + η * a) + b * (q.2 + η * b) + c₀ * (-Nz q.1 q.2 + η * c₀)) ∧
        σ * (q.1 * (q.1 + η * a) + q.2 * (q.2 + η * b) + (-Nz q.1 q.2) * (-Nz q.1 q.2 + η * c₀)) < 0} := by
  ext q
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hd, ht, hk, hz⟩, rfl⟩
    simp only [] at hd ht hk hz
    have u := refract_unit hs hd hk.le
    have hm := sigma_mm_pos hη hσ hση ht hk
    have hN : 0 < Nz x y := Real.sqrt_pos.2 hd
    have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
    have hdisk : 0 < 1 - tX η a b c₀ x y * tX η a b c₀ x y - tY η a b c₀ x y * tY η a b c₀ x y := by
      have := mul_pos_of_neg_of_neg hz hz
      nlinarith
    have hNz : Nz (tX η a b c₀ x y) (tY η a b c₀ x y) = -tZ η a b c₀ x y := by
      unfold Nz
      rw [show 1 - tX η a b c₀ x y * tX η a b c₀ x y - tY η a b c₀ x y * tY η a b c₀ x y =
        (-tZ η a b c₀ x y) * (-tZ η a b c₀ x y) by nlinarith]
      exact Real.sqrt_mul_self (by linarith)
    have wx : tX η a b c₀ x y + η * a = mm η a b c₀ x y * x := by unfold tX; ring
    have wy : tY η a b c₀ x y + η * b = mm η a b c₀ x y * y := by unfold tY; ring
    have wz : tZ η a b c₀ x y + η * c₀ = mm η a b c₀ x y * Nz x y := by unfold tZ; ring
    have hdot := refract_dot (η := η) (a := a) (b := b) (c₀ := c₀) hd
    simp only [refractMap, mem_setOf_eq, hNz, neg_neg, wx, wy, wz]
    refine ⟨hdisk, ?_, ?_, ?_⟩
    · rw [show σ * (mm η a b c₀ x y * Nz x y) = σ * mm η a b c₀ x y * Nz x y by ring]
      exact mul_pos hm hN
    · have e : σ * (a * (mm η a b c₀ x y * x) + b * (mm η a b c₀ x y * y) + c₀ * (mm η a b c₀ x y * Nz x y)) =
          σ * mm η a b c₀ x y * tdot a b c₀ x y := by unfold tdot; ring
      rw [e]; exact mul_pos hm ht
    · have e : σ * (tX η a b c₀ x y * (mm η a b c₀ x y * x) + tY η a b c₀ x y * (mm η a b c₀ x y * y) +
            tZ η a b c₀ x y * (mm η a b c₀ x y * Nz x y)) =
          -(σ * mm η a b c₀ x y * Real.sqrt (kk η a b c₀ x y)) := by
        linear_combination σ * mm η a b c₀ x y * hdot
      rw [e]; exact neg_neg_of_pos (mul_pos hm (Real.sqrt_pos.2 hk))
  · rintro ⟨hd, h1, h2, h3⟩
    set Z := -Nz q.1 q.2 with hZdef
    have hZ : Z < 0 := neg_neg_of_pos (Real.sqrt_pos.2 hd)
    have hZ2 : Z * Z = 1 - q.1 * q.1 - q.2 * q.2 := by
      rw [hZdef, neg_mul_neg]; exact Real.mul_self_sqrt hd.le
    set X := q.1 + η * a with hX
    set Y := q.2 + η * b with hY
    set W := Z + η * c₀ with hW
    have hW0 : W ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact lt_irrefl _ h1
    have hS : 0 < X ^ 2 + Y ^ 2 + W ^ 2 := by
      have := sq_pos_of_ne_zero hW0
      positivity
    have hL := Real.sqrt_pos.2 hS
    have hLs := Real.mul_self_sqrt hS.le
    generalize Real.sqrt (X ^ 2 + Y ^ 2 + W ^ 2) = L at hL hLs
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    set x := σ * X / L with hx
    set y := σ * Y / L with hy
    have hz : 0 < σ * W / L := div_pos h1 hL
    have hsum : x * x + y * y + (σ * W / L) * (σ * W / L) = 1 := by
      rw [hx, hy]
      field_simp
      linear_combination (X ^ 2 + Y ^ 2 + W ^ 2) * hσ - hLs
    have hd' : 0 < 1 - x * x - y * y := by
      have := mul_pos hz hz; linarith
    have hN : Nz x y = σ * W / L := by
      unfold Nz
      rw [show 1 - x * x - y * y = (σ * W / L) * (σ * W / L) by linarith]
      exact Real.sqrt_mul_self hz.le
    have ht : tdot a b c₀ x y = σ * (a * X + b * Y + c₀ * W) / L := by
      unfold tdot; rw [hN, hx, hy]; ring
    have ht0 : 0 < tdot a b c₀ x y := ht ▸ div_pos h2 hL
    set m := σ * L with hm
    have mx : m * x = X := by
      rw [hm, hx]; field_simp; linear_combination X * hσ
    have my : m * y = Y := by
      rw [hm, hy]; field_simp; linear_combination Y * hσ
    have mz : m * Nz x y = W := by
      have e : σ * L * (σ * W / L) = σ ^ 2 * W := by field_simp
      rw [hm, hN, e, hσ, one_mul]
    set c := η * tdot a b c₀ x y - m with hc
    have hdotT : q.1 * x + q.2 * y + Z * Nz x y = -c := by
      have e : q.1 * x + q.2 * y + Z * Nz x y = m - η * tdot a b c₀ x y := by
        have hq1 : q.1 = m * x - η * a := by rw [mx, hX]; ring
        have hq2 : q.2 = m * y - η * b := by rw [my, hY]; ring
        have hq3 : Z = m * Nz x y - η * c₀ := by rw [mz, hW]; ring
        have h1' : x * x + y * y + Nz x y * Nz x y = 1 := by rw [hN]; exact hsum
        have htd : tdot a b c₀ x y = a * x + b * y + c₀ * Nz x y := rfl
        rw [hq1, hq2, hq3, htd]
        linear_combination m * h1'
      rw [e, hc]; ring
    have hc0 : 0 < c := by
      have e : σ * (q.1 * X + q.2 * Y + Z * W) = L * (q.1 * x + q.2 * y + Z * Nz x y) := by
        rw [hN, hx, hy]; field_simp
      rw [e, hdotT] at h3
      by_contra hcon
      exact absurd h3 (not_lt.2 (mul_nonneg hL.le (by linarith)))
    have hk : kk η a b c₀ x y = c ^ 2 := by
      have hq : q.1 * q.1 + q.2 * q.2 + Z * Z = 1 := by linarith
      have h1' : x * x + y * y + Nz x y * Nz x y = 1 := by rw [hN]; exact hsum
      have htd : tdot a b c₀ x y = a * x + b * y + c₀ * Nz x y := rfl
      have e : (m * x - η * a) ^ 2 + (m * y - η * b) ^ 2 + (m * Nz x y - η * c₀) ^ 2 = 1 := by
        rw [mx, my, mz, hX, hY, hW]
        linear_combination hq
      have e2 : m ^ 2 - 2 * m * η * tdot a b c₀ x y + η ^ 2 = 1 := by
        rw [htd]
        linear_combination e - m ^ 2 * h1' - η ^ 2 * hs
      unfold kk; rw [hc]; linear_combination (-1 : ℝ) * e2
    have hsq : Real.sqrt (kk η a b c₀ x y) = c := by rw [hk]; exact Real.sqrt_sq hc0.le
    have hmm : mm η a b c₀ x y = m := by unfold mm; rw [hsq, hc]; ring
    have hTX : tX η a b c₀ x y = q.1 := by unfold tX; rw [hmm, mx, hX]; ring
    have hTY : tY η a b c₀ x y = q.2 := by unfold tY; rw [hmm, my, hY]; ring
    have hTZ : tZ η a b c₀ x y = Z := by unfold tZ; rw [hmm, mz, hW]; ring
    exact ⟨(x, y), ⟨hd', ht0, hk ▸ pow_pos hc0 2, hTZ ▸ hZ⟩, Prod.ext hTX hTY⟩

theorem measurableSet_Sr (η a b c₀ : ℝ) : MeasurableSet (Sr η a b c₀) := by
  have hN : Measurable fun p : ℝ × ℝ => Nz p.1 p.2 := by
    unfold Nz; exact Real.continuous_sqrt.measurable.comp (by fun_prop)
  have ht : Measurable fun p : ℝ × ℝ => tdot a b c₀ p.1 p.2 := by unfold tdot; fun_prop
  have hk : Measurable fun p : ℝ × ℝ => kk η a b c₀ p.1 p.2 := by unfold kk; fun_prop
  have hc : Measurable fun p : ℝ × ℝ => Real.sqrt (kk η a b c₀ p.1 p.2) :=
    Real.continuous_sqrt.measurable.comp hk
  have hz : Measurable fun p : ℝ × ℝ => tZ η a b c₀ p.1 p.2 := by unfold tZ mm; fun_prop
  exact (measurableSet_lt measurable_const (by fun_prop :
      Measurable fun p : ℝ × ℝ => 1 - p.1 * p.1 - p.2 * p.2)).inter
    ((measurableSet_lt measurable_const ht).inter
      ((measurableSet_lt measurable_const hk).inter (measurableSet_lt hz measurable_const)))

/-- **Change of variables of the refraction:** `∫_{T(Sr)} g = ∫_{Sr} m² (-T_z) / (N √k) · g(T p) dp`. -/
theorem lchange_refract {η a b c₀ : ℝ} (hη : 0 < η) (hη1 : η ≠ 1) (hs : a * a + b * b + c₀ * c₀ = 1)
    (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in refractMap η a b c₀ '' Sr η a b c₀, g q =
      ∫⁻ p in Sr η a b c₀, ENNReal.ofReal (mm η a b c₀ p.1 p.2 ^ 2 * (-tZ η a b c₀ p.1 p.2) /
          (Nz p.1 p.2 * Real.sqrt (kk η a b c₀ p.1 p.2))) * g (refractMap η a b c₀ p) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (ℝ × ℝ))
    (measurableSet_Sr η a b c₀) (f := refractMap η a b c₀) (f' := refractDeriv η a b c₀)
    (fun p hp => (hasFDerivAt_refractMap η a b c₀ hp.1 hp.2.2.1).hasFDerivWithinAt)
    (injOn_Sr hη hη1 hs) g]
  refine setLIntegral_congr_fun (measurableSet_Sr η a b c₀) fun p hp => ?_
  have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 hp.1
  have hc : 0 < Real.sqrt (kk η a b c₀ p.1 p.2) := Real.sqrt_pos.2 hp.2.2.1
  have hz : 0 ≤ -tZ η a b c₀ p.1 p.2 := by linarith [hp.2.2.2]
  rw [det_refractDeriv η a b c₀ hp.1 hp.2.2.1,
    abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hz) (mul_pos hN hc).le)]

end MtlxSpec.LightBsdf.RefractPush
