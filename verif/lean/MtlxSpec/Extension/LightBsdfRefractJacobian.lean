import MtlxSpec.Extension.LightBsdfHalfChange

/-! EXT-SUPPORT: EXT-003 — the Jacobian of the refraction map in projected disk coordinates.

`lb_refract` maps a unit view `s = (a, b, c₀)` and a unit normal `n = (x, y, N)` to
`T = (η t - √k) n - η s`, with `t = n·s`, `k = 1 - η² (1 - t²)` and `η` the relative index. With
`m = η t - √k`, the components are `T_x = m x - η a`, `T_y = m y - η b`, `T_z = m N - η c₀`. `T` is a unit vector
(`refract_unit`), `n·T = -√k` (`refract_dot`), and the determinant of `∂(T_x, T_y)/∂(x, y)` is
`m² (-T_z) / (N √k)` (`det_refractDeriv`). Hence `dω_T / dω_n = m² / √k` (`refract_solid_angle`): this is the
half-vector Jacobian `(η_i (s·n) + η_t (T·n))² / (η_t² |T·n|)` of the generalized half-vector. -/

namespace MtlxSpec.LightBsdf.RefractJacobian

open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.HalfChange

/-- `k = 1 - η² (1 - t²)`: the refracted ray exists when `k > 0`. -/
noncomputable def kk (η a b c₀ x y : ℝ) : ℝ := 1 - η ^ 2 * (1 - tdot a b c₀ x y ^ 2)

/-- `m = η t - √k`, the coefficient of the normal. -/
noncomputable def mm (η a b c₀ x y : ℝ) : ℝ := η * tdot a b c₀ x y - Real.sqrt (kk η a b c₀ x y)

noncomputable def tX (η a b c₀ x y : ℝ) : ℝ := mm η a b c₀ x y * x - η * a
noncomputable def tY (η a b c₀ x y : ℝ) : ℝ := mm η a b c₀ x y * y - η * b
noncomputable def tZ (η a b c₀ x y : ℝ) : ℝ := mm η a b c₀ x y * Nz x y - η * c₀

/-- **The refracted vector is a unit vector.** -/
theorem refract_unit {η a b c₀ x y : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (h : 0 < 1 - x * x - y * y)
    (hk : 0 ≤ kk η a b c₀ x y) :
    tX η a b c₀ x y ^ 2 + tY η a b c₀ x y ^ 2 + tZ η a b c₀ x y ^ 2 = 1 := by
  have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt h.le
  have hc : Real.sqrt (kk η a b c₀ x y) ^ 2 = 1 - η ^ 2 * (1 - tdot a b c₀ x y ^ 2) := by
    rw [Real.sq_sqrt hk]; rfl
  have ht : tdot a b c₀ x y = a * x + b * y + c₀ * Nz x y := rfl
  unfold tX tY tZ mm
  generalize Real.sqrt (kk η a b c₀ x y) = c at hc ⊢
  generalize tdot a b c₀ x y = t at ht hc ⊢
  generalize Nz x y = N at hN2 ht ⊢
  have e : ((η * t - c) * x - η * a) ^ 2 + ((η * t - c) * y - η * b) ^ 2 + ((η * t - c) * N - η * c₀) ^ 2 =
      (η * t - c) ^ 2 * (x * x + y * y + N * N) - 2 * (η * t - c) * η * (a * x + b * y + c₀ * N) +
        η ^ 2 * (a * a + b * b + c₀ * c₀) := by ring
  have h1 : x * x + y * y + N * N = 1 := by linarith
  rw [e, h1, hs, ← ht]
  linear_combination hc

/-- `n·T = -√k`. -/
theorem refract_dot {η a b c₀ x y : ℝ} (h : 0 < 1 - x * x - y * y) :
    x * tX η a b c₀ x y + y * tY η a b c₀ x y + Nz x y * tZ η a b c₀ x y =
      -Real.sqrt (kk η a b c₀ x y) := by
  have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt h.le
  have ht : tdot a b c₀ x y = a * x + b * y + c₀ * Nz x y := rfl
  unfold tX tY tZ mm
  generalize Real.sqrt (kk η a b c₀ x y) = c
  generalize tdot a b c₀ x y = t at ht ⊢
  generalize Nz x y = N at hN2 ht ⊢
  linear_combination (η * t - c) * hN2 + η * ht

theorem mm_hasDerivAt {η : ℝ} {f : ℝ → ℝ} {g u : ℝ} (hf : HasDerivAt f g u) {e : ℝ → ℝ}
    (he : ∀ w, e w = η * f w - Real.sqrt (1 - η ^ 2 * (1 - f w ^ 2)))
    (hk : 0 < 1 - η ^ 2 * (1 - f u ^ 2)) :
    HasDerivAt e (-(η * e u / Real.sqrt (1 - η ^ 2 * (1 - f u ^ 2))) * g) u := by
  have hc : 0 < Real.sqrt (1 - η ^ 2 * (1 - f u ^ 2)) := Real.sqrt_pos.2 hk
  have h1 : HasDerivAt (fun w => 1 - η ^ 2 * (1 - f w ^ 2)) (η ^ 2 * (2 * f u * g)) u := by
    have := (((hf.pow 2).const_sub 1).const_mul (η ^ 2)).const_sub 1
    exact this.congr_deriv (by push_cast; ring)
  have h2 := (hf.const_mul η).sub (h1.sqrt hk.ne')
  have h3 : HasDerivAt e (η * g - η ^ 2 * (2 * f u * g) / (2 * Real.sqrt (1 - η ^ 2 * (1 - f u ^ 2)))) u :=
    h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => he w)
  refine h3.congr_deriv ?_
  rw [he u]
  field_simp
  ring

theorem mm_hasDerivAt_x {η a b c₀ x y : ℝ} (h : 0 < 1 - x * x - y * y) (hk : 0 < kk η a b c₀ x y) :
    HasDerivAt (fun w => mm η a b c₀ w y)
      (-(η * mm η a b c₀ x y / Real.sqrt (kk η a b c₀ x y)) * (a + c₀ * (-x / Nz x y))) x :=
  mm_hasDerivAt (tdot_hasDerivAt_x h) (fun _ => rfl) hk

theorem mm_hasDerivAt_y {η a b c₀ x y : ℝ} (h : 0 < 1 - x * x - y * y) (hk : 0 < kk η a b c₀ x y) :
    HasDerivAt (fun w => mm η a b c₀ x w)
      (-(η * mm η a b c₀ x y / Real.sqrt (kk η a b c₀ x y)) * (b + c₀ * (-y / Nz x y))) y :=
  mm_hasDerivAt (tdot_hasDerivAt_y h) (fun _ => rfl) hk

/-- `∂m/∂t = -η m / √k`, the factor of the four partial derivatives. -/
noncomputable def dm (η a b c₀ x y : ℝ) : ℝ := -(η * mm η a b c₀ x y / Real.sqrt (kk η a b c₀ x y))

noncomputable def refractMap (η a b c₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (tX η a b c₀ p.1 p.2, tY η a b c₀ p.1 p.2)

/-- The matrix of partial derivatives of `refractMap`. -/
noncomputable def refractDeriv (η a b c₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![dm η a b c₀ p.1 p.2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.1 + mm η a b c₀ p.1 p.2,
       dm η a b c₀ p.1 p.2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.1;
       dm η a b c₀ p.1 p.2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.2,
       dm η a b c₀ p.1 p.2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.2 + mm η a b c₀ p.1 p.2]).toContinuousLinearMap

theorem refractDeriv_apply (η a b c₀ : ℝ) (p q : ℝ × ℝ) :
    refractDeriv η a b c₀ p q =
      ((dm η a b c₀ p.1 p.2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.1 + mm η a b c₀ p.1 p.2) * q.1 +
          dm η a b c₀ p.1 p.2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.1 * q.2,
        dm η a b c₀ p.1 p.2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.2 * q.1 +
          (dm η a b c₀ p.1 p.2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.2 + mm η a b c₀ p.1 p.2) * q.2) := by
  unfold refractDeriv
  simp [Matrix.toLin_finTwoProd_apply]

theorem refractMap_differentiableAt (η a b c₀ : ℝ) {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2)
    (hk : 0 < kk η a b c₀ p.1 p.2) : DifferentiableAt ℝ (refractMap η a b c₀) p := by
  have hN : DifferentiableAt ℝ (fun q : ℝ × ℝ => Real.sqrt (1 - q.1 * q.1 - q.2 * q.2)) p :=
    DifferentiableAt.sqrt (by fun_prop) h.ne'
  have ht : DifferentiableAt ℝ (fun q : ℝ × ℝ => a * q.1 + b * q.2 +
      c₀ * Real.sqrt (1 - q.1 * q.1 - q.2 * q.2)) p := by fun_prop
  have hc : DifferentiableAt ℝ (fun q : ℝ × ℝ => Real.sqrt (1 - η ^ 2 * (1 - (a * q.1 + b * q.2 +
      c₀ * Real.sqrt (1 - q.1 * q.1 - q.2 * q.2)) ^ 2))) p :=
    DifferentiableAt.sqrt (by fun_prop) hk.ne'
  unfold refractMap tX tY mm kk tdot Nz
  fun_prop

/-- **The refraction map is Fréchet differentiable where the ray refracts, with the matrix of partials.** -/
theorem hasFDerivAt_refractMap (η a b c₀ : ℝ) {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2)
    (hk : 0 < kk η a b c₀ p.1 p.2) :
    HasFDerivAt (refractMap η a b c₀) (refractDeriv η a b c₀ p) p := by
  have hf := (refractMap_differentiableAt η a b c₀ h hk).hasFDerivAt
  have e : fderiv ℝ (refractMap η a b c₀) p = refractDeriv η a b c₀ p := by
    apply clm_ext_basis
    · have hm := mm_hasDerivAt_x h hk
      have hl : HasDerivAt (fun w : ℝ => refractMap η a b c₀ (w, p.2))
          (dm η a b c₀ p.1 p.2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.1 + mm η a b c₀ p.1 p.2,
           dm η a b c₀ p.1 p.2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.2) p.1 :=
        (((hm.mul (hasDerivAt_id' p.1)).sub_const (η * a)).congr_deriv (by unfold dm; ring)).prodMk
          (((hm.mul_const p.2).sub_const (η * b)).congr_deriv (by unfold dm; ring))
      have hg : HasDerivAt (fun w : ℝ => ((w, p.2) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) p.1 :=
        (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hc := hf.comp_hasDerivAt p.1 hg
      rw [refractDeriv_apply]
      simpa using hc.unique hl
    · have hm := mm_hasDerivAt_y h hk
      have hl : HasDerivAt (fun w : ℝ => refractMap η a b c₀ (p.1, w))
          (dm η a b c₀ p.1 p.2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.1,
           dm η a b c₀ p.1 p.2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.2 + mm η a b c₀ p.1 p.2) p.2 :=
        (((hm.mul_const p.1).sub_const (η * a)).congr_deriv (by unfold dm; ring)).prodMk
          (((hm.mul (hasDerivAt_id' p.2)).sub_const (η * b)).congr_deriv (by unfold dm; ring))
      have hg : HasDerivAt (fun w : ℝ => ((p.1, w) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
      have hc := hf.comp_hasDerivAt p.2 hg
      rw [refractDeriv_apply]
      simpa using hc.unique hl
  rw [← e]; exact hf

/-- **The determinant of the derivative is `m² (-T_z) / (N √k)`.** -/
theorem det_refractDeriv (η a b c₀ : ℝ) {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2)
    (hk : 0 < kk η a b c₀ p.1 p.2) :
    (refractDeriv η a b c₀ p).det = mm η a b c₀ p.1 p.2 ^ 2 * (-tZ η a b c₀ p.1 p.2) /
      (Nz p.1 p.2 * Real.sqrt (kk η a b c₀ p.1 p.2)) := by
  unfold refractDeriv
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 h
  have hc : 0 < Real.sqrt (kk η a b c₀ p.1 p.2) := Real.sqrt_pos.2 hk
  have hN2 : Nz p.1 p.2 * Nz p.1 p.2 = 1 - p.1 * p.1 - p.2 * p.2 := Real.mul_self_sqrt h.le
  have ht : tdot a b c₀ p.1 p.2 = a * p.1 + b * p.2 + c₀ * Nz p.1 p.2 := rfl
  have hm : mm η a b c₀ p.1 p.2 = η * tdot a b c₀ p.1 p.2 - Real.sqrt (kk η a b c₀ p.1 p.2) := rfl
  unfold dm tZ
  generalize mm η a b c₀ p.1 p.2 = m at hm ⊢
  generalize Real.sqrt (kk η a b c₀ p.1 p.2) = c at hc hm ⊢
  generalize tdot a b c₀ p.1 p.2 = t at ht hm
  generalize Nz p.1 p.2 = N at hN hN2 ht ⊢
  have key : (a * N - c₀ * p.1) * p.1 + (b * N - c₀ * p.2) * p.2 = t * N - c₀ := by
    linear_combination (-N) * ht - c₀ * hN2
  have hS : (a + c₀ * (-p.1 / N)) * p.1 + (b + c₀ * (-p.2 / N)) * p.2 = (t * N - c₀) / N := by
    rw [eq_div_iff hN.ne', ← key]
    field_simp
    try ring
  calc _ = m ^ 2 + m * (-(η * m / c)) * ((a + c₀ * (-p.1 / N)) * p.1 + (b + c₀ * (-p.2 / N)) * p.2) := by ring
    _ = m ^ 2 * (-(m * N - η * c₀)) / (N * c) := by
      rw [hS, hm]
      field_simp
      ring

/-- **The solid-angle Jacobian:** where `T` points down, `|det| · N / |T_z| = m² / √k`, that is
`dω_T = (m² / √k) dω_n`. -/
theorem refract_solid_angle (η a b c₀ : ℝ) {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2)
    (hk : 0 < kk η a b c₀ p.1 p.2) (hz : tZ η a b c₀ p.1 p.2 < 0) :
    |(refractDeriv η a b c₀ p).det| * Nz p.1 p.2 / |tZ η a b c₀ p.1 p.2| =
      mm η a b c₀ p.1 p.2 ^ 2 / Real.sqrt (kk η a b c₀ p.1 p.2) := by
  have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 h
  have hc : 0 < Real.sqrt (kk η a b c₀ p.1 p.2) := Real.sqrt_pos.2 hk
  have hz' : 0 < -tZ η a b c₀ p.1 p.2 := neg_pos.2 hz
  have hz0 : tZ η a b c₀ p.1 p.2 ≠ 0 := hz.ne
  rw [det_refractDeriv η a b c₀ h hk, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hz'.le)
    (mul_pos hN hc).le), abs_of_neg hz]
  field_simp

end MtlxSpec.LightBsdf.RefractJacobian
