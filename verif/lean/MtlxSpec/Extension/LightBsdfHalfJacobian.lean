import Mathlib

/-! EXT-SUPPORT: EXT-003 — the Jacobian of the reflection map in projected disk coordinates.

A unit normal `n` of the upper hemisphere is `(x, y, N)` with `N = sqrt(1 - x² - y²)` and area element
`dω_n = dx dy / N`. Reflecting a fixed vector `s = (a, b, c₀)` about `n` gives
`c = 2 (n·s) n - s`, whose components are `c_x = 2 t x - a`, `c_y = 2 t y - b`, `c_z = 2 t N - c₀` with
`t = n·s = a x + b y + c₀ N`. The determinant of `∂(c_x, c_y)/∂(x, y)` is `4 t c_z / N`, so
`dc_x dc_y / |c_z| = 4 t · dx dy / N`: the area Jacobian of the reflection is `4 (n·s)`
(`jacobian_det`). The derivatives are those of `reflect_hasDerivAt_*`. -/

namespace MtlxSpec.LightBsdf.HalfJacobian

/-- `N = sqrt(1 - x² - y²)`. -/
noncomputable def Nz (x y : ℝ) : ℝ := Real.sqrt (1 - x * x - y * y)

/-- `t = n·s`. -/
noncomputable def tdot (a b c₀ x y : ℝ) : ℝ := a * x + b * y + c₀ * Nz x y

noncomputable def cX (a b c₀ x y : ℝ) : ℝ := 2 * tdot a b c₀ x y * x - a
noncomputable def cY (a b c₀ x y : ℝ) : ℝ := 2 * tdot a b c₀ x y * y - b
noncomputable def cZ (a b c₀ x y : ℝ) : ℝ := 2 * tdot a b c₀ x y * Nz x y - c₀

theorem Nz_hasDerivAt_x {x y : ℝ} (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t => Nz t y) (-x / Nz x y) x := by
  have hN : 0 < Nz x y := Real.sqrt_pos.2 h
  have h1 : HasDerivAt (fun t : ℝ => 1 - t * t - y * y) (-(2 * x)) x := by
    have := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_sub 1).sub_const (y * y)
    convert this using 1; ring
  have h2 := h1.sqrt h.ne'
  have e : -(2 * x) / (2 * Real.sqrt (1 - x * x - y * y)) = -x / Nz x y := by
    unfold Nz; field_simp
  rw [e] at h2
  exact h2

theorem Nz_hasDerivAt_y {x y : ℝ} (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t => Nz x t) (-y / Nz x y) y := by
  have hN : 0 < Nz x y := Real.sqrt_pos.2 h
  have h1 : HasDerivAt (fun t : ℝ => 1 - x * x - t * t) (-(2 * y)) y := by
    have := ((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_sub (1 - x * x)
    convert this using 1; ring
  have h2 := h1.sqrt h.ne'
  have e : -(2 * y) / (2 * Real.sqrt (1 - x * x - y * y)) = -y / Nz x y := by
    unfold Nz; field_simp
  rw [e] at h2
  exact h2

theorem tdot_hasDerivAt_x {a b c₀ x y : ℝ} (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t => tdot a b c₀ t y) (a + c₀ * (-x / Nz x y)) x := by
  have := (((hasDerivAt_id' x).const_mul a).add_const (b * y)).add
    ((Nz_hasDerivAt_x (y := y) h).const_mul c₀)
  exact this.congr_deriv (by ring)

theorem tdot_hasDerivAt_y {a b c₀ x y : ℝ} (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t => tdot a b c₀ x t) (b + c₀ * (-y / Nz x y)) y := by
  have := (((hasDerivAt_id' y).const_mul b).const_add (a * x)).add
    ((Nz_hasDerivAt_y (x := x) h).const_mul c₀)
  exact this.congr_deriv (by ring)

/-- `∂c_x/∂x`, `∂c_x/∂y`, `∂c_y/∂x`, `∂c_y/∂y` of the reflection map. -/
theorem cX_hasDerivAt_x {a b c₀ x y : ℝ} (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t => cX a b c₀ t y)
      (2 * (a + c₀ * (-x / Nz x y)) * x + 2 * tdot a b c₀ x y) x := by
  have := (((tdot_hasDerivAt_x (a := a) (b := b) (c₀ := c₀) h).const_mul 2).mul
    (hasDerivAt_id' x)).sub_const a
  exact this.congr_deriv (by ring)

theorem cX_hasDerivAt_y {a b c₀ x y : ℝ} (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t => cX a b c₀ x t) (2 * (b + c₀ * (-y / Nz x y)) * x) y := by
  have := (((tdot_hasDerivAt_y (a := a) (b := b) (c₀ := c₀) h).const_mul 2).mul_const x).sub_const a
  exact this.congr_deriv (by ring)

theorem cY_hasDerivAt_x {a b c₀ x y : ℝ} (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t => cY a b c₀ t y) (2 * (a + c₀ * (-x / Nz x y)) * y) x := by
  have := (((tdot_hasDerivAt_x (a := a) (b := b) (c₀ := c₀) h).const_mul 2).mul_const y).sub_const b
  exact this.congr_deriv (by ring)

theorem cY_hasDerivAt_y {a b c₀ x y : ℝ} (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t => cY a b c₀ x t)
      (2 * (b + c₀ * (-y / Nz x y)) * y + 2 * tdot a b c₀ x y) y := by
  have := (((tdot_hasDerivAt_y (a := a) (b := b) (c₀ := c₀) h).const_mul 2).mul
    (hasDerivAt_id' y)).sub_const b
  exact this.congr_deriv (by ring)

/-- **The Jacobian of the reflection map.** `∂(c_x, c_y)/∂(x, y) = 4 t c_z / N`. -/
theorem jacobian_det {a b c₀ x y : ℝ} (h : 0 < 1 - x * x - y * y) :
    (2 * (a + c₀ * (-x / Nz x y)) * x + 2 * tdot a b c₀ x y) *
        (2 * (b + c₀ * (-y / Nz x y)) * y + 2 * tdot a b c₀ x y) -
      (2 * (b + c₀ * (-y / Nz x y)) * x) * (2 * (a + c₀ * (-x / Nz x y)) * y) =
    4 * tdot a b c₀ x y * cZ a b c₀ x y / Nz x y := by
  have hN : 0 < Nz x y := Real.sqrt_pos.2 h
  have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt h.le
  have ht : tdot a b c₀ x y = a * x + b * y + c₀ * Nz x y := rfl
  have hcz : cZ a b c₀ x y = 2 * tdot a b c₀ x y * Nz x y - c₀ := rfl
  rw [hcz]
  generalize tdot a b c₀ x y = t at ht ⊢
  generalize Nz x y = N at hN hN2 ht ⊢
  have hxy : x * x + y * y = 1 - N * N := by linarith
  have key : x * (c₀ * (-x / N)) + y * (c₀ * (-y / N)) = c₀ * N - c₀ / N := by
    have e : x * (c₀ * (-x / N)) + y * (c₀ * (-y / N)) = -c₀ * (x * x + y * y) / N := by ring
    rw [e, hxy]; field_simp; ring
  have hs : x * (a + c₀ * (-x / N)) + y * (b + c₀ * (-y / N)) = t - c₀ / N := by
    have e : x * (a + c₀ * (-x / N)) + y * (b + c₀ * (-y / N)) =
        (a * x + b * y) + (x * (c₀ * (-x / N)) + y * (c₀ * (-y / N))) := by ring
    rw [e, key, ht]; ring
  calc (2 * (a + c₀ * (-x / N)) * x + 2 * t) * (2 * (b + c₀ * (-y / N)) * y + 2 * t) -
        (2 * (b + c₀ * (-y / N)) * x) * (2 * (a + c₀ * (-x / N)) * y)
      = 4 * t * (x * (a + c₀ * (-x / N)) + y * (b + c₀ * (-y / N))) + 4 * t ^ 2 := by ring
    _ = 4 * t * (2 * t * N - c₀) / N := by
        rw [hs]; field_simp; ring

/-- **The reflected vector is a unit vector:** `c_x² + c_y² + c_z² = 1` for a unit `s` and a unit `n`. -/
theorem reflect_unit {a b c₀ x y : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1) (h : 0 < 1 - x * x - y * y) :
    cX a b c₀ x y ^ 2 + cY a b c₀ x y ^ 2 + cZ a b c₀ x y ^ 2 = 1 := by
  have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt h.le
  have ht : tdot a b c₀ x y = a * x + b * y + c₀ * Nz x y := rfl
  unfold cX cY cZ
  generalize tdot a b c₀ x y = t at ht ⊢
  generalize Nz x y = N at hN2 ht ⊢
  have e1 : x * x + y * y + N * N = 1 := by linarith
  linear_combination (4 * t ^ 2) * e1 + hs + (4 * t) * ht

/-- **The reflection map is injective on `{t > 0}` restricted to one sign of `c_z`.** Two unit normals with
positive `n·s` whose reflections have the same `(c_x, c_y)` and `c_z c_z' ≥ 0` coincide. -/
theorem reflect_injOn {a b c₀ x y x' y' : ℝ} (hs : a * a + b * b + c₀ * c₀ = 1)
    (h : 0 < 1 - x * x - y * y) (h' : 0 < 1 - x' * x' - y' * y')
    (ht : 0 < tdot a b c₀ x y) (ht' : 0 < tdot a b c₀ x' y')
    (hz : 0 ≤ cZ a b c₀ x y * cZ a b c₀ x' y')
    (hx : cX a b c₀ x y = cX a b c₀ x' y') (hy : cY a b c₀ x y = cY a b c₀ x' y') :
    x = x' ∧ y = y' := by
  have u := reflect_unit hs h
  have u' := reflect_unit hs h'
  have hzz : cZ a b c₀ x y = cZ a b c₀ x' y' := by
    have e : cZ a b c₀ x y ^ 2 = cZ a b c₀ x' y' ^ 2 := by rw [hx, hy] at u; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h1 | h1
    · exact h1
    · have h0 : cZ a b c₀ x y = 0 := by
        rw [h1] at hz; nlinarith [sq_nonneg (cZ a b c₀ x' y')]
      rw [h0] at h1; linarith
  have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt h.le
  have hN2' : Nz x' y' * Nz x' y' = 1 - x' * x' - y' * y' := Real.mul_self_sqrt h'.le
  have hN : 0 < Nz x y := Real.sqrt_pos.2 h
  have hN' : 0 < Nz x' y' := Real.sqrt_pos.2 h'
  simp only [cX] at hx
  simp only [cY] at hy
  simp only [cZ] at hzz
  generalize tdot a b c₀ x y = t at ht hx hy hzz
  generalize tdot a b c₀ x' y' = t' at ht' hx hy hzz
  generalize Nz x y = N at hN hN2 hzz
  generalize Nz x' y' = N' at hN' hN2' hzz
  have k1 : t * x = t' * x' := by linarith
  have k2 : t * y = t' * y' := by linarith
  have k3 : t * N = t' * N' := by linarith
  have tt : t ^ 2 = t' ^ 2 := by
    have e1 : x * x + y * y + N * N = 1 := by linarith
    have e2 : x' * x' + y' * y' + N' * N' = 1 := by linarith
    calc t ^ 2 = t ^ 2 * (x * x + y * y + N * N) := by rw [e1]; ring
      _ = (t * x) ^ 2 + (t * y) ^ 2 + (t * N) ^ 2 := by ring
      _ = (t' * x') ^ 2 + (t' * y') ^ 2 + (t' * N') ^ 2 := by rw [k1, k2, k3]
      _ = t' ^ 2 * (x' * x' + y' * y' + N' * N') := by ring
      _ = t' ^ 2 := by rw [e2]; ring
  have htt : t = t' := (sq_eq_sq₀ ht.le ht'.le).1 tt
  subst htt
  exact ⟨mul_left_cancel₀ ht.ne' k1, mul_left_cancel₀ ht.ne' k2⟩

end MtlxSpec.LightBsdf.HalfJacobian
