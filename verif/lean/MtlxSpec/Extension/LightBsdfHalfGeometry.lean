import MtlxSpec.Extension.LightBsdfHalfRel

/-! EXT-SUPPORT: EXT-003 — the geometry of the visible-normal sampler of `lb_half`.

The sampler draws a point `c = (r cos φ, r sin φ, z)` of the unit sphere with `z` uniform in
`[-s_z, 1]` and `φ` uniform (`r = sqrt(1 - z²)`), adds the unit view `s`, and normalizes. Three facts
that the density of the half-vector rests on are proved here, with no measure theory:

* `capPoint_unit`, `capCross_norm`: `c` is a unit vector and the area element of the parametrization
  `(z, φ) ↦ c` is exactly `dz dφ` (Archimedes), so uniform `(z, φ)` is uniform on the cap;
* `reflect_half`: with `h = c + s` and `n = h/‖h‖`, `c` is the reflection of `s` about `n`
  (`c = 2 (n·s) n - s`) and `n·s = ‖h‖/2`, so the half-vector map is the inverse of reflection;
* `qStar_eq_cap`: the exact half-vector `q*` of `LightBsdfHalfRel` is `diag(a, a, 1)(c + s)`.

The remaining step, the change of variables from `c` to `n` (area Jacobian `4 (n·s)`) and the
cap's pushforward, needs a measure on the sphere and is not proved. -/

namespace MtlxSpec.LightBsdf.HalfGeometry

open MtlxSpec.LightBsdf.HalfRel

/-- The point of the unit sphere at height `z` and azimuth `φ`. -/
noncomputable def capPoint (z φ : ℝ) : V3 :=
  !₂[Real.sqrt (1 - z * z) * Real.cos φ, Real.sqrt (1 - z * z) * Real.sin φ, z]

theorem capPoint_unit {z : ℝ} (hz : |z| ≤ 1) (φ : ℝ) : ‖capPoint z φ‖ = 1 := by
  unfold capPoint
  rw [norm3, Real.sqrt_eq_one]
  have h : Real.sqrt (1 - z * z) ^ 2 = 1 - z * z := Real.sq_sqrt (by nlinarith [abs_le.1 hz])
  have := Real.sin_sq_add_cos_sq φ
  calc (Real.sqrt (1 - z * z) * Real.cos φ) ^ 2 + (Real.sqrt (1 - z * z) * Real.sin φ) ^ 2 + z ^ 2
      = Real.sqrt (1 - z * z) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + z ^ 2 := by ring
    _ = 1 := by rw [this, h]; ring

/-- **Area element of the parametrization.** The partial derivatives of the cap point are
`a = (-z/r cos φ, -z/r sin φ, 1)` in `z` and `b = (-r sin φ, r cos φ, 0)` in `φ`
(`r = sqrt(1 - z²)`); their cross product `a × b` has norm `1` for `|z| < 1`, so `dA = dz dφ`:
uniform `(z, φ)` is uniform on the sphere (Archimedes). -/
theorem cap_area_element {z : ℝ} (hz : |z| < 1) (φ : ℝ) :
    (-(Real.sqrt (1 - z * z) * Real.cos φ)) ^ 2 + (-(Real.sqrt (1 - z * z) * Real.sin φ)) ^ 2 +
      ((-z / Real.sqrt (1 - z * z) * Real.cos φ) * (Real.sqrt (1 - z * z) * Real.cos φ) -
        (-z / Real.sqrt (1 - z * z) * Real.sin φ) * (-(Real.sqrt (1 - z * z) * Real.sin φ))) ^ 2 = 1 := by
  have hpos : 0 < 1 - z * z := by nlinarith [abs_lt.1 hz]
  have hr : 0 < Real.sqrt (1 - z * z) := Real.sqrt_pos.2 hpos
  have h : Real.sqrt (1 - z * z) ^ 2 = 1 - z * z := Real.sq_sqrt hpos.le
  have hsc := Real.sin_sq_add_cos_sq φ
  generalize Real.sqrt (1 - z * z) = r at hr h ⊢
  have e : (-z / r * Real.cos φ) * (r * Real.cos φ) - (-z / r * Real.sin φ) * (-(r * Real.sin φ)) =
      -z * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
    field_simp; ring
  rw [e, hsc]
  nlinarith [h]

/-- The components of the parametrization are differentiable in `z` with the derivatives used above. -/
theorem capPoint_hasDerivAt_z {z : ℝ} (hz : |z| < 1) (φ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t * t) * Real.cos φ)
      (-z / Real.sqrt (1 - z * z) * Real.cos φ) z ∧
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t * t) * Real.sin φ)
      (-z / Real.sqrt (1 - z * z) * Real.sin φ) z := by
  have hpos : 0 < 1 - z * z := by nlinarith [abs_lt.1 hz]
  have h1 : HasDerivAt (fun t : ℝ => 1 - t * t) (-(2 * z)) z := by
    have := ((hasDerivAt_id' z).mul (hasDerivAt_id' z)).const_sub 1
    convert this using 1; ring
  have h2 := h1.sqrt hpos.ne'
  have e : -(2 * z) / (2 * Real.sqrt (1 - z * z)) = -z / Real.sqrt (1 - z * z) := by
    have : Real.sqrt (1 - z * z) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp
  rw [e] at h2
  exact ⟨h2.mul_const _, h2.mul_const _⟩

/-- The components of the parametrization are differentiable in `φ`. -/
theorem capPoint_hasDerivAt_phi (z φ : ℝ) :
    HasDerivAt (fun p : ℝ => Real.sqrt (1 - z * z) * Real.cos p)
      (-(Real.sqrt (1 - z * z) * Real.sin φ)) φ ∧
    HasDerivAt (fun p : ℝ => Real.sqrt (1 - z * z) * Real.sin p)
      (Real.sqrt (1 - z * z) * Real.cos φ) φ :=
  ⟨by simpa using (Real.hasDerivAt_cos φ).const_mul (Real.sqrt (1 - z * z)),
    (Real.hasDerivAt_sin φ).const_mul (Real.sqrt (1 - z * z))⟩

/-- **The half-vector map is the inverse of reflection.** For unit `c`, `s` with `c + s ≠ 0`, `h = c + s` and
`n = h/‖h‖`: `n·s = ‖h‖/2` and `c = 2 (n·s) n - s`. -/
theorem reflect_half {c s : V3} (hc : ‖c‖ = 1) (hs : ‖s‖ = 1) (hh : c + s ≠ 0) :
    inner ℝ (‖c + s‖⁻¹ • (c + s)) s = ‖c + s‖ / 2 ∧
    (2 * inner ℝ (‖c + s‖⁻¹ • (c + s)) s) • (‖c + s‖⁻¹ • (c + s)) - s = c := by
  have hpos : 0 < ‖c + s‖ := norm_pos_iff.2 hh
  have hsq : ‖c + s‖ ^ 2 = 2 + 2 * inner ℝ c s := by
    rw [norm_add_sq_real, hc, hs]; ring
  have hin : inner ℝ (c + s) s = ‖c + s‖ ^ 2 / 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hs, hsq]; ring
  have h1 : inner ℝ (‖c + s‖⁻¹ • (c + s)) s = ‖c + s‖ / 2 := by
    rw [real_inner_smul_left, hin]; field_simp
  refine ⟨h1, ?_⟩
  rw [h1, smul_smul]
  have : (2 * (‖c + s‖ / 2) * ‖c + s‖⁻¹) = 1 := by field_simp
  rw [this, one_smul]; abel

/-- The height of the cap point: `z = 1 - (1 + s_z) w` with `w = u₂`, so `z` is uniform on `[-s_z, 1]`
when `w` is uniform on `[0, 1]`, and `z + s_z = (1 - w)(1 + s_z) ≥ 0`. -/
theorem z0_affine (w sz : ℝ) : z0 w sz = 1 - (1 + sz) * w := by unfold z0; ring

theorem z0_mem {w sz : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hsz : |sz| ≤ 1) :
    -sz ≤ z0 w sz ∧ z0 w sz ≤ 1 := by
  have := abs_le.1 hsz
  unfold z0; constructor <;> nlinarith [mul_nonneg hw0 (by linarith : 0 ≤ 1 + sz),
    mul_nonneg (sub_nonneg.2 hw1) (by linarith : 0 ≤ 1 + sz)]

/-- **`q*` is the unstretched sum of the cap point and the view.** -/
theorem qStar_eq_cap (a w φ px py vz : ℝ) :
    qStar a w φ px py vz =
      !₂[a * (Real.sqrt (1 - z0 w (sz0 px py vz) * z0 w (sz0 px py vz)) * Real.cos φ + sx0 px py vz),
         a * (Real.sqrt (1 - z0 w (sz0 px py vz) * z0 w (sz0 px py vz)) * Real.sin φ + sy0 px py vz),
         z0 w (sz0 px py vz) + sz0 px py vz] := rfl

end MtlxSpec.LightBsdf.HalfGeometry
