import MtlxSpec.Extension.LightBsdfHalfJacobian

/-! EXT-SUPPORT: EXT-003 — the reflection map `(x, y) ↦ (c_x, c_y)` as a map of `ℝ × ℝ` with its Fréchet
derivative, ready for the change-of-variables theorem.

`reflectMap a b c₀ p = (c_x, c_y)` at `p = (x, y)`; on the open disk `x² + y² < 1` it is differentiable
with the matrix of `LightBsdfHalfJacobian` (`hasFDerivAt_reflectMap`), whose determinant is
`4 t c_z / N` (`det_reflectDeriv`). -/

namespace MtlxSpec.LightBsdf.HalfChange

open MtlxSpec.LightBsdf.HalfJacobian

/-- The reflection map in disk coordinates. -/
noncomputable def reflectMap (a b c₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (cX a b c₀ p.1 p.2, cY a b c₀ p.1 p.2)

/-- Its derivative: the matrix of partial derivatives of `LightBsdfHalfJacobian`. -/
noncomputable def reflectDeriv (a b c₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.1 + 2 * tdot a b c₀ p.1 p.2,
       2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.1;
       2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.2,
       2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.2 + 2 * tdot a b c₀ p.1 p.2]).toContinuousLinearMap

theorem reflectMap_differentiableAt (a b c₀ : ℝ) {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2) :
    DifferentiableAt ℝ (reflectMap a b c₀) p := by
  have hs : DifferentiableAt ℝ (fun q : ℝ × ℝ => Real.sqrt (1 - q.1 * q.1 - q.2 * q.2)) p :=
    DifferentiableAt.sqrt (by fun_prop) h.ne'
  unfold reflectMap cX cY tdot Nz
  fun_prop

theorem clm_ext_basis {D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ} (h1 : D₁ (1, 0) = D₂ (1, 0))
    (h2 : D₁ (0, 1) = D₂ (0, 1)) : D₁ = D₂ := by
  refine ContinuousLinearMap.ext fun q => ?_
  have e : q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

theorem reflectDeriv_apply (a b c₀ : ℝ) (p q : ℝ × ℝ) :
    reflectDeriv a b c₀ p q =
      ((2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.1 + 2 * tdot a b c₀ p.1 p.2) * q.1 +
          2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.1 * q.2,
        2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.2 * q.1 +
          (2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.2 + 2 * tdot a b c₀ p.1 p.2) * q.2) := by
  unfold reflectDeriv
  simp [Matrix.toLin_finTwoProd_apply]

/-- **The reflection map is Fréchet differentiable on the open disk, with the matrix of partials.** -/
theorem hasFDerivAt_reflectMap (a b c₀ : ℝ) {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2) :
    HasFDerivAt (reflectMap a b c₀) (reflectDeriv a b c₀ p) p := by
  have hd := reflectMap_differentiableAt a b c₀ h
  have hf := hd.hasFDerivAt
  have e : fderiv ℝ (reflectMap a b c₀) p = reflectDeriv a b c₀ p := by
    apply clm_ext_basis
    · have hl : HasDerivAt (fun t : ℝ => reflectMap a b c₀ (t, p.2))
          (2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.1 + 2 * tdot a b c₀ p.1 p.2,
           2 * (a + c₀ * (-p.1 / Nz p.1 p.2)) * p.2) p.1 :=
        (cX_hasDerivAt_x (a := a) (b := b) (c₀ := c₀) h).prodMk (cY_hasDerivAt_x h)
      have hg : HasDerivAt (fun t : ℝ => ((t, p.2) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) p.1 :=
        (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hc := hf.comp_hasDerivAt p.1 hg
      rw [reflectDeriv_apply]
      simpa using hc.unique hl
    · have hl : HasDerivAt (fun t : ℝ => reflectMap a b c₀ (p.1, t))
          (2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.1,
           2 * (b + c₀ * (-p.2 / Nz p.1 p.2)) * p.2 + 2 * tdot a b c₀ p.1 p.2) p.2 :=
        (cX_hasDerivAt_y (a := a) (b := b) (c₀ := c₀) h).prodMk (cY_hasDerivAt_y h)
      have hg : HasDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
      have hc := hf.comp_hasDerivAt p.2 hg
      rw [reflectDeriv_apply]
      simpa using hc.unique hl
  rw [← e]; exact hf

/-- **The determinant of the derivative is `4 t c_z / N`.** -/
theorem det_reflectDeriv (a b c₀ : ℝ) {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2) :
    (reflectDeriv a b c₀ p).det = 4 * tdot a b c₀ p.1 p.2 * cZ a b c₀ p.1 p.2 / Nz p.1 p.2 := by
  unfold reflectDeriv
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  exact jacobian_det h

end MtlxSpec.LightBsdf.HalfChange
