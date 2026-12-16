import Mathlib

/-! EXT-SUPPORT: EXT-003 — the unstretching map of the `lb_half` sampler in disk coordinates.

The sampler draws `n'` for the stretched view and returns `n = normalize(a n'_x, a n'_y, n'_z)`. In the
projected coordinates `(x, y)` of the unit hemisphere this is the radial map
`Φ(x, y) = (a x, a y) / L`, `L² = (1 - x² - y²) + a² (x² + y²)`, with Jacobian determinant `a² / L⁴`
(`det_stretchDeriv`), injective on the open unit disk (`stretch_injOn`) and onto it (`stretch_image`). -/

namespace MtlxSpec.LightBsdf.HalfStretch

open MeasureTheory Set Real
open scoped ENNReal

/-- `L² = (1 - x² - y²) + a² (x² + y²)`. -/
noncomputable def Lq (a x y : ℝ) : ℝ := Real.sqrt ((1 - x * x - y * y) + a * a * (x * x + y * y))

theorem Lq_pos {a x y : ℝ} (ha : 0 < a) (h : 0 < 1 - x * x - y * y) : 0 < Lq a x y := by
  unfold Lq; apply Real.sqrt_pos.2; nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_pos ha ha]

theorem Lq_sq {a x y : ℝ} (ha : 0 < a) (h : 0 < 1 - x * x - y * y) :
    Lq a x y * Lq a x y = (1 - x * x - y * y) + a * a * (x * x + y * y) :=
  Real.mul_self_sqrt (by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_pos ha ha])

noncomputable def stretchX (a x y : ℝ) : ℝ := a * x / Lq a x y
noncomputable def stretchY (a x y : ℝ) : ℝ := a * y / Lq a x y

theorem Lq_hasDerivAt_x {a x y : ℝ} (ha : 0 < a) (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t : ℝ => Lq a t y) (-(1 - a * a) * x / Lq a x y) x := by
  have hS : 0 < (1 - x * x - y * y) + a * a * (x * x + y * y) := by
    nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_pos ha ha]
  have h1 : HasDerivAt (fun t : ℝ => (1 - t * t - y * y) + a * a * (t * t + y * y))
      (-(2 * x) + a * a * (2 * x)) x := by
    have := HasDerivAt.add ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_sub 1).sub_const (y * y))
      (HasDerivAt.const_mul (a * a) (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).add_const (y * y)))
    convert this using 1; ring
  have h2 : HasDerivAt (fun t : ℝ => Lq a t y) ((-(2 * x) + a * a * (2 * x)) / (2 * Lq a x y)) x :=
    h1.sqrt hS.ne'
  refine h2.congr_deriv ?_
  have : Lq a x y ≠ 0 := (Lq_pos ha h).ne'
  field_simp; ring

theorem Lq_hasDerivAt_y {a x y : ℝ} (ha : 0 < a) (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t : ℝ => Lq a x t) (-(1 - a * a) * y / Lq a x y) y := by
  have hS : 0 < (1 - x * x - y * y) + a * a * (x * x + y * y) := by
    nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_pos ha ha]
  have h1 : HasDerivAt (fun t : ℝ => (1 - x * x - t * t) + a * a * (x * x + t * t))
      (-(2 * y) + a * a * (2 * y)) y := by
    have := HasDerivAt.add (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_sub (1 - x * x))
      (HasDerivAt.const_mul (a * a) (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_add (x * x)))
    convert this using 1; ring
  have h2 : HasDerivAt (fun t : ℝ => Lq a x t) ((-(2 * y) + a * a * (2 * y)) / (2 * Lq a x y)) y :=
    h1.sqrt hS.ne'
  refine h2.congr_deriv ?_
  have : Lq a x y ≠ 0 := (Lq_pos ha h).ne'
  field_simp; ring

theorem stretchX_hasDerivAt_x {a x y : ℝ} (ha : 0 < a) (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t : ℝ => stretchX a t y)
      (a / Lq a x y + a * (1 - a * a) * x * x / Lq a x y ^ 3) x := by
  have hne : Lq a x y ≠ 0 := (Lq_pos ha h).ne'
  have := ((hasDerivAt_id' x).const_mul a).div (Lq_hasDerivAt_x ha h) hne
  unfold stretchX
  refine this.congr_deriv ?_
  field_simp; ring

theorem stretchX_hasDerivAt_y {a x y : ℝ} (ha : 0 < a) (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t : ℝ => stretchX a x t)
      (a * (1 - a * a) * x * y / Lq a x y ^ 3) y := by
  have hne : Lq a x y ≠ 0 := (Lq_pos ha h).ne'
  have := (hasDerivAt_const y (a * x)).div (Lq_hasDerivAt_y ha h) hne
  unfold stretchX
  refine this.congr_deriv ?_
  field_simp; ring

theorem stretchY_hasDerivAt_x {a x y : ℝ} (ha : 0 < a) (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t : ℝ => stretchY a t y)
      (a * (1 - a * a) * x * y / Lq a x y ^ 3) x := by
  have hne : Lq a x y ≠ 0 := (Lq_pos ha h).ne'
  have := (hasDerivAt_const x (a * y)).div (Lq_hasDerivAt_x ha h) hne
  unfold stretchY
  refine this.congr_deriv ?_
  field_simp; ring

theorem stretchY_hasDerivAt_y {a x y : ℝ} (ha : 0 < a) (h : 0 < 1 - x * x - y * y) :
    HasDerivAt (fun t : ℝ => stretchY a x t)
      (a / Lq a x y + a * (1 - a * a) * y * y / Lq a x y ^ 3) y := by
  have hne : Lq a x y ≠ 0 := (Lq_pos ha h).ne'
  have := ((hasDerivAt_id' y).const_mul a).div (Lq_hasDerivAt_y ha h) hne
  unfold stretchY
  refine this.congr_deriv ?_
  field_simp; ring

/-- The unstretching map in disk coordinates. -/
noncomputable def stretchMap (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (stretchX a p.1 p.2, stretchY a p.1 p.2)

/-- Its derivative: the matrix of partials. -/
noncomputable def stretchDeriv (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![a / Lq a p.1 p.2 + a * (1 - a * a) * p.1 * p.1 / Lq a p.1 p.2 ^ 3,
       a * (1 - a * a) * p.1 * p.2 / Lq a p.1 p.2 ^ 3;
       a * (1 - a * a) * p.1 * p.2 / Lq a p.1 p.2 ^ 3,
       a / Lq a p.1 p.2 + a * (1 - a * a) * p.2 * p.2 / Lq a p.1 p.2 ^ 3]).toContinuousLinearMap

theorem stretchMap_differentiableAt {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2) :
    DifferentiableAt ℝ (stretchMap a) p := by
  have hS : 0 < (1 - p.1 * p.1 - p.2 * p.2) + a * a * (p.1 * p.1 + p.2 * p.2) := by
    nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2, mul_pos ha ha]
  have hs : DifferentiableAt ℝ (fun q : ℝ × ℝ => Lq a q.1 q.2) p :=
    DifferentiableAt.sqrt (by fun_prop) hS.ne'
  have hne : Lq a p.1 p.2 ≠ 0 := (Lq_pos ha h).ne'
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => a * q.1 / Lq a q.1 q.2) p := by
    simp only [div_eq_mul_inv]
    exact (by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ => a * q.1) p).mul (hs.inv hne)
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => a * q.2 / Lq a q.1 q.2) p := by
    simp only [div_eq_mul_inv]
    exact (by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ => a * q.2) p).mul (hs.inv hne)
  unfold stretchMap stretchX stretchY
  exact h1.prodMk h2

theorem clm_ext_basis {D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ} (h1 : D₁ (1, 0) = D₂ (1, 0))
    (h2 : D₁ (0, 1) = D₂ (0, 1)) : D₁ = D₂ := by
  refine ContinuousLinearMap.ext fun q => ?_
  have e : q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

theorem stretchDeriv_apply (a : ℝ) (p q : ℝ × ℝ) :
    stretchDeriv a p q =
      ((a / Lq a p.1 p.2 + a * (1 - a * a) * p.1 * p.1 / Lq a p.1 p.2 ^ 3) * q.1 +
          a * (1 - a * a) * p.1 * p.2 / Lq a p.1 p.2 ^ 3 * q.2,
        a * (1 - a * a) * p.1 * p.2 / Lq a p.1 p.2 ^ 3 * q.1 +
          (a / Lq a p.1 p.2 + a * (1 - a * a) * p.2 * p.2 / Lq a p.1 p.2 ^ 3) * q.2) := by
  unfold stretchDeriv
  simp [Matrix.toLin_finTwoProd_apply]

/-- **The unstretching map is Fréchet differentiable on the open disk, with the matrix of partials.** -/
theorem hasFDerivAt_stretchMap {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2) :
    HasFDerivAt (stretchMap a) (stretchDeriv a p) p := by
  have hd := stretchMap_differentiableAt ha h
  have hf := hd.hasFDerivAt
  have e : fderiv ℝ (stretchMap a) p = stretchDeriv a p := by
    apply clm_ext_basis
    · have hl : HasDerivAt (fun t : ℝ => stretchMap a (t, p.2))
          (a / Lq a p.1 p.2 + a * (1 - a * a) * p.1 * p.1 / Lq a p.1 p.2 ^ 3,
           a * (1 - a * a) * p.1 * p.2 / Lq a p.1 p.2 ^ 3) p.1 :=
        (stretchX_hasDerivAt_x ha h).prodMk (stretchY_hasDerivAt_x ha h)
      have hg : HasDerivAt (fun t : ℝ => ((t, p.2) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) p.1 :=
        (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hc := hf.comp_hasDerivAt p.1 hg
      rw [stretchDeriv_apply]
      simpa using hc.unique hl
    · have hl : HasDerivAt (fun t : ℝ => stretchMap a (p.1, t))
          (a * (1 - a * a) * p.1 * p.2 / Lq a p.1 p.2 ^ 3,
           a / Lq a p.1 p.2 + a * (1 - a * a) * p.2 * p.2 / Lq a p.1 p.2 ^ 3) p.2 :=
        (stretchX_hasDerivAt_y ha h).prodMk (stretchY_hasDerivAt_y ha h)
      have hg : HasDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
      have hc := hf.comp_hasDerivAt p.2 hg
      rw [stretchDeriv_apply]
      simpa using hc.unique hl
  rw [← e]; exact hf

/-- **The determinant of the derivative is `a² / L⁴`.** -/
theorem det_stretchDeriv {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2) :
    (stretchDeriv a p).det = a * a / (Lq a p.1 p.2) ^ 4 := by
  unfold stretchDeriv
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  have hL := Lq_sq ha h
  have hne : Lq a p.1 p.2 ≠ 0 := (Lq_pos ha h).ne'
  generalize Lq a p.1 p.2 = L at hL hne ⊢
  obtain ⟨x, y⟩ := p
  simp only [] at hL ⊢
  field_simp
  have : (1 - x * x - y * y) = L * L - a * a * (x * x + y * y) := by linarith
  nlinarith [this]

/-- The open unit disk, in the form used for the hemisphere of normals. -/
def Dk : Set (ℝ × ℝ) := {p | 0 < 1 - p.1 * p.1 - p.2 * p.2}

theorem measurableSet_Dk : MeasurableSet Dk :=
  measurableSet_lt measurable_const (by fun_prop)

/-- **The unstretching map is injective on the open disk.** -/
theorem stretch_injOn {a : ℝ} (ha : 0 < a) : Set.InjOn (stretchMap a) Dk := by
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' h
  have hd : 0 < 1 - x * x - y * y := hp
  have hd' : 0 < 1 - x' * x' - y' * y' := hp'
  simp only [stretchMap, stretchX, stretchY, Prod.mk.injEq] at h
  obtain ⟨hx, hy⟩ := h
  have hL := Lq_pos ha hd
  have hL' := Lq_pos ha hd'
  have e := Lq_sq ha hd
  have e' := Lq_sq ha hd'
  have hx' : x * Lq a x' y' = x' * Lq a x y := by
    field_simp at hx; linarith
  have hy' : y * Lq a x' y' = y' * Lq a x y := by
    field_simp at hy; linarith
  have hs : (x * x + y * y) * (Lq a x' y' * Lq a x' y') =
      (x' * x' + y' * y') * (Lq a x y * Lq a x y) := by
    have h1 := congrArg (fun t => t * t) hx'
    have h2 := congrArg (fun t => t * t) hy'
    nlinarith [h1, h2]
  have hss : x * x + y * y = x' * x' + y' * y' := by
    rw [e, e'] at hs
    have h3 : a * a * ((x * x + y * y) - (x' * x' + y' * y')) = 0 := by nlinarith [hs]
    have h4 : a * a ≠ 0 := by positivity
    have := (mul_eq_zero.1 h3).resolve_left h4
    linarith
  have hLL : Lq a x y = Lq a x' y' := by
    unfold Lq; congr 1; nlinarith [hss]
  rw [← hLL] at hx' hy'
  exact Prod.ext (mul_right_cancel₀ hL.ne' hx') (mul_right_cancel₀ hL.ne' hy')

/-- **Change of variables for the unstretching map** on a measurable `T ⊆` the open disk. -/
theorem lchange_stretch {a : ℝ} (ha : 0 < a) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) (hTD : T ⊆ Dk)
    (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in stretchMap a '' T, g q =
      ∫⁻ p in T, ENNReal.ofReal (a * a / Lq a p.1 p.2 ^ 4) * g (stretchMap a p) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (ℝ × ℝ)) hT
    (f := stretchMap a) (f' := stretchDeriv a)
    (fun p hp => (hasFDerivAt_stretchMap ha (hTD hp)).hasFDerivWithinAt)
    ((stretch_injOn ha).mono hTD) g]
  refine setLIntegral_congr_fun hT fun p hp => ?_
  rw [det_stretchDeriv ha (hTD hp), abs_of_pos]
  have := Lq_pos ha (hTD hp)
  positivity

end MtlxSpec.LightBsdf.HalfStretch
