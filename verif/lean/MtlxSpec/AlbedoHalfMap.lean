import MtlxSpec.AlbedoMeasureIdentity
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The half-vector map for the visible-normal albedo
SPEC: MaterialX.PBRSpec.md L319-350

A second parameterisation of `visibleNormalAlbedo`: on `(x, y) ∈ (0,1)²` the slope is
`α tan(πx/2) · (cos φ, sin φ)` with `φ = 2πy - π` (polar coordinates in slope space). The
visible-normal density times the Jacobian is the bounded weight
`π/(μ+λ) · max(0, μ sin(πx) + 2 s α sin²(πx/2) cos φ)`, `s = √(1-μ²)`, `λ = √(α²s² + μ²)`.
-/
namespace MtlxSpec.Certified
open Real MeasureTheory MtlxSpec.Transport
set_option maxHeartbeats 3000000

/-- `T (x, y) = (α tan(πx/2), 2πy - π)`: half-map coordinates to polar slope coordinates. -/
noncomputable def halfMapPolar (alpha : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (alpha * tan (π / 2 * p.1), 2 * π * p.2 - π)

def halfMapDomain : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

theorem halfMapDomain_measurable : MeasurableSet halfMapDomain :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem halfMap_cos_pos {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) : 0 < cos (π / 2 * x) := by
  apply cos_pos_of_mem_Ioo
  constructor <;> nlinarith [pi_pos, hx.1, hx.2]

theorem halfMap_angle_mem {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    π / 2 * x ∈ Set.Ioo (0:ℝ) (π / 2) := by
  constructor <;> nlinarith [pi_pos, hx.1, hx.2]

/-- The derivative of `T`: the diagonal map `diag(α (π/2) / cos²(πx/2), 2π)`. -/
noncomputable def halfMapPolarDeriv (alpha x : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![alpha * (π / 2) / cos (π / 2 * x) ^ 2, 0; 0, 2 * π]).toContinuousLinearMap

theorem halfMapPolarDeriv_det (alpha x : ℝ) :
    (halfMapPolarDeriv alpha x).det = alpha * (π / 2) / cos (π / 2 * x) ^ 2 * (2 * π) := by
  simp [halfMapPolarDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]

theorem halfMapPolar_hasFDerivAt (alpha : ℝ) (p : ℝ × ℝ) (hp : p ∈ halfMapDomain) :
    HasFDerivAt (halfMapPolar alpha) (halfMapPolarDeriv alpha p.1) p := by
  have hc := halfMap_cos_pos hp.1
  have ht : HasDerivAt (fun x : ℝ => alpha * tan (π / 2 * x))
      (alpha * (1 / cos (π / 2 * p.1) ^ 2 * (π / 2))) p.1 := by
    have h1 := (Real.hasDerivAt_tan hc.ne').comp p.1 ((hasDerivAt_id p.1).const_mul (π / 2))
    simpa using h1.const_mul alpha
  have h1 := ht.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h2 := ((hasDerivAt_id p.2).const_mul (2 * π)).sub_const π
  have h2' := h2.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  convert h1.prodMk h2' using 1
  · funext q; simp [halfMapPolar]
  · apply ContinuousLinearMap.ext
    intro q
    simp only [halfMapPolarDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ext <;> simp <;> ring_nf <;> simp

theorem halfMapPolar_injOn (alpha : ℝ) (ha : 0 < alpha) : Set.InjOn (halfMapPolar alpha) halfMapDomain := by
  rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 he
  simp only [halfMapPolar, Prod.mk.injEq] at he
  have hx1 := halfMap_angle_mem h1.1
  have hx2 := halfMap_angle_mem h2.1
  have ht : tan (π / 2 * x1) = tan (π / 2 * x2) := mul_left_cancel₀ ha.ne' he.1
  have hw : π / 2 * x1 = π / 2 * x2 := by
    apply Real.strictMonoOn_tan.injOn _ _ ht
    · exact ⟨by linarith [hx1.1, pi_pos], hx1.2⟩
    · exact ⟨by linarith [hx2.1, pi_pos], hx2.2⟩
  have hp := pi_pos
  simp only [Prod.mk.injEq]
  constructor
  · field_simp at hw; linarith
  · have := he.2
    nlinarith

theorem halfMapPolar_image (alpha : ℝ) (ha : 0 < alpha) :
    halfMapPolar alpha '' halfMapDomain = polarCoord.target := by
  ext ⟨r, θ⟩
  simp only [Set.mem_image, halfMapDomain, Set.mem_prod, Set.mem_Ioo, Prod.exists, halfMapPolar,
    Prod.mk.injEq, polarCoord_target, Set.mem_Ioi]
  constructor
  · rintro ⟨x, y, ⟨⟨hx0, hx1⟩, hy0, hy1⟩, hr, hθ⟩
    subst hr hθ
    have hw := halfMap_angle_mem ⟨hx0, hx1⟩
    refine ⟨mul_pos ha (tan_pos_of_pos_of_lt_pi_div_two hw.1 hw.2), ?_, ?_⟩ <;>
      nlinarith [pi_pos]
  · rintro ⟨hr, hθ0, hθ1⟩
    refine ⟨arctan (r / alpha) / (π / 2), (θ + π) / (2 * π), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · exact div_pos (arctan_pos.mpr (div_pos hr ha)) (by positivity)
    · rw [div_lt_one (by positivity)]; exact arctan_lt_pi_div_two _
    · exact div_pos (by linarith) (by positivity)
    · rw [div_lt_one (by positivity)]; linarith
    · rw [mul_div_cancel₀ _ (by positivity : π / 2 ≠ 0), tan_arctan]; field_simp
    · field_simp; ring

/-! ### The half vector, the weight and the integrand -/

/-- `√(cos²w + α² sin²w)`, the normaliser of the half vector. -/
noncomputable def halfMapNorm (alpha x : ℝ) : ℝ :=
  √(cos (π / 2 * x) ^ 2 + alpha ^ 2 * sin (π / 2 * x) ^ 2)

/-- The microfacet normal of the half map. -/
noncomputable def halfMapHalf (alpha : ℝ) (p : ℝ × ℝ) : Vec :=
  ![alpha * sin (π / 2 * p.1) * cos (2 * π * p.2 - π) / halfMapNorm alpha p.1,
    alpha * sin (π / 2 * p.1) * sin (2 * π * p.2 - π) / halfMapNorm alpha p.1,
    cos (π / 2 * p.1) / halfMapNorm alpha p.1]

/-- The visible-normal density times the Jacobian of the half map. -/
noncomputable def halfMapWeight (mu alpha : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * π / (mu + √((alpha * √(1 - mu ^ 2)) ^ 2 + mu ^ 2)) *
    max 0 (mu * (sin (π / 2 * p.1) * cos (π / 2 * p.1)) +
      √(1 - mu ^ 2) * alpha * (sin (π / 2 * p.1) ^ 2 * cos (2 * π * p.2 - π)))

noncomputable def halfMapIntegrand (mu alpha eta : ℝ) (p : ℝ × ℝ) : ℝ :=
  halfMapWeight mu alpha p * physicalAlbedoHalfResponse mu alpha eta (halfMapHalf alpha p)

theorem halfMapNorm_pos (alpha x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) : 0 < halfMapNorm alpha x := by
  have hc := halfMap_cos_pos hx
  unfold halfMapNorm
  apply Real.sqrt_pos.mpr
  positivity

theorem halfMap_normalized_aux (a c s ct st : ℝ) (hc : 0 < c) (hθ : st ^ 2 + ct ^ 2 = 1) :
    normalizedReal ![a * (s / c) * ct, a * (s / c) * st, 1] =
      ![a * s * ct / √(c ^ 2 + a ^ 2 * s ^ 2), a * s * st / √(c ^ 2 + a ^ 2 * s ^ 2),
        c / √(c ^ 2 + a ^ 2 * s ^ 2)] := by
  have hN : 0 < √(c ^ 2 + a ^ 2 * s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hd : dot (![a * (s / c) * ct, a * (s / c) * st, 1] : Vec) ![a * (s / c) * ct, a * (s / c) * st, 1] =
      (√(c ^ 2 + a ^ 2 * s ^ 2) / c) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    linear_combination a ^ 2 * s ^ 2 * hθ
  have hs : √(dot (![a * (s / c) * ct, a * (s / c) * st, 1] : Vec) ![a * (s / c) * ct, a * (s / c) * st, 1]) =
      √(c ^ 2 + a ^ 2 * s ^ 2) / c := by
    rw [hd, Real.sqrt_sq (by positivity)]
  funext i
  fin_cases i <;> simp only [normalizedReal, hs] <;> simp <;> field_simp

theorem halfMap_slopeHalf (alpha : ℝ) (p : ℝ × ℝ) (hp : p ∈ halfMapDomain) :
    slopeHalf (polarCoord.symm (halfMapPolar alpha p)) = halfMapHalf alpha p := by
  have hc := halfMap_cos_pos hp.1
  have h := halfMap_normalized_aux alpha (cos (π / 2 * p.1)) (sin (π / 2 * p.1))
    (cos (2 * π * p.2 - π)) (sin (2 * π * p.2 - π)) hc (sin_sq_add_cos_sq _)
  unfold slopeHalf halfMapHalf halfMapNorm
  rw [← h, ← tan_eq_sin_div_cos]
  congr 1

theorem halfMap_weight_aux (mu a sv c s ct st : ℝ) (hm : 0 < mu) (ha : 0 < a) (hc : 0 < c) (hs : 0 < s)
    (hw : s ^ 2 + c ^ 2 = 1) (hθ : st ^ 2 + ct ^ 2 = 1) :
    |a * (π / 2) / c ^ 2 * (2 * π)| * (a * (s / c)) *
      MtlxSpec.anisotropicVisibleDensity a a sv 0 mu (a * (s / c) * ct, a * (s / c) * st) =
    2 * π / (mu + √((a * sv) ^ 2 + mu ^ 2)) * max 0 (mu * (s * c) + sv * a * (s ^ 2 * ct)) := by
  have hL : 0 < mu + √((a * sv) ^ 2 + mu ^ 2) := by positivity
  have hp := pi_pos
  have hone : 1 + (a * (s / c) * ct / a) ^ 2 + (a * (s / c) * st / a) ^ 2 = 1 / c ^ 2 := by
    field_simp
    linear_combination s ^ 2 * hθ + hw
  have hmax : max 0 (mu * (s * c) + sv * a * (s ^ 2 * ct)) =
      s * c * max 0 (mu + sv * (a * (s / c) * ct) + 0 * (a * (s / c) * st)) := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    congr 1
    field_simp
    ring
  unfold MtlxSpec.anisotropicVisibleDensity MtlxSpec.ggxSlopeAnisotropic MtlxSpec.anisotropicVisibleArea
  rw [hone, hmax, abs_of_pos (by positivity), show (a * 0) ^ 2 = 0 by ring, add_zero]
  field_simp

theorem halfMap_sin_pos {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) : 0 < sin (π / 2 * x) := by
  have hw := halfMap_angle_mem hx
  exact sin_pos_of_pos_of_lt_pi hw.1 (by linarith [pi_pos, hw.2])

theorem halfMap_density (mu alpha : ℝ) (hm : 0 < mu) (ha : 0 < alpha) (p : ℝ × ℝ) (hp : p ∈ halfMapDomain) :
    |(halfMapPolarDeriv alpha p.1).det| * (halfMapPolar alpha p).1 *
      MtlxSpec.anisotropicVisibleDensity alpha alpha (albedoView mu 0) (albedoView mu 1) (albedoView mu 2)
        (polarCoord.symm (halfMapPolar alpha p)) = halfMapWeight mu alpha p := by
  have h := halfMap_weight_aux mu alpha (√(1 - mu ^ 2)) (cos (π / 2 * p.1)) (sin (π / 2 * p.1))
    (cos (2 * π * p.2 - π)) (sin (2 * π * p.2 - π)) hm ha (halfMap_cos_pos hp.1) (halfMap_sin_pos hp.1)
    (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq _)
  rw [halfMapPolarDeriv_det]
  unfold halfMapWeight
  rw [← h]
  simp [halfMapPolar, polarCoord, albedoView, tan_eq_sin_div_cos, mul_comm, mul_left_comm, mul_assoc]

theorem anisotropicVisibleDensity_measurable (ax ay vx vy c : ℝ) :
    Measurable (MtlxSpec.anisotropicVisibleDensity ax ay vx vy c) := by
  unfold MtlxSpec.anisotropicVisibleDensity MtlxSpec.ggxSlopeAnisotropic
  fun_prop

/-- The visible-normal albedo as an integral over the half map's open unit square. -/
theorem visibleNormalAlbedo_eq_halfMap_set (mu alpha eta : ℝ) (hm : 0 < mu) (ha : 0 < alpha) :
    visibleNormalAlbedo mu alpha eta = ∫ p in halfMapDomain, halfMapIntegrand mu alpha eta p := by
  have hρ := (anisotropicVisibleDensity_measurable alpha alpha (albedoView mu 0) (albedoView mu 1)
    (albedoView mu 2)).real_toNNReal
  have hv : 0 < albedoView mu 2 := by simpa [albedoView] using hm
  unfold visibleNormalAlbedo
  rw [integral_map slopeHalf_measurable.aemeasurable
    (physicalAlbedoHalfResponse_measurable mu alpha eta).aestronglyMeasurable]
  unfold MtlxSpec.anisotropicVisibleMeasure
  change ∫ q, physicalAlbedoHalfResponse mu alpha eta (slopeHalf q) ∂(volume.withDensity fun q =>
    ((MtlxSpec.anisotropicVisibleDensity alpha alpha (albedoView mu 0) (albedoView mu 1)
      (albedoView mu 2) q).toNNReal : ENNReal)) = _
  rw [integral_withDensity_eq_integral_smul hρ, ← integral_comp_polarCoord_symm,
    ← halfMapPolar_image alpha ha,
    integral_image_eq_integral_abs_det_fderiv_smul volume halfMapDomain_measurable
      (fun p hp => (halfMapPolar_hasFDerivAt alpha p hp).hasFDerivWithinAt) (halfMapPolar_injOn alpha ha)]
  apply setIntegral_congr_fun halfMapDomain_measurable
  intro p hp
  have hd := MtlxSpec.anisotropicVisibleDensity_nonneg alpha alpha (albedoView mu 0) (albedoView mu 1)
    (albedoView mu 2) ha ha hv (polarCoord.symm (halfMapPolar alpha p))
  simp only [smul_eq_mul, NNReal.smul_def, Real.coe_toNNReal _ hd]
  rw [halfMap_slopeHalf alpha p hp, halfMapIntegrand, ← halfMap_density mu alpha hm ha p hp]
  ring

/-- The response lies in `[0,1]` for every facing half vector. -/
theorem physicalAlbedoHalfResponse_unit (mu alpha eta : ℝ) (h : Vec) (hm : 0 < mu) (he : 0 ≤ eta)
    (hc : 0 ≤ dot (albedoView mu) h) :
    0 ≤ physicalAlbedoHalfResponse mu alpha eta h ∧ physicalAlbedoHalfResponse mu alpha eta h ≤ 1 := by
  let env := albedoHalfEnv mu alpha eta h
  have hh : albedoStageHalf env = h := by
    funext k
    fin_cases k <;> rfl
  have hc' : 0 ≤ albedoPhysicalScalars env 3 := by
    change 0 ≤ dot (albedoView mu) (albedoStageHalf env)
    rwa [hh]
  have hb := anisotropicPowerExpr_real_budget (albedoPhysicalScalars env) he hc' hm
  rw [physicalAlbedoHalfResponse_expr, albedoPreparedJointExpr_real]
  change 0 ≤ preparedPhysicalAlbedoResponse (albedoPhysicalScalars env) ∧
    preparedPhysicalAlbedoResponse (albedoPhysicalScalars env) ≤ 1
  simpa only [← preparedPhysicalAlbedoResponse_expr, anisotropicJointResponseExpr, Expr.real]
    using And.intro (add_nonneg hb.1 hb.2.1) hb.2.2

/-- A bound of the half-map weight that does not depend on the point. -/
noncomputable def halfMapWeightBound (mu alpha : ℝ) : ℝ := 2 * π / mu * (mu + alpha)

theorem halfMapIntegrand_bounds (mu alpha eta x y : ℝ) (hm : 0 < mu) (ha : 0 < alpha) (he : 0 ≤ eta)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ halfMapIntegrand mu alpha eta (x, y) ∧
      halfMapIntegrand mu alpha eta (x, y) ≤ halfMapWeightBound mu alpha := by
  have hp := pi_pos
  have hw0 : 0 ≤ π / 2 * x := by nlinarith [hx.1]
  have hw1 : π / 2 * x ≤ π / 2 := by nlinarith [hx.2]
  have hsw : 0 ≤ sin (π / 2 * x) := sin_nonneg_of_nonneg_of_le_pi hw0 (by linarith)
  have hcw : 0 ≤ cos (π / 2 * x) := cos_nonneg_of_mem_Icc ⟨by linarith, hw1⟩
  have hsv0 : 0 ≤ √(1 - mu ^ 2) := Real.sqrt_nonneg _
  have hsv1 : √(1 - mu ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hs1 := sin_le_one (π / 2 * x)
  have hc1 := cos_le_one (π / 2 * x)
  have hct := abs_cos_le_one (2 * π * y - π)
  set sw := sin (π / 2 * x)
  set cw := cos (π / 2 * x)
  set ct := cos (2 * π * y - π)
  set X := mu * (sw * cw) + √(1 - mu ^ 2) * alpha * (sw ^ 2 * ct) with hX
  have hL : mu ≤ mu + √((alpha * √(1 - mu ^ 2)) ^ 2 + mu ^ 2) := by
    linarith [Real.sqrt_nonneg ((alpha * √(1 - mu ^ 2)) ^ 2 + mu ^ 2)]
  have hk0 : 0 ≤ 2 * π / (mu + √((alpha * √(1 - mu ^ 2)) ^ 2 + mu ^ 2)) := by positivity
  have hk1 : 2 * π / (mu + √((alpha * √(1 - mu ^ 2)) ^ 2 + mu ^ 2)) ≤ 2 * π / mu :=
    div_le_div_of_nonneg_left (by positivity) hm hL
  have hXle : X ≤ mu + alpha := by
    have h1 : sw * cw ≤ 1 := by nlinarith
    have h2 : sw ^ 2 * ct ≤ 1 := by
      have := neg_abs_le ct; have := le_abs_self ct; nlinarith [sq_nonneg sw]
    have h3 : √(1 - mu ^ 2) * alpha * (sw ^ 2 * ct) ≤ alpha := by
      have h4 : √(1 - mu ^ 2) * (sw ^ 2 * ct) ≤ 1 := by
        rcases le_total 0 (sw ^ 2 * ct) with h | h
        · nlinarith
        · nlinarith
      nlinarith
    nlinarith
  have hWle : halfMapWeight mu alpha (x, y) ≤ halfMapWeightBound mu alpha := by
    unfold halfMapWeight halfMapWeightBound
    have hm' : max 0 X ≤ mu + alpha := max_le (by linarith) hXle
    calc _ ≤ 2 * π / mu * max 0 X := mul_le_mul_of_nonneg_right hk1 (le_max_left _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)
  have hW0 : 0 ≤ halfMapWeight mu alpha (x, y) := by
    unfold halfMapWeight; exact mul_nonneg hk0 (le_max_left _ _)
  unfold halfMapIntegrand
  rcases (le_max_left 0 X).lt_or_eq with hpos | hzero
  · have hXp : 0 < X := by
      rcases max_cases 0 X with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hface : 0 ≤ mu * cw + √(1 - mu ^ 2) * alpha * sw * ct := by
      by_contra hn
      push_neg at hn
      have : X = sw * (mu * cw + √(1 - mu ^ 2) * alpha * sw * ct) := by rw [hX]; ring
      nlinarith
    have hdot : 0 ≤ dot (albedoView mu) (halfMapHalf alpha (x, y)) := by
      simp only [dot, albedoView, halfMapHalf, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hN := Real.sqrt_nonneg (cos (π / 2 * x) ^ 2 + alpha ^ 2 * sin (π / 2 * x) ^ 2)
      unfold halfMapNorm
      rw [show √(1 - mu ^ 2) * (alpha * sw * ct / √(cw ^ 2 + alpha ^ 2 * sw ^ 2)) +
          0 * (alpha * sw * sin (2 * π * y - π) / √(cw ^ 2 + alpha ^ 2 * sw ^ 2)) +
          mu * (cw / √(cw ^ 2 + alpha ^ 2 * sw ^ 2)) =
          (mu * cw + √(1 - mu ^ 2) * alpha * sw * ct) / √(cw ^ 2 + alpha ^ 2 * sw ^ 2) by ring]
      exact div_nonneg hface (Real.sqrt_nonneg _)
    have hr := physicalAlbedoHalfResponse_unit mu alpha eta _ hm he hdot
    exact ⟨mul_nonneg hW0 hr.1, (mul_le_of_le_one_right hW0 hr.2).trans hWle⟩
  · have : halfMapWeight mu alpha (x, y) = 0 := by unfold halfMapWeight; rw [← hzero, mul_zero]
    rw [this, zero_mul]
    exact ⟨le_rfl, by unfold halfMapWeightBound; positivity⟩

theorem halfMapHalf_measurable (alpha : ℝ) : Measurable (halfMapHalf alpha) := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i <;> simp only [halfMapHalf, halfMapNorm] <;> fun_prop

theorem halfMapIntegrand_measurable (mu alpha eta : ℝ) : Measurable (halfMapIntegrand mu alpha eta) := by
  unfold halfMapIntegrand
  apply Measurable.mul
  · unfold halfMapWeight; fun_prop
  · exact (physicalAlbedoHalfResponse_measurable mu alpha eta).comp (halfMapHalf_measurable alpha)

/-- The half-map identity in the iterated-integral form the partition certificates bound. -/
theorem visibleNormalAlbedo_eq_halfMap (mu alpha eta : ℝ) (hm : 0 < mu) (ha : 0 < alpha) (he : 0 ≤ eta) :
    visibleNormalAlbedo mu alpha eta =
      uvRectangleIntegral (fun x y => halfMapIntegrand mu alpha eta (x, y)) 0 1 0 1 := by
  rw [visibleNormalAlbedo_eq_halfMap_set mu alpha eta hm ha]
  have hfin : (volume : Measure (ℝ × ℝ)) halfMapDomain ≠ ⊤ := by
    change ((volume : Measure ℝ).prod volume) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) ≠ ⊤
    simp [Measure.prod_prod, Real.volume_Ioo]
  have hint : IntegrableOn (halfMapIntegrand mu alpha eta) halfMapDomain := by
    haveI : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict halfMapDomain) :=
      isFiniteMeasure_restrict.mpr hfin
    apply (integrable_const (halfMapWeightBound mu alpha)).mono'
      (halfMapIntegrand_measurable mu alpha eta).aestronglyMeasurable
    filter_upwards [ae_restrict_mem halfMapDomain_measurable] with p hp
    have hb := halfMapIntegrand_bounds mu alpha eta p.1 p.2 hm ha he ⟨hp.1.1.le, hp.1.2.le⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  unfold IntegrableOn halfMapDomain at hint
  unfold halfMapDomain
  change ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, halfMapIntegrand mu alpha eta p ∂((volume : Measure ℝ).prod volume) = _
  change Integrable _ (((volume : Measure ℝ).prod volume).restrict _) at hint
  rw [← Measure.prod_restrict] at hint ⊢
  rw [integral_prod _ hint]
  simp only [uvRectangleIntegral, intervalIntegral.integral_of_le (zero_le_one' ℝ),
    integral_Ioc_eq_integral_Ioo]
