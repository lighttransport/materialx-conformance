import MtlxSpec.Extension.LightBsdfWaveVisible

/-!
EXT-SUPPORT: EXT-006 — diffraction lobes of a brushed surface (LightRT wave_lobes.h, `*2`).

Two correlation lengths stretch a lobe to `n a b / (π (1 + (a x)² + (b y)²)^(n+1))`. It has unit
mass (`brushed_mass`). Its mass above the horizon has no closed form, so the budgets divide by an
upper bound: the least of a round lobe's mass around the shrunken offset (`brushed_circle`) and the
masses of strips that contain the unit disc (`brushed_strip`, for the two axes and the direction of
view). `brushed_lobes_energy` needs no more than an upper bound to keep the energy.
-/
namespace MtlxSpec.LightBsdfWave

open MeasureTheory Set Filter Topology
set_option autoImplicit false

/-- SPEC: LightRT wave_lobes.h lbs_wl_density2 — lobe with widths `1/a` and `1/b`. -/
noncomputable def brushedDensity (n : ℕ) (a b : ℝ) (q : ℝ × ℝ) : ℝ :=
  n * a * b / (Real.pi * (1 + (a * q.1)^2 + (b * q.2)^2)^(n+1))

/-- SPEC: LightRT wave_lobes.h lbs_wl_half — mass of the unit lobe between `0` and `x` along any axis. -/
noncomputable def halfMass (n : ℕ) (x : ℝ) : ℝ :=
  let u := x / Real.sqrt (1 + x^2)
  if n = 4 then 35/32 * (u - u^3 + 3/5 * u^5 - u^7 / 7) else u / 2

theorem brushedDensity_nonneg (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (q : ℝ × ℝ) :
    0 ≤ brushedDensity n a b q := by unfold brushedDensity; positivity

/-- With one length it is the round lobe. -/
theorem brushedDensity_round (n : ℕ) (a : ℝ) (q : ℝ × ℝ) :
    brushedDensity n a a q = lobeDensity n a q := by
  unfold brushedDensity lobeDensity; congr 1 <;> ring

/-! ### A linear change of variables in the plane -/

/-- The map with rows `(a, b)` and `(c, d)`. -/
noncomputable def planeMap (a b c d : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![a, b; c, d])

theorem planeMap_apply (a b c d : ℝ) (x : ℝ × ℝ) :
    planeMap a b c d x = (a * x.1 + b * x.2, c * x.1 + d * x.2) := by
  simp [planeMap, Matrix.toLin_finTwoProd_apply]

theorem integral_planeMap (a b c d : ℝ) (h : a * d - b * c ≠ 0) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (g : ℝ × ℝ → ℝ) :
    ∫ q in S, g q = ∫ x in planeMap a b c d ⁻¹' S, |a * d - b * c| * g (planeMap a b c d x) := by
  have inj : Function.Injective (planeMap a b c d) := by
    intro x y e
    simp only [planeMap_apply, Prod.mk.injEq] at e
    have h1 : (a * d - b * c) * (x.1 - y.1) = 0 := by linear_combination d * e.1 - b * e.2
    have h2 : (a * d - b * c) * (x.2 - y.2) = 0 := by linear_combination a * e.2 - c * e.1
    exact Prod.ext (by have := (mul_eq_zero.1 h1).resolve_left h; linarith)
      (by have := (mul_eq_zero.1 h2).resolve_left h; linarith)
  have onto : planeMap a b c d '' (planeMap a b c d ⁻¹' S) = S := by
    refine image_preimage_eq _ fun q => ⟨((d * q.1 - b * q.2) / (a * d - b * c),
      (a * q.2 - c * q.1) / (a * d - b * c)), ?_⟩
    rw [planeMap_apply]
    ext <;> simp only <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring
  have det : (planeMap a b c d).det = a * d - b * c := by
    simp [planeMap, ContinuousLinearMap.det, LinearMap.det_toLin, Matrix.det_fin_two]
  have := integral_image_eq_integral_abs_det_fderiv_smul volume
    ((planeMap a b c d).continuous.measurable hS)
    (fun x _ => (planeMap a b c d).hasFDerivAt.hasFDerivWithinAt) inj.injOn g
  rw [onto, det] at this
  simpa using this

/-! ### The unit lobe along an axis -/

theorem unit_integrable (n : ℕ) : Integrable (lobeDensity n 1) := by
  have h1 : Integrable (lobeDensity 1 1) := by
    rw [show lobeDensity 1 1 = kcDensity 1 from funext (lobeDensity_one 1)]
    exact kcDensity_integrable 1 one_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show lobeDensity 0 1 = 0 from funext fun q => by simp [lobeDensity]]
    exact integrable_zero _ _ _
  refine (h1.const_mul n).mono' (lobeDensity_continuous n 1).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (lobeDensity_nonneg _ _ _)]
  unfold lobeDensity
  have hK : 1 ≤ 1 + (1:ℝ)^2 * (q.1^2 + q.2^2) := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  rw [← mul_div_assoc]
  have := pow_le_pow_right₀ hK (show 1 + 1 ≤ n + 1 by omega)
  have hpi := Real.pi_pos
  simp only [Nat.cast_one]
  gcongr
  norm_num

private theorem tendsto_ratio (l : Filter ℝ) (hl : Tendsto (fun t : ℝ => |t|) l atTop) (k : ℕ) :
    Tendsto (fun t : ℝ => t / (1 + t^2)^(k+1)) l (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t => |t|⁻¹) ?_ (tendsto_inv_atTop_zero.comp hl)
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with t ht
  have h1 : (1:ℝ) ≤ 1 + t^2 := by nlinarith [sq_nonneg t]
  have h2 : 1 + t^2 ≤ (1 + t^2)^(k+1) := le_self_pow₀ h1 (by omega)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < (1 + t^2)^(k+1)),
    div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ht]
  nlinarith [sq_abs t]

private theorem integrable_pow (n : ℕ) : Integrable fun t : ℝ => 1 / (1 + t^2)^(n+1) := by
  have c : Continuous fun t : ℝ => 1 / (1 + t^2)^(n+1) :=
    continuous_const.div (by fun_prop) fun t => by positivity
  refine integrable_inv_one_add_sq.mono' c.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h1 : (1:ℝ) ≤ 1 + t^2 := by nlinarith [sq_nonneg t]
  rw [Real.norm_of_nonneg (by positivity), one_div]
  exact inv_anti₀ (by positivity) (le_self_pow₀ h1 (by omega))

private theorem ratio_deriv (k : ℕ) (t : ℝ) : HasDerivAt (fun t : ℝ => t / (1 + t^2)^(k+1))
    ((1 + t^2 - 2 * (k+1) * t^2) / (1 + t^2)^(k+2)) t := by
  have w : HasDerivAt (fun t : ℝ => 1 + t^2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hp : (1 + t^2)^(k+1) ≠ 0 := by positivity
  refine ((hasDerivAt_id' t).fun_div (w.fun_pow (k+1)) hp).congr_deriv ?_
  have hK : 1 + t^2 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem integral_pow_two : ∫ t : ℝ, 1 / (1 + t^2)^2 = Real.pi / 2 := by
  have d (t : ℝ) : HasDerivAt (fun t => Real.arctan t / 2 + t / (1 + t^2)^(0+1) / 2)
      (1 / (1 + t^2)^2) t := by
    refine (((Real.hasDerivAt_arctan t).div_const 2).add ((ratio_deriv 0 t).div_const 2)).congr_deriv ?_
    push_cast; field_simp; ring
  have lim (l : Filter ℝ) (c : ℝ) (h : Tendsto (fun t : ℝ => |t|) l atTop)
      (ha : Tendsto Real.arctan l (𝓝 c)) :
      Tendsto (fun t => Real.arctan t / 2 + t / (1 + t^2)^(0+1) / 2) l (𝓝 (c / 2)) := by
    simpa using (ha.div_const 2).add ((tendsto_ratio l h 0).div_const 2)
  rw [integral_of_hasDerivAt_of_tendsto d (integrable_pow 1)
    (lim atBot _ tendsto_abs_atBot_atTop (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds))
    (lim atTop _ tendsto_abs_atTop_atTop (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds))]
  ring

private noncomputable def five (t : ℝ) : ℝ :=
  35/128 * Real.arctan t + 35/128 * (t / (1 + t^2)^(0+1)) + 35/192 * (t / (1 + t^2)^(1+1))
    + 7/48 * (t / (1 + t^2)^(2+1)) + 1/8 * (t / (1 + t^2)^(3+1))

private theorem five_algebra (K s : ℝ) (hK : K ≠ 0) (h : s = K - 1) :
    35/128 * (1 / K) + 35/128 * ((K - 2 * s) / K^2) + 35/192 * ((K - 4 * s) / K^3)
      + 7/48 * ((K - 6 * s) / K^4) + 1/8 * ((K - 8 * s) / K^5) = 1 / K^5 := by
  subst h; field_simp; ring

private theorem five_deriv (t : ℝ) : HasDerivAt five (1 / (1 + t^2)^5) t := by
  have h0 := (Real.hasDerivAt_arctan t).const_mul (35/128)
  have h1 := (ratio_deriv 0 t).const_mul (35/128)
  have h2 := (ratio_deriv 1 t).const_mul (35/192)
  have h3 := (ratio_deriv 2 t).const_mul (7/48)
  have h4 := (ratio_deriv 3 t).const_mul (1/8)
  have h := (((h0.fun_add h1).fun_add h2).fun_add h3).fun_add h4
  rw [← five_algebra (1 + t^2) (t^2) (by positivity) (by ring)]
  refine HasDerivAt.congr_deriv (f := five) h ?_
  norm_num

private theorem five_lim (l : Filter ℝ) (c : ℝ) (h : Tendsto (fun t : ℝ => |t|) l atTop)
    (ha : Tendsto Real.arctan l (𝓝 c)) : Tendsto five l (𝓝 (35/128 * c)) := by
  have r0 := (tendsto_ratio l h 0).const_mul (35/128)
  have r1 := (tendsto_ratio l h 1).const_mul (35/192)
  have r2 := (tendsto_ratio l h 2).const_mul (7/48)
  have r3 := (tendsto_ratio l h 3).const_mul (1/8)
  have s := (((((ha.const_mul (35/128)).add r0).add r1).add r2).add r3)
  simp only [mul_zero, add_zero] at s
  exact s

theorem integral_pow_five : ∫ t : ℝ, 1 / (1 + t^2)^5 = 35 * Real.pi / 128 := by
  rw [integral_of_hasDerivAt_of_tendsto five_deriv (integrable_pow 4)
    (five_lim atBot _ tendsto_abs_atBot_atTop (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds))
    (five_lim atTop _ tendsto_abs_atTop_atTop (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds))]
  ring

/-- Density of the unit lobe along an axis. -/
noncomputable def axisDensity (n : ℕ) (x : ℝ) : ℝ :=
  if n = 4 then 35 / (32 * Real.sqrt (1 + x^2)^9) else 1 / (2 * Real.sqrt (1 + x^2)^3)

theorem axis_marginal (n : ℕ) (hn : n = 1 ∨ n = 4) (x : ℝ) :
    ∫ y, lobeDensity n 1 (x, y) = axisDensity n x := by
  set r := Real.sqrt (1 + x^2) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : r^2 = 1 + x^2 := Real.sq_sqrt (by positivity)
  have e (t : ℝ) : lobeDensity n 1 (x, r * t)
      = n / (Real.pi * r^(2*(n+1))) * (1 / (1 + t^2)^(n+1)) := by
    have : 1 + (1:ℝ)^2 * (x^2 + (r * t)^2) = r^2 * (1 + t^2) := by rw [mul_pow]; linear_combination -r2
    simp only [lobeDensity]
    rw [this, mul_pow (r^2), ← pow_mul]
    field_simp
  have s := Measure.integral_comp_mul_left (fun y => lobeDensity n 1 (x, y)) r
  rw [abs_of_pos (inv_pos.2 r0), smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ r0.ne'] at s
  rw [s]
  simp only [e]
  rw [integral_const_mul]
  have hpi := Real.pi_ne_zero
  rcases hn with rfl | rfl
  · rw [integral_pow_two]; simp only [axisDensity, ← hr]; norm_num; field_simp
  · rw [integral_pow_five]; simp only [axisDensity, ← hr]; norm_num; field_simp; norm_num

theorem halfMass_hasDerivAt (n : ℕ) (x : ℝ) : HasDerivAt (halfMass n) (axisDensity n x) x := by
  set r := Real.sqrt (1 + x^2) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : r^2 = 1 + x^2 := Real.sq_sqrt (by positivity)
  have w : HasDerivAt (fun x : ℝ => 1 + x^2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have u : HasDerivAt (fun x : ℝ => x / Real.sqrt (1 + x^2)) (1 / r^3) x := by
    refine ((hasDerivAt_id x).div (w.sqrt (by positivity)) r0.ne').congr_deriv ?_
    simp only [id, ← hr]; field_simp; linear_combination r2
  have v : 1 - (x / r)^2 = 1 / r^2 := by field_simp; linear_combination r2
  by_cases h : n = 4
  · subst h
    have := (((u.fun_sub (u.fun_pow 3)).fun_add ((u.fun_pow 5).const_mul (3/5))).fun_sub
      ((u.fun_pow 7).div_const 7)).const_mul (35/32)
    rw [show halfMass 4 = fun x => 35/32 * (x / Real.sqrt (1 + x^2) - (x / Real.sqrt (1 + x^2))^3
      + 3/5 * (x / Real.sqrt (1 + x^2))^5 - (x / Real.sqrt (1 + x^2))^7 / 7) from
      funext fun x => by simp only [halfMass, ite_true]]
    simp only [axisDensity, ite_true]
    refine this.congr_deriv ?_
    simp only [← hr]
    have c : 35/32 * (1 / r^3 * (1 - (x/r)^2)^3) = 35 / (32 * r^9) := by rw [v]; field_simp
    rw [← c]; push_cast; ring
  · rw [show halfMass n = fun x => x / Real.sqrt (1 + x^2) / 2 from
      funext fun x => by simp [halfMass, h]]
    simp only [axisDensity, h, ite_false]
    refine (u.div_const 2).congr_deriv ?_
    simp only [← hr]; field_simp

theorem axisDensity_continuous (n : ℕ) : Continuous (axisDensity n) := by
  have h (x : ℝ) : Real.sqrt (1 + x^2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  unfold axisDensity
  split_ifs <;> refine continuous_const.div (by fun_prop) fun x => ?_ <;>
    have := h x <;> positivity

/-- Mass of the unit lobe in the strip `l ≤ x ≤ u`. -/
theorem unit_strip (n : ℕ) (hn : n = 1 ∨ n = 4) (l u : ℝ) (h : l ≤ u) :
    ∫ q in Icc l u ×ˢ (univ : Set ℝ), lobeDensity n 1 q = halfMass n u - halfMass n l := by
  rw [Measure.volume_eq_prod, setIntegral_prod _ (unit_integrable n).integrableOn]
  simp only [setIntegral_univ, axis_marginal n hn]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => halfMass_hasDerivAt n x)
    ((axisDensity_continuous n).intervalIntegrable _ _)

/-! ### The stretched lobe -/

private theorem pull (n : ℕ) (a b c s : ℝ) (ha : 0 < a) (hb : 0 < b) (h : c^2 + s^2 = 1)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    ∫ q in S, brushedDensity n a b q
      = ∫ x in planeMap (c/a) (-s/a) (s/b) (c/b) ⁻¹' S, lobeDensity n 1 x := by
  have det : c/a * (c/b) - -s/a * (s/b) = 1 / (a * b) := by field_simp; linear_combination h
  rw [integral_planeMap (c/a) (-s/a) (s/b) (c/b) (by rw [det]; positivity) S hS]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [det, planeMap_apply]
  rw [abs_of_pos (by positivity)]
  unfold brushedDensity lobeDensity
  have : 1 + (a * (c/a * x.1 + -s/a * x.2))^2 + (b * (s/b * x.1 + c/b * x.2))^2
      = 1 + 1^2 * (x.1^2 + x.2^2) := by
    field_simp; linear_combination (x.1^2 + x.2^2) * h
  rw [this]; field_simp

/-- **Unit mass**: what the sampler draws from is a density. -/
theorem brushed_mass (n : ℕ) (hn : n = 1 ∨ n = 4) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ q, brushedDensity n a b q = 1 := by
  have e := pull n a b 1 0 ha hb (by norm_num) univ MeasurableSet.univ
  rw [preimage_univ, setIntegral_univ, setIntegral_univ] at e
  rw [e, Measure.volume_eq_prod, integral_prod _ (unit_integrable n)]
  simp only [axis_marginal n hn]
  have hi : Integrable (axisDensity n) := by
    have := (unit_integrable n).integral_prod_left
    simpa only [axis_marginal n hn] using this
  have root (x : ℝ) : x / Real.sqrt (1 + x^2) = Real.sin (Real.arctan x) := (Real.sin_arctan x).symm
  have lim (l : Filter ℝ) (t v : ℝ) (h : Tendsto Real.arctan l (𝓝 t)) (hv : Real.sin t = v) :
      Tendsto (halfMass n) l
        (𝓝 (if n = 4 then 35/32 * (v - v^3 + 3/5 * v^5 - v^7 / 7) else v / 2)) := by
    have s : Tendsto (fun x => Real.sin (Real.arctan x)) l (𝓝 v) :=
      hv ▸ (Real.continuous_sin.tendsto t).comp h
    unfold halfMass
    simp only [root]
    split_ifs
    · exact ((((s.sub (s.pow 3)).add ((s.pow 5).const_mul _)).sub ((s.pow 7).div_const _))).const_mul _
    · exact s.div_const 2
  rw [integral_of_hasDerivAt_of_tendsto (halfMass_hasDerivAt n) hi
    (lim atBot _ (-1) (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds) (by simp))
    (lim atTop _ 1 (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds) (by simp))]
  rcases hn with rfl | rfl <;> norm_num

theorem brushed_integrableOn (n : ℕ) (a b : ℝ) (v : ℝ × ℝ) :
    IntegrableOn (brushedDensity n a b) (visible v) := by
  have hc : IsCompact (visible v) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := v) (r := 1)).subset fun q hq => ?_
    have h : (q.1 - v.1)^2 + (q.2 - v.2)^2 ≤ 1 := hq
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le_one_iff_mul_self_le_one.2 (by simp only [Prod.fst_sub]; nlinarith [sq_nonneg (q.2 - v.2)]))
      (abs_le_one_iff_mul_self_le_one.2 (by simp only [Prod.snd_sub]; nlinarith [sq_nonneg (q.1 - v.1)]))
  have hd : Continuous (brushedDensity n a b) := by
    unfold brushedDensity
    refine continuous_const.div (by fun_prop) fun q => ?_
    positivity
  exact hd.continuousOn.integrableOn_compact hc

/-- **Strip bound.** For a unit vector `e`, the directions above the horizon lie in the strip
`|⟨e, q - v⟩| ≤ 1`, and the lobe's mass there is elementary, with the width `k` of the lobe
along `e`: `1/k² = (e₁/a)² + (e₂/b)²`. -/
theorem brushed_strip (n : ℕ) (hn : n = 1 ∨ n = 4) (a b k : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (e v : ℝ × ℝ) (he : e.1^2 + e.2^2 = 1)
    (hw : k^2 * ((e.1/a)^2 + (e.2/b)^2) = 1) :
    ∫ q in visible v, brushedDensity n a b q ≤
      halfMass n (k * (e.1 * v.1 + e.2 * v.2 + 1)) - halfMass n (k * (e.1 * v.1 + e.2 * v.2 - 1)) := by
  set t := e.1 * v.1 + e.2 * v.2
  rw [pull n a b (k * (e.1/a)) (k * (e.2/b)) ha hb (by linear_combination hw) _ (measurableSet_visible v),
    ← unit_strip n hn _ _ (mul_le_mul_of_nonneg_left (by linarith : t - 1 ≤ t + 1) hk.le)]
  refine setIntegral_mono_set (unit_integrable n).integrableOn
    (Eventually.of_forall fun q => lobeDensity_nonneg _ _ _) (Eventually.of_forall fun x hx => ?_)
  have hx' : planeMap (k*(e.1/a)/a) (-(k*(e.2/b))/a) (k*(e.2/b)/b) (k*(e.1/a)/b) x ∈ visible v := hx
  rw [planeMap_apply] at hx'
  set q1 := k*(e.1/a)/a * x.1 + -(k*(e.2/b))/a * x.2 with h1
  set q2 := k*(e.2/b)/b * x.1 + k*(e.1/a)/b * x.2 with h2
  have hv : (q1 - v.1)^2 + (q2 - v.2)^2 ≤ 1 := hx'
  have proj : k * (e.1 * q1 + e.2 * q2) = x.1 := by
    rw [h1, h2]
    linear_combination x.1 * hw
  have cs : (e.1 * (q1 - v.1) + e.2 * (q2 - v.2))^2 ≤ 1 := by
    nlinarith [sq_nonneg (e.1 * (q2 - v.2) - e.2 * (q1 - v.1))]
  have ab := abs_le_of_sq_le_sq' (cs.trans_eq (one_pow 2).symm) zero_le_one
  show x ∈ Icc (k * (t - 1)) (k * (t + 1)) ×ˢ (univ : Set ℝ)
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> rw [← proj] <;> refine mul_le_mul_of_nonneg_left ?_ hk.le
  · change e.1 * v.1 + e.2 * v.2 - 1 ≤ _; linarith [ab.1]
  · change _ ≤ e.1 * v.1 + e.2 * v.2 + 1; linarith [ab.2]

/-- **Circle bound.** Shrinking the plane along the shorter axis makes the lobe round and keeps
the visible offsets in a unit disc. -/
theorem brushed_circle (n : ℕ) (hn : n = 1 ∨ n = 4) (a b s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (has : a ≤ s) (hbs : b ≤ s) (v : ℝ × ℝ) :
    ∫ q in visible v, brushedDensity n a b q ≤
      visibleMass n (1 - ((a/s * v.1)^2 + (b/s * v.2)^2)) (1 / s^2) := by
  have hs : 0 < s := ha.trans_le has
  have det : s/a * (s/b) - 0 * 0 = s^2 / (a * b) := by field_simp; ring
  rw [integral_planeMap (s/a) 0 0 (s/b) (by rw [det]; positivity) _ (measurableSet_visible v)]
  have dens (x : ℝ × ℝ) : |s/a * (s/b) - 0 * 0| * brushedDensity n a b (planeMap (s/a) 0 0 (s/b) x)
      = lobeDensity n s x := by
    rw [det, abs_of_pos (by positivity), planeMap_apply]
    unfold brushedDensity lobeDensity
    have : 1 + (a * (s/a * x.1 + 0 * x.2))^2 + (b * (0 * x.1 + s/b * x.2))^2
        = 1 + s^2 * (x.1^2 + x.2^2) := by field_simp; ring
    rw [this]; field_simp
  simp only [dens]
  rw [← lobe_visible_mass n hn s hs (a/s * v.1, b/s * v.2)]
  refine setIntegral_mono_set ((lobeDensity_integrableOn _ _ _).mono_set (visible_subset _))
    (Eventually.of_forall fun q => lobeDensity_nonneg _ _ _) (Eventually.of_forall fun x hx => ?_)
  have hx' : planeMap (s/a) 0 0 (s/b) x ∈ visible v := hx
  rw [planeMap_apply] at hx'
  have hv : (s/a * x.1 + 0 * x.2 - v.1)^2 + (0 * x.1 + s/b * x.2 - v.2)^2 ≤ 1 := hx'
  change (x.1 - a/s * v.1)^2 + (x.2 - b/s * v.2)^2 ≤ 1
  have e1 : x.1 - a/s * v.1 = a/s * (s/a * x.1 + 0 * x.2 - v.1) := by field_simp; ring
  have e2 : x.2 - b/s * v.2 = b/s * (0 * x.1 + s/b * x.2 - v.2) := by field_simp; ring
  have q1 : (a/s)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hs).2 has)
  have q2 : (b/s)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hs).2 hbs)
  rw [e1, e2, mul_pow, mul_pow]
  nlinarith [sq_nonneg (s/a * x.1 + 0 * x.2 - v.1), sq_nonneg (0 * x.1 + s/b * x.2 - v.2)]

/-- **Energy of brushed lobes.** Any upper bounds `M` of the visible masses with `∑ β M ≤ 1`
keep the continuous part within the residual budget `ro`. -/
theorem brushed_lobes_energy {ι : Type} (J : Finset ι) (n : ι → ℕ) (a b βo M : ι → ℝ)
    (raw ri βi : ι → ℝ × ℝ → ℝ) (v : ℝ × ℝ) (ro : ℝ)
    (ha : ∀ j ∈ J, 0 < a j) (hb : ∀ j ∈ J, 0 < b j) (hro : 0 ≤ ro) (hβ : ∀ j ∈ J, 0 ≤ βo j)
    (hM : ∀ j ∈ J, ∫ q in visible v, brushedDensity (n j) (a j) (b j) q ≤ M j)
    (hsum : ∑ j ∈ J, βo j * M j ≤ 1)
    (hnn : ∀ j ∈ J, ∀ q, 0 ≤ lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q))
    (hmeas : ∀ j ∈ J, Measurable fun q => lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q)) :
    ∫ q in visible v, ∑ j ∈ J, brushedDensity (n j) (a j) (b j) q *
      lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q) ≤ ro := by
  have hD : ∀ j, IntegrableOn (brushedDensity (n j) (a j) (b j)) (visible v) := fun j =>
    brushed_integrableOn _ _ _ v
  have hle : ∀ j q, lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q) ≤ ro * βo j := fun j q =>
    (min_le_right _ _).trans (min_le_left _ _)
  have hint : ∀ j ∈ J, Integrable (fun q => brushedDensity (n j) (a j) (b j) q *
      lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q)) (volume.restrict (visible v)) := by
    intro j hj
    refine (hD j).mul_bdd (c := ro * βo j) (hmeas j hj).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hnn j hj q)]
    exact hle j q
  rw [integral_finsetSum _ hint]
  calc
    _ ≤ ∑ j ∈ J, ro * (βo j * M j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      calc
        _ ≤ ∫ q in visible v, brushedDensity (n j) (a j) (b j) q * (ro * βo j) :=
          integral_mono (hint j hj) ((hD j).mul_const _) fun q =>
            mul_le_mul_of_nonneg_left (hle j q) (brushedDensity_nonneg _ _ _ (ha j hj) (hb j hj) q)
        _ = ro * βo j * ∫ q in visible v, brushedDensity (n j) (a j) (b j) q := by
          rw [integral_mul_const]; ring
        _ ≤ ro * βo j * M j := mul_le_mul_of_nonneg_left (hM j hj) (mul_nonneg hro (hβ j hj))
        _ = _ := by ring
    _ = ro * ∑ j ∈ J, βo j * M j := (Finset.mul_sum _ _ _).symm
    _ ≤ ro * 1 := mul_le_mul_of_nonneg_left hsum hro
    _ = ro := mul_one _

/-- The strip bound is symmetric in the side of the view, as the code evaluates it. -/
theorem halfMass_neg (n : ℕ) (x : ℝ) : halfMass n (-x) = -halfMass n x := by
  simp only [halfMass, neg_sq, neg_div]; split_ifs <;> ring

end MtlxSpec.LightBsdfWave
