import MtlxSpec.Extension.LightBsdfWaveLobes
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
EXT-SUPPORT: EXT-006 — lobe mass above the horizon (LightRT wave_lobes.h lbs_wl_visible).

The directions above the horizon are the offsets in the unit disc at distance `sin θ` from the
mirror. With `A = (c / s)²` and `m = cos² θ`, a lobe's mass over that disc has a closed form.
-/
namespace MtlxSpec.LightBsdfWave

open MeasureTheory Set
set_option autoImplicit false

/-- Poisson's integral with real parameters. -/
theorem integral_inv_cos (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    ∫ θ in (0:ℝ)..2 * Real.pi, 1 / (1 + r^2 - 2 * r * Real.cos θ) = 2 * Real.pi / (1 - r^2) := by
  have hw : (r : ℂ) ∈ Metric.ball (0:ℂ) 1 := by simpa [abs_of_nonneg h0] using h1
  have h := (diffContOnCl_const (c := (1:ℂ)) (𝕜 := ℂ) (s := Metric.ball (0:ℂ) 1)).circleAverage_poissonKernel_smul' hw
  have hr : 1 - r^2 ≠ 0 := by nlinarith
  have e : ∀ θ : ℝ, ((‖circleMap 0 1 θ - 0‖^2 - ‖(r:ℂ) - 0‖^2) /
      ‖(circleMap 0 1 θ - 0) - ((r:ℂ) - 0)‖^2) = (1 - r^2) * (1 / (1 + r^2 - 2 * r * Real.cos θ)) := by
    intro θ
    have hn : ‖(circleMap 0 1 θ - 0) - ((r:ℂ) - 0)‖^2 = 1 + r^2 - 2 * r * Real.cos θ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hn]; simp [abs_of_nonneg h0]; ring
  rw [Real.circleAverage_def] at h
  simp only [e] at h
  have h' : ((2 * Real.pi)⁻¹ * ((1 - r^2) * ∫ θ in (0:ℝ)..2 * Real.pi,
      1 / (1 + r^2 - 2 * r * Real.cos θ)) : ℝ) = 1 := by
    have := congrArg Complex.re h
    rw [← intervalIntegral.integral_const_mul]
    simpa [Complex.real_smul, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal] using this
  have hpi := Real.pi_ne_zero
  field_simp at h' ⊢
  linarith

theorem integral_inv_add_cos (P Q : ℝ) (hQ : 0 ≤ Q) (hP : Q < P) :
    ∫ θ in (0:ℝ)..2 * Real.pi, 1 / (P - Q * Real.cos θ) = 2 * Real.pi / Real.sqrt (P^2 - Q^2) := by
  have hP0 : 0 < P := by linarith
  have hd : 0 < P^2 - Q^2 := by nlinarith
  set S := Real.sqrt (P^2 - Q^2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 hd
  have hS2 : S^2 = P^2 - Q^2 := Real.sq_sqrt hd.le
  set r := Q / (P + S) with hr
  have hPS : 0 < P + S := by linarith
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hPS]; linarith
  have e1 : 1 + r^2 = 2 * P / (P + S) := by rw [hr]; field_simp; nlinarith
  have e2 : 1 - r^2 = 2 * S / (P + S) := by rw [hr]; field_simp; nlinarith
  have h := integral_inv_cos r hr0 hr1
  have e : ∀ θ : ℝ, 1 / (P - Q * Real.cos θ) =
      2 / (P + S) * (1 / (1 + r^2 - 2 * r * Real.cos θ)) := by
    intro θ
    have h3 : 1 + r^2 - 2 * r * Real.cos θ = 2 / (P + S) * (P - Q * Real.cos θ) := by
      rw [e1, hr]; ring
    have h4 : 0 < P - Q * Real.cos θ := by nlinarith [Real.cos_le_one θ]
    rw [h3]; field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, h, e2]
  field_simp

theorem integral_inv_add_cos_sq (P Q : ℝ) (hQ : 0 ≤ Q) (hP : Q < P) :
    ∫ θ in (0:ℝ)..2 * Real.pi, 1 / (P - Q * Real.cos θ)^2 =
      2 * Real.pi * P / ((P^2 - Q^2) * Real.sqrt (P^2 - Q^2)) := by
  have hpos : ∀ θ, 0 < P - Q * Real.cos θ := fun θ => by nlinarith [Real.cos_le_one θ]
  have hd : 0 < P^2 - Q^2 := by nlinarith
  have h1 := integral_inv_add_cos P Q hQ hP
  have c1 : Continuous fun θ : ℝ => 1 / (P - Q * Real.cos θ) :=
    continuous_const.div (by fun_prop) fun θ => (hpos θ).ne'
  have c2 : Continuous fun θ : ℝ => 1 / (P - Q * Real.cos θ)^2 :=
    continuous_const.div (by fun_prop) fun θ => (pow_pos (hpos θ) 2).ne'
  -- d/dθ (Q sin θ / (P - Q cos θ)) = P / (P - Q cos θ) - (P² - Q²) / (P - Q cos θ)², negated
  have hder : ∀ θ : ℝ, HasDerivAt (fun θ => -(Q * Real.sin θ / (P - Q * Real.cos θ)))
      (P * (1 / (P - Q * Real.cos θ)) - (P^2 - Q^2) * (1 / (P - Q * Real.cos θ)^2)) θ := by
    intro θ
    have a := ((Real.hasDerivAt_sin θ).const_mul Q).div
      (((Real.hasDerivAt_cos θ).const_mul Q).const_sub P) (hpos θ).ne'
    refine a.neg.congr_deriv ?_
    have := (hpos θ).ne'
    field_simp
    linear_combination (Q^2) * Real.sin_sq_add_cos_sq θ
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun θ _ => hder θ) (((c1.const_mul P).sub (c2.const_mul _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((c1.const_mul P).intervalIntegrable _ _)
    ((c2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1] at h2
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, zero_div, sub_zero, neg_zero] at h2
  have hS := (Real.sqrt_pos.2 hd).ne'
  have := hd.ne'
  field_simp at h2 ⊢
  linarith

/-- The offsets above the horizon: the unit disc around `v`, `|v| = sin θ`. -/
def visible (v : ℝ × ℝ) : Set (ℝ × ℝ) := {q | (q.1 - v.1)^2 + (q.2 - v.2)^2 ≤ 1}

theorem measurableSet_visible (v : ℝ × ℝ) : MeasurableSet (visible v) :=
  measurableSet_le (by fun_prop) measurable_const

/-- `(A + |q|²)^(-n-1)` over the visible offsets. -/
noncomputable def visibleInt (v : ℝ × ℝ) (n : ℕ) (A : ℝ) : ℝ :=
  ∫ q in visible v, 1 / (A + (q.1^2 + q.2^2))^(n+1)

theorem visible_subset (v : ℝ × ℝ) : visible v ⊆ disc (1 + Real.sqrt (v.1^2 + v.2^2)) :=
  reachable_subset_disc v _ (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity)).symm

theorem volume_visible_lt (v : ℝ × ℝ) : volume (visible v) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (visible_subset v)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ))
    (r := |1 + Real.sqrt (v.1^2 + v.2^2)|)).subset (fun q hq => ?_) |>.measure_lt_top
  have hq' : q.1^2 + q.2^2 ≤ (1 + Real.sqrt (v.1^2 + v.2^2))^2 := hq
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (sq_le_sq.1 (by nlinarith [sq_nonneg q.2])) (sq_le_sq.1 (by nlinarith [sq_nonneg q.1]))

theorem visible_continuous (n : ℕ) (A : ℝ) (hA : 0 < A) :
    Continuous fun q : ℝ × ℝ => 1 / (A + (q.1^2 + q.2^2))^n := by
  refine continuous_const.div (by fun_prop) fun q => ?_
  positivity

theorem visible_integrable (v : ℝ × ℝ) (n : ℕ) (A : ℝ) (hA : 0 < A) :
    IntegrableOn (fun q : ℝ × ℝ => 1 / (A + (q.1^2 + q.2^2))^n) (visible v) := by
  have : IsFiniteMeasure (volume.restrict (visible v)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_visible_lt v⟩
  refine Integrable.of_bound (visible_continuous n A hA).aestronglyMeasurable (1 / A^n)
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hA.le (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]) n)

/-- Differentiation in the squared width. -/
theorem visibleInt_hasDerivAt (v : ℝ × ℝ) (n : ℕ) (A : ℝ) (hA : 0 < A) :
    HasDerivAt (visibleInt v n) (-(n+1) * visibleInt v (n+1) A) A := by
  have : IsFiniteMeasure (volume.restrict (visible v)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_visible_lt v⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (visible v)) (s := Ioi (A/2)) (x₀ := A)
    (F := fun (a : ℝ) (q : ℝ × ℝ) => 1 / (a + (q.1^2 + q.2^2))^(n+1))
    (F' := fun (a : ℝ) (q : ℝ × ℝ) => -(n+1) * (1 / (a + (q.1^2 + q.2^2))^(n+1+1)))
    (bound := fun _ => (n+1) * (1 / (A/2)^(n+1+1)))
    (Ioi_mem_nhds (by linarith)) ?_ (visible_integrable v _ A hA) ?_ ?_ (integrable_const _) ?_
  · refine key.2.congr_deriv ?_
    rw [integral_const_mul]; rfl
  · filter_upwards [Ioi_mem_nhds hA] with a ha
    exact (visible_continuous _ a ha).aestronglyMeasurable
  · exact ((visible_continuous _ A hA).const_mul _).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun q a ha => ?_
    have ha' : A/2 < a := ha
    have h2 : 0 < A/2 := by linarith
    have h3 : A/2 ≤ a + (q.1^2 + q.2^2) := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have h4 : 0 < a + (q.1^2 + q.2^2) := by linarith
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (a + (q.1^2 + q.2^2))^(n+1+1)),
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ h2.le h3 _)) (by positivity)
  · refine Filter.Eventually.of_forall fun q a ha => ?_
    have ha' : A/2 < a := ha
    have h4 : 0 < a + (q.1^2 + q.2^2) := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have h5 := ((hasDerivAt_id a).add_const (q.1^2 + q.2^2)).pow (n+1)
    have h6 := h5.inv (pow_pos h4 _).ne'
    have he : (fun a : ℝ => 1 / (a + (q.1^2 + q.2^2))^(n+1)) =
        ((fun x : ℝ => id x + (q.1^2 + q.2^2)) ^ (n+1))⁻¹ := by
      funext x; simp [one_div]
    rw [he]
    refine h6.congr_deriv ?_
    simp only [Pi.pow_apply, id, Nat.add_sub_cancel]
    push_cast
    have := h4.ne'
    field_simp
    try ring

/-- Radial antiderivative after the angular integral. -/
theorem radial_visible (A d r : ℝ) (hA : 0 < A) :
    HasDerivAt (fun r => -(A + d^2 - r^2) / (4 * A * Real.sqrt ((A + d^2 + r^2)^2 - (2 * r * d)^2)))
      (r * (A + d^2 + r^2) / (((A + d^2 + r^2)^2 - (2 * r * d)^2) *
        Real.sqrt ((A + d^2 + r^2)^2 - (2 * r * d)^2)) * 1) r := by
  have hT : 0 < (A + d^2 + r^2)^2 - (2 * r * d)^2 := by
    have : (A + d^2 + r^2)^2 - (2 * r * d)^2 =
        (A + (d - r)^2) * (A + (d + r)^2) := by ring
    rw [this]; positivity
  have h1 : HasDerivAt (fun r : ℝ => (A + d^2 + r^2)^2 - (2 * r * d)^2)
      (4 * r * (A + d^2 + r^2) - 8 * r * d^2) r := by
    have a := (((hasDerivAt_pow 2 r).const_add (A + d^2)).pow 2).sub
      ((((hasDerivAt_id r).const_mul 2).mul_const d).pow 2)
    refine a.congr_deriv ?_
    simp; ring
  have h2 := h1.sqrt hT.ne'
  have h3 : HasDerivAt (fun r : ℝ => -(A + d^2 - r^2)) (2 * r) r := by
    have a := ((hasDerivAt_pow 2 r).const_sub (A + d^2)).neg
    refine a.congr_deriv ?_
    simp
  have hS := Real.sqrt_pos.2 hT
  have h4 := h3.div (h2.const_mul (4 * A)) (by positivity)
  refine h4.congr_deriv ?_
  set S := Real.sqrt ((A + d^2 + r^2)^2 - (2 * r * d)^2)
  have hS2 : (A + d^2 + r^2)^2 - (2 * r * d)^2 = S^2 := (Real.sq_sqrt hT.le).symm
  rw [hS2]
  have := hS.ne'
  field_simp
  rw [← hS2]; ring

theorem integral_inv_phase_sq (P a b : ℝ) (h : Real.sqrt (a^2 + b^2) < P) :
    ∫ θ in Ioo (-Real.pi) Real.pi, 1 / (P - (a * Real.cos θ + b * Real.sin θ))^2 =
      2 * Real.pi * P / ((P^2 - (a^2 + b^2)) * Real.sqrt (P^2 - (a^2 + b^2))) := by
  set Q := Real.sqrt (a^2 + b^2) with hQ
  have hQ2 : Q^2 = a^2 + b^2 := Real.sq_sqrt (by positivity)
  obtain ⟨φ, h1, h2⟩ : ∃ φ : ℝ, a = Q * Real.cos φ ∧ b = Q * Real.sin φ := by
    have hz : ‖(⟨a, b⟩ : ℂ)‖ = Q := by
      rw [Complex.norm_def, Complex.normSq_mk, hQ]; congr 1; ring
    refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
    · rw [← hz, Complex.norm_mul_cos_arg]
    · rw [← hz, Complex.norm_mul_sin_arg]
  have e : ∀ θ : ℝ, 1 / (P - (a * Real.cos θ + b * Real.sin θ))^2 =
      (fun t => 1 / (P - Q * Real.cos t)^2) (θ - φ) := by
    intro θ
    have : a * Real.cos θ + b * Real.sin θ = Q * Real.cos (θ - φ) := by
      rw [Real.cos_sub]; nth_rw 1 [h1]; nth_rw 1 [h2]; ring
    simp only [this]
  have hper : Function.Periodic (fun t => 1 / (P - Q * Real.cos t)^2) (2 * Real.pi) := by
    intro t; simp only [Real.cos_add_two_pi]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_right (fun t => 1 / (P - Q * Real.cos t)^2) φ,
    show Real.pi - φ = (-Real.pi - φ) + 2 * Real.pi by ring,
    hper.intervalIntegral_add_eq (-Real.pi - φ) 0, zero_add,
    integral_inv_add_cos_sq P Q (Real.sqrt_nonneg _) h, hQ2]

/-- `S`, `x` and `y` of the closed form, with `A = (c / s)²` and `m = cos² θ`. -/
noncomputable def visS (m A : ℝ) : ℝ := Real.sqrt ((A - m)^2 + 4 * A)
noncomputable def visX (m A : ℝ) : ℝ := (A - m) / visS m A
noncomputable def visY (m A : ℝ) : ℝ := (A + m) / visS m A

/-- SPEC: LightRT wave_lobes.h lbs_wl_visible — `M` for `n = 1`. -/
noncomputable def visibleOne (m A : ℝ) : ℝ := (1 - visX m A) / 2

theorem visibleInt_one (v : ℝ × ℝ) (A : ℝ) (hA : 0 < A) :
    A * visibleInt v 1 A = Real.pi * visibleOne (1 - (v.1^2 + v.2^2)) A := by
  set d := Real.sqrt (v.1^2 + v.2^2) with hd
  have hd2 : d^2 = v.1^2 + v.2^2 := Real.sq_sqrt (by positivity)
  let G : ℝ × ℝ → ℝ := fun p =>
    p.1 * (1 / (A + ((p.1 * Real.cos p.2 + v.1)^2 + (p.1 * Real.sin p.2 + v.2)^2))^2)
  have hGc : Continuous G := by
    refine continuous_fst.mul (continuous_const.div (by fun_prop) fun p => ?_)
    positivity
  have hG : IntegrableOn G (Ioc (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have hsplit : visibleInt v 1 A = ∫ p in Ioc (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, G p := by
    calc
      visibleInt v 1 A = ∫ q, (visible v).indicator (fun q => 1 / (A + (q.1^2 + q.2^2))^2) q := by
        rw [integral_indicator (measurableSet_visible v)]; rfl
      _ = ∫ q, (visible v).indicator (fun q => 1 / (A + (q.1^2 + q.2^2))^2) (q + v) :=
        (integral_add_right_eq_self _ v).symm
      _ = ∫ p in polarCoord.target, p.1 •
          (visible v).indicator (fun q => 1 / (A + (q.1^2 + q.2^2))^2) (polarCoord.symm p + v) :=
        (integral_comp_polarCoord_symm
          (fun q => (visible v).indicator (fun q => 1 / (A + (q.1^2 + q.2^2))^2) (q + v))).symm
      _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (Iic (1:ℝ) ×ˢ univ).indicator G p := by
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
        rintro ⟨r, θ⟩ ⟨hr, _⟩
        have hr0 : (0:ℝ) < r := hr
        have hq : (r * Real.cos θ)^2 + (r * Real.sin θ)^2 = r^2 := by
          linear_combination r^2 * Real.sin_sq_add_cos_sq θ
        have hmem : (r * Real.cos θ, r * Real.sin θ) + v ∈ visible v ↔
            (r, θ) ∈ Iic (1:ℝ) ×ˢ (univ : Set ℝ) := by
          simp only [visible, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_sub_cancel_right, hq,
            mem_prod, mem_Iic, mem_univ, and_true]
          exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        simp only [polarCoord_symm_apply, smul_eq_mul]
        by_cases h : (r, θ) ∈ Iic (1:ℝ) ×ˢ (univ : Set ℝ)
        · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]; rfl
        · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h, mul_zero]
      _ = _ := by
        rw [setIntegral_indicator (measurableSet_Iic.prod MeasurableSet.univ), prod_inter_prod,
          Ioi_inter_Iic, inter_univ]
  have hin : ∀ r ∈ Ioc (0:ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi, G (r, θ) =
      2 * Real.pi * (r * (A + d^2 + r^2) / (((A + d^2 + r^2)^2 - (2 * r * d)^2) *
        Real.sqrt ((A + d^2 + r^2)^2 - (2 * r * d)^2)) * 1) := by
    intro r hr
    have hr0 := hr.1
    have hs : (-(2 * r * v.1))^2 + (-(2 * r * v.2))^2 = (2 * r * d)^2 := by
      rw [mul_pow (2 * r) d, hd2]; ring
    have h := integral_inv_phase_sq (A + d^2 + r^2) (-(2 * r * v.1)) (-(2 * r * v.2)) (by
      rw [hs, Real.sqrt_sq (by positivity)]; nlinarith [sq_nonneg (d - r)])
    rw [hs] at h
    have e : ∀ θ, G (r, θ) = r * (1 / (A + d^2 + r^2 -
        (-(2 * r * v.1) * Real.cos θ + -(2 * r * v.2) * Real.sin θ))^2) := by
      intro θ
      simp only [G]
      congr 3
      rw [hd2]; linear_combination r^2 * Real.sin_sq_add_cos_sq θ
    simp_rw [e]
    rw [integral_const_mul, h]; ring
  have hrc : Continuous fun r : ℝ => r * (A + d^2 + r^2) / (((A + d^2 + r^2)^2 - (2 * r * d)^2) *
        Real.sqrt ((A + d^2 + r^2)^2 - (2 * r * d)^2)) * 1 := by
    refine (Continuous.div (by fun_prop) (by fun_prop) fun r => ?_).mul continuous_const
    have : 0 < (A + d^2 + r^2)^2 - (2 * r * d)^2 := by
      rw [show (A + d^2 + r^2)^2 - (2 * r * d)^2 = (A + (d - r)^2) * (A + (d + r)^2) by ring]
      positivity
    have := Real.sqrt_pos.2 this
    positivity
  rw [hsplit, Measure.volume_eq_prod, setIntegral_prod _ hG,
    setIntegral_congr_fun measurableSet_Ioc hin, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => radial_visible A d r hA)
      (hrc.intervalIntegrable _ _)]
  have h0 : Real.sqrt ((A + d^2 + 0^2)^2 - (2 * 0 * d)^2) = A + d^2 := by
    rw [show (A + d^2 + 0^2)^2 - (2 * 0 * d)^2 = (A + d^2)^2 by ring,
      Real.sqrt_sq (by positivity)]
  have h1 : Real.sqrt ((A + d^2 + 1^2)^2 - (2 * 1 * d)^2) = visS (1 - d^2) A := by
    unfold visS; congr 1; ring
  have hS : 0 < visS (1 - d^2) A := Real.sqrt_pos.2 (by positivity)
  rw [h0, h1, ← hd2]
  unfold visibleOne visX
  have : 0 < A + d^2 := by positivity
  field_simp
  ring

/-! ### From `n` to `n + 1` by the width -/

theorem visS_sq (m A : ℝ) (hA : 0 < A) : visS m A ^ 2 = (A - m)^2 + 4 * A :=
  Real.sq_sqrt (by positivity)
theorem visS_pos (m A : ℝ) (hA : 0 < A) : 0 < visS m A := Real.sqrt_pos.2 (by positivity)

/-- SPEC: LightRT wave_lobes.h lbs_wl_visible — `w = 1 - x²` as computed, `4 A / S²`. -/
theorem visW (m A : ℝ) (hA : 0 < A) : 4 * A / visS m A ^ 2 = 1 - visX m A ^ 2 := by
  have h := visS_sq m A hA
  have hS := (visS_pos m A hA).ne'
  unfold visX; field_simp; linarith

theorem visY_sq (m A : ℝ) (hA : 0 < A) :
    visY m A ^ 2 = 1 - (1 - m) * (1 - visX m A ^ 2) := by
  have h := visS_sq m A hA
  have hS := (visS_pos m A hA).ne'
  unfold visX visY; field_simp; linear_combination (-m) * h

theorem visS_hasDerivAt (m A : ℝ) (hA : 0 < A) :
    HasDerivAt (visS m) ((A - m + 2) / visS m A) A := by
  have h1 : HasDerivAt (fun A : ℝ => (A - m)^2 + 4 * A) (2 * (A - m) + 4) A := by
    refine (((((hasDerivAt_id A).sub_const m).pow 2).add
      ((hasDerivAt_id A).const_mul 4))).congr_deriv ?_
    simp
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  change _ / (2 * visS m A) = _
  have := (visS_pos m A hA).ne'
  field_simp; ring

theorem visX_hasDerivAt (m A : ℝ) (hA : 0 < A) :
    HasDerivAt (visX m) ((1 - visX m A ^ 2) * visY m A / (2 * A)) A := by
  have hS := (visS_pos m A hA).ne'
  have h := visS_sq m A hA
  refine (((hasDerivAt_id A).sub_const m).div (visS_hasDerivAt m A hA) hS).congr_deriv ?_
  rw [← visW m A hA]; unfold visY
  simp only [id]
  field_simp; linear_combination 2 * h

theorem visY_hasDerivAt (m A : ℝ) (hA : 0 < A) :
    HasDerivAt (visY m) ((1 - m) * (1 - visX m A ^ 2) * visX m A / (2 * A)) A := by
  have hS := (visS_pos m A hA).ne'
  have h := visS_sq m A hA
  refine (((hasDerivAt_id A).add_const m).div (visS_hasDerivAt m A hA) hS).congr_deriv ?_
  rw [← visW m A hA]; unfold visX
  simp only [id]
  field_simp; linear_combination 2 * h

/-- One step: a closed form of `n Aⁿ ∫ (A + |q|²)^(-n-1)` gives the next one. -/
theorem visible_step (v : ℝ × ℝ) (n : ℕ) (hn : 0 < n) (f f' : ℝ → ℝ)
    (hf : ∀ A, 0 < A → n * A^n * visibleInt v n A = f A)
    (hd : ∀ A, 0 < A → HasDerivAt f (f' A / A) A) (A : ℝ) (hA : 0 < A) :
    ((n+1 : ℕ) : ℝ) * A^(n+1) * visibleInt v (n+1) A = f A - f' A / n := by
  have h1 := (((hasDerivAt_pow n A).const_mul (n:ℝ)).mul (visibleInt_hasDerivAt v n A hA))
  have h2 : HasDerivAt f _ A := h1.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hA] with a ha
    exact (hf a ha).symm)
  have h3 := h2.unique (hd A hA)
  have hn' : (n:ℝ) ≠ 0 := by positivity
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [← hf A hA]
  simp only [Nat.add_sub_cancel] at h3
  push_cast at h3 ⊢
  field_simp at h3 ⊢
  linear_combination -h3

/-- SPEC: LightRT wave_lobes.h lbs_wl_visible — `M` for `n = 4`. -/
noncomputable def visibleFour (m A : ℝ) : ℝ :=
  let x := visX m A; let y := visY m A; let w := 1 - x^2
  (1 - x) / 2 + w * (y / 2 + x / 4 -
    w * (y / 16 + (1 - m) * (3 / 8 * x + y / 8 - 5 / 32 * w * y)))

theorem visibleInt_four (v : ℝ × ℝ) (A : ℝ) (hA : 0 < A) :
    4 * A^4 * visibleInt v 4 A = Real.pi * visibleFour (1 - (v.1^2 + v.2^2)) A := by
  set m := 1 - (v.1^2 + v.2^2) with hm
  have s1 := visible_step v 1 one_pos (fun A => Real.pi * visibleOne m A)
    (fun A => Real.pi * (-(1 - visX m A ^ 2) * visY m A / 4))
    (fun A hA => by simpa using visibleInt_one v A hA)
    (fun A hA => by
      have := (((visX_hasDerivAt m A hA).const_sub 1).div_const 2).const_mul Real.pi
      refine this.congr_deriv ?_
      have := hA.ne'; field_simp; ring)
  have s2 := visible_step v 2 two_pos (fun A => Real.pi * ((1 - visX m A) / 2 +
      (1 - visX m A ^ 2) * visY m A / 4))
    (fun A => Real.pi * (-(1 - visX m A ^ 2) * visY m A / 4 +
      (-(visX m A) * (1 - visX m A ^ 2) * visY m A ^ 2 +
        (1 - m) * (1 - visX m A ^ 2)^2 * visX m A / 2) / 4))
    (fun A hA => by rw [s1 A hA]; unfold visibleOne; push_cast; ring)
    (fun A hA => by
      have hx := visX_hasDerivAt m A hA
      have hy := visY_hasDerivAt m A hA
      have := (((hx.const_sub 1).div_const 2).add
        ((((hx.pow 2).const_sub 1).mul hy).div_const 4)).const_mul Real.pi
      refine this.congr_deriv ?_
      have := hA.ne'; simp; field_simp; ring)
  have s3 := visible_step v 3 three_pos (fun A => Real.pi * ((1 - visX m A) / 2 +
      3 / 8 * ((1 - visX m A ^ 2) * visY m A) + visX m A * (1 - visX m A ^ 2) / 8 -
      3 / 16 * (1 - m) * ((1 - visX m A ^ 2)^2 * visX m A)))
    (fun A => Real.pi * (-(1 - visX m A ^ 2) * visY m A / 4 +
      3 / 8 * (-(visX m A) * (1 - visX m A ^ 2) * visY m A ^ 2 +
        (1 - m) * (1 - visX m A ^ 2)^2 * visX m A / 2) +
      (1 - 3 * visX m A ^ 2) * ((1 - visX m A ^ 2) * visY m A / 2) / 8 -
      3 / 16 * (1 - m) * ((-4 * visX m A ^ 2 * (1 - visX m A ^ 2) + (1 - visX m A ^ 2)^2) *
        ((1 - visX m A ^ 2) * visY m A / 2))))
    (fun A hA => by
      rw [show (3:ℝ) = ((2 + 1 : ℕ) : ℝ) by norm_num] at *
      rw [s2 A hA]
      push_cast
      linear_combination Real.pi * (visX m A * (1 - visX m A ^ 2) / 8) * visY_sq m A hA)
    (fun A hA => by
      have hx := visX_hasDerivAt m A hA
      have hy := visY_hasDerivAt m A hA
      have hw := (hx.pow 2).const_sub 1
      have := ((((hx.const_sub 1).div_const 2).add ((hw.mul hy).const_mul (3/8))).add
        ((hx.mul hw).div_const 8)).sub (((hw.pow 2).mul hx).const_mul (3 / 16 * (1 - m)))
      refine (this.const_mul Real.pi).congr_deriv ?_
      have := hA.ne'; simp; field_simp; ring)
  have h := s3 A hA
  norm_num at h
  rw [h]
  unfold visibleFour
  linear_combination Real.pi * (visX m A * (1 - visX m A ^ 2) / 8) * visY_sq m A hA

/-- SPEC: LightRT wave_lobes.h lbs_wl_visible — the mass of lobe `n ∈ {1, 4}`. -/
noncomputable def visibleMass (n : ℕ) (m A : ℝ) : ℝ :=
  if n = 4 then visibleFour m A else visibleOne m A

/-- **Mass above the horizon**, exactly what the budgets use. -/
theorem lobe_visible_mass (n : ℕ) (hn : n = 1 ∨ n = 4) (a : ℝ) (ha : 0 < a) (v : ℝ × ℝ) :
    ∫ q in visible v, lobeDensity n a q =
      visibleMass n (1 - (v.1^2 + v.2^2)) (1 / a^2) := by
  have hA : 0 < 1 / a^2 := by positivity
  have hpi := Real.pi_ne_zero
  have e : ∀ q : ℝ × ℝ, lobeDensity n a q =
      n * (1 / a^2)^n / Real.pi * (1 / (1 / a^2 + (q.1^2 + q.2^2))^(n+1)) := by
    intro q
    have h1 : 1 / a^2 + (q.1^2 + q.2^2) = (1 + a^2 * (q.1^2 + q.2^2)) / a^2 := by field_simp
    have h2 : 0 < 1 + a^2 * (q.1^2 + q.2^2) := by positivity
    rw [h1]; unfold lobeDensity
    rw [div_pow, div_pow, one_pow]
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul]
  change _ * visibleInt v n (1 / a^2) = _
  rcases hn with rfl | rfl
  · have := visibleInt_one v _ hA
    simp only [visibleMass]
    norm_num at this ⊢
    field_simp at this ⊢
    linarith
  · have := visibleInt_four v _ hA
    simp only [visibleMass, ite_true]
    push_cast
    rw [div_mul_eq_mul_div, this]; field_simp

/-- **Energy with the visible mass.** Budgets with `∑ β M ≤ 1` keep the continuous part within
the residual budget `ro`, for any table and any incoming budgets. -/
theorem visible_lobes_energy {ι : Type} (J : Finset ι) (n : ι → ℕ) (a βo : ι → ℝ)
    (raw ri βi : ι → ℝ × ℝ → ℝ) (v : ℝ × ℝ) (ro : ℝ)
    (hn : ∀ j ∈ J, n j = 1 ∨ n j = 4) (ha : ∀ j ∈ J, 0 < a j)
    (hro : 0 ≤ ro)
    (hsum : ∑ j ∈ J, βo j * visibleMass (n j) (1 - (v.1^2 + v.2^2)) (1 / (a j)^2) ≤ 1)
    (hnn : ∀ j ∈ J, ∀ q, 0 ≤ lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q))
    (hmeas : ∀ j ∈ J, Measurable fun q => lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q)) :
    ∫ q in visible v, ∑ j ∈ J, lobeDensity (n j) (a j) q *
      lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q) ≤ ro := by
  have hD : ∀ j, IntegrableOn (lobeDensity (n j) (a j)) (visible v) := fun j =>
    (lobeDensity_integrableOn _ _ _).mono_set (visible_subset v)
  have hle : ∀ j q, lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q) ≤ ro * βo j := fun j q =>
    (min_le_right _ _).trans (min_le_left _ _)
  have hint : ∀ j ∈ J, Integrable (fun q => lobeDensity (n j) (a j) q *
      lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q)) (volume.restrict (visible v)) := by
    intro j hj
    refine (hD j).mul_bdd (c := ro * βo j) (hmeas j hj).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hnn j hj q)]
    exact hle j q
  rw [integral_finsetSum _ hint]
  calc
    _ ≤ ∑ j ∈ J, ro * (βo j * visibleMass (n j) (1 - (v.1^2 + v.2^2)) (1 / (a j)^2)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      calc
        _ ≤ ∫ q in visible v, lobeDensity (n j) (a j) q * (ro * βo j) :=
          integral_mono (hint j hj) ((hD j).mul_const _) fun q =>
            mul_le_mul_of_nonneg_left (hle j q) (lobeDensity_nonneg _ _ q)
        _ = _ := by
          rw [integral_mul_const, lobe_visible_mass _ (hn j hj) _ (ha j hj)]; ring
    _ = ro * ∑ j ∈ J, βo j * visibleMass (n j) (1 - (v.1^2 + v.2^2)) (1 / (a j)^2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ro * 1 := mul_le_mul_of_nonneg_left hsum hro
    _ = ro := mul_one _

end MtlxSpec.LightBsdfWave
