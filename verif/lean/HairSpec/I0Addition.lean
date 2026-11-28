import HairSpec.I0AdditionF
import HairSpec.I0AdditionZero

/-!
# The general Bessel addition identity

The exact identity

    ∫_{-1}^{1} e^{-a s} I₀(b√(1-s²)) ds = 2 sinh(√(a²+b²)) / √(a²+b²),

proved by the radial-PDE route: differentiate `F(c cos t, c sin t)` under the
integral (`t`-derivative of `hairAddF` along the circle), observe that it
vanishes by `integral_F_pde`, so `F` is constant on each circle, and evaluate
at normal incidence with `integral_i0_zero`. No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory

set_option maxHeartbeats 4000000 in
theorem hasDerivAt_hairAddF_curve (c t : ℝ) :
    HasDerivAt (fun t => hairAddF (c * cos t) (c * sin t))
      (∫ s in (-1:ℝ)..1,
        (c * sin t * s * exp (-(c * cos t) * s) *
            hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2)) +
          exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin t) * Real.sqrt (1 - s ^ 2)) * c * cos t)) t := by
  have hbdd : ∀ x ∈ Metric.ball t 1, ∀ s ∈ Set.uIoc (-1:ℝ) 1,
      ‖(c * sin x * s * exp (-(c * cos x) * s) *
            hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2)) +
          exp (-(c * cos x) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin x) * Real.sqrt (1 - s ^ 2)) * c * cos x)‖ ≤
        (|c| * 1 * exp |c| * exp |c| + exp |c| * 1 * exp |c| * |c| * 1) := by
    intro x hx s hs
    have hmem : s ∈ Set.Ioc (-1:ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hs
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
    have hw0 : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
    have hw1 : Real.sqrt (1 - s ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [sq_nonneg s]
    have hcs : |c * sin x| ≤ |c| := by
      rw [abs_mul]; nlinarith [Real.abs_sin_le_one x, abs_nonneg c]
    have hcc : |c * cos x| ≤ |c| := by
      rw [abs_mul]; nlinarith [Real.abs_cos_le_one x, abs_nonneg c]
    have hexp1 : exp (-(c * cos x) * s) ≤ exp |c| := by
      rw [Real.exp_le_exp]
      calc -(c * cos x) * s = -((c * cos x) * s) := by ring
        _ ≤ |(c * cos x) * s| := neg_le_abs _
        _ = |c * cos x| * |s| := by rw [abs_mul]
        _ ≤ |c| * 1 := by gcongr
        _ = |c| := by ring
    have hI0 : |hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2))| ≤ exp |c| := by
      calc |hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2))|
          = hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2)) := abs_of_nonneg (hairBesselI0_nonneg _)
        _ ≤ exp |(c * sin x) * Real.sqrt (1 - s ^ 2)| := hairBesselI0_le_exp_abs _
        _ ≤ exp |c| := by
          rw [Real.exp_le_exp]
          calc |(c * sin x) * Real.sqrt (1 - s ^ 2)| =
                |c * sin x| * Real.sqrt (1 - s ^ 2) := by rw [abs_mul, abs_of_nonneg hw0]
            _ ≤ |c| * 1 := by gcongr
            _ = |c| := by ring
    have hI1 : |hairBesselI1 ((c * sin x) * Real.sqrt (1 - s ^ 2))| ≤ exp |c| := by
      calc |hairBesselI1 ((c * sin x) * Real.sqrt (1 - s ^ 2))|
          ≤ exp |(c * sin x) * Real.sqrt (1 - s ^ 2)| := abs_hairBesselI1_le_exp _
        _ ≤ exp |c| := by
          rw [Real.exp_le_exp]
          calc |(c * sin x) * Real.sqrt (1 - s ^ 2)| =
                |c * sin x| * Real.sqrt (1 - s ^ 2) := by rw [abs_mul, abs_of_nonneg hw0]
            _ ≤ |c| * 1 := by gcongr
            _ = |c| := by ring
    have hA : ‖c * sin x * s * exp (-(c * cos x) * s) *
          hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2))‖ ≤
        |c| * 1 * exp |c| * exp |c| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |c * sin x| * |s| * exp (-(c * cos x) * s) *
            |hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2))|
          = (|c * sin x| * |s|) * (exp (-(c * cos x) * s) *
              |hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2))|) := by ring
        _ ≤ (|c| * 1) * (exp |c| * exp |c|) := by
          apply mul_le_mul
          · exact mul_le_mul hcs hs1 (abs_nonneg _) (by positivity)
          · exact mul_le_mul hexp1 hI0 (abs_nonneg _) (Real.exp_pos _).le
          · positivity
          · positivity
        _ = |c| * 1 * exp |c| * exp |c| := by ring
    have hB : ‖exp (-(c * cos x) * s) * Real.sqrt (1 - s ^ 2) *
          hairBesselI1 ((c * sin x) * Real.sqrt (1 - s ^ 2)) * c * cos x‖ ≤
        exp |c| * 1 * exp |c| * |c| * 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hw0, abs_of_pos (Real.exp_pos _)]
      calc exp (-(c * cos x) * s) * Real.sqrt (1 - s ^ 2) *
            |hairBesselI1 ((c * sin x) * Real.sqrt (1 - s ^ 2))| * |c| * |cos x|
          = (exp (-(c * cos x) * s) * Real.sqrt (1 - s ^ 2)) *
              (|hairBesselI1 ((c * sin x) * Real.sqrt (1 - s ^ 2))| * |c| * |cos x|) := by ring
        _ ≤ (exp |c| * 1) * (exp |c| * |c| * 1) := by
          apply mul_le_mul
          · exact mul_le_mul hexp1 hw1 hw0 (Real.exp_pos _).le
          · apply mul_le_mul
            · exact mul_le_mul hI1 (le_refl |c|) (abs_nonneg _) (Real.exp_pos _).le
            · exact Real.abs_cos_le_one x
            · positivity
            · positivity
          · positivity
          · positivity
        _ = exp |c| * 1 * exp |c| * |c| * 1 := by ring
    exact (norm_add_le _ _).trans (add_le_add hA hB)
  have hmeas : ∀ᶠ x in nhds t, AEStronglyMeasurable
      (fun s : ℝ => exp (-(c * cos x) * s) * hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2)))
      (volume.restrict (Set.uIoc (-1) 1)) := by
    filter_upwards with x
    have hc : Continuous fun s : ℝ =>
        exp (-(c * cos x) * s) * hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2)) := by
      apply Continuous.mul
      · fun_prop
      · exact continuous_hairBesselI0.comp (by fun_prop)
    exact hc.aestronglyMeasurable
  have hInt : IntervalIntegrable
      (fun s : ℝ => exp (-(c * cos t) * s) * hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2)))
      volume (-1) 1 := by
    have hc : Continuous fun s : ℝ =>
        exp (-(c * cos t) * s) * hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2)) := by
      apply Continuous.mul
      · fun_prop
      · exact continuous_hairBesselI0.comp (by fun_prop)
    exact hc.intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable
      (fun s : ℝ => c * sin t * s * exp (-(c * cos t) * s) *
            hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2)) +
          exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin t) * Real.sqrt (1 - s ^ 2)) * c * cos t)
      (volume.restrict (Set.uIoc (-1) 1)) := by
    have hc : Continuous fun s : ℝ =>
        c * sin t * s * exp (-(c * cos t) * s) *
            hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2)) +
          exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin t) * Real.sqrt (1 - s ^ 2)) * c * cos t := by
      apply Continuous.add
      · have h1 : Continuous fun s : ℝ => c * sin t * s * exp (-(c * cos t) * s) := by
          fun_prop
        exact h1.mul (continuous_hairBesselI0.comp (by fun_prop))
      · have h3 : Continuous fun s : ℝ =>
            exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) := by fun_prop
        have h4 : Continuous fun s : ℝ =>
            hairBesselI1 ((c * sin t) * Real.sqrt (1 - s ^ 2)) :=
          continuous_hairBesselI1.comp (by fun_prop)
        exact ((h3.mul h4).mul continuous_const).mul continuous_const
    exact hc.aestronglyMeasurable
  have hInt' : IntervalIntegrable
      (fun _ : ℝ => (|c| * 1 * exp |c| * exp |c| +
          exp |c| * 1 * exp |c| * |c| * 1)) volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have hdiff : ∀ᵐ s ∂volume, s ∈ Set.uIoc (-1) 1 → ∀ x ∈ Metric.ball t 1,
      HasDerivAt (fun x : ℝ => exp (-(c * cos x) * s) *
          hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2)))
        (c * sin x * s * exp (-(c * cos x) * s) *
            hairBesselI0 ((c * sin x) * Real.sqrt (1 - s ^ 2)) +
          exp (-(c * cos x) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin x) * Real.sqrt (1 - s ^ 2)) * c * cos x) x := by
    filter_upwards with s _
    intro x hx
    set w := Real.sqrt (1 - s ^ 2) with hwdef
    have harg1 : HasDerivAt (fun x : ℝ => -(c * cos x) * s) (c * sin x * s) x := by
      have hc : HasDerivAt (fun x : ℝ => cos x) (-sin x) x := Real.hasDerivAt_cos x
      have h2 : HasDerivAt (fun x : ℝ => c * cos x) (c * (-sin x)) x := hc.const_mul c
      have h3 : HasDerivAt (fun x : ℝ => -(c * cos x)) (-(c * (-sin x))) x := h2.neg
      have h4 : HasDerivAt (fun x : ℝ => -(c * cos x) * s) (-(c * (-sin x)) * s) x :=
        h3.mul_const s
      convert h4 using 1 <;> ring
    have harg2 : HasDerivAt (fun x : ℝ => (c * sin x) * w) (c * cos x * w) x := by
      have hc : HasDerivAt (fun x : ℝ => sin x) (cos x) x := Real.hasDerivAt_sin x
      have h2 : HasDerivAt (fun x : ℝ => c * sin x) (c * cos x) x := hc.const_mul c
      exact h2.mul_const w
    have hexp : HasDerivAt (fun x : ℝ => exp (-(c * cos x) * s))
        (exp (-(c * cos x) * s) * (c * sin x * s)) x :=
      (Real.hasDerivAt_exp _).comp x harg1
    have hI0 : HasDerivAt (fun x : ℝ => hairBesselI0 ((c * sin x) * w))
        (hairBesselI1 ((c * sin x) * w) * (c * cos x * w)) x := by
      have := (hasDerivAt_hairBesselI0 ((c * sin x) * w)).comp x harg2
      simpa [Function.comp_def] using this
    have hprod := hexp.mul hI0
    convert hprod using 1
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-1)) (b := 1) (x₀ := t) (s := Metric.ball t 1)
    (F := fun t s => exp (-(c * cos t) * s) * hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2)))
    (F' := fun t s => c * sin t * s * exp (-(c * cos t) * s) *
            hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2)) +
          exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin t) * Real.sqrt (1 - s ^ 2)) * c * cos t)
    (bound := fun _ => |c| * 1 * exp |c| * exp |c| +
          exp |c| * 1 * exp |c| * |c| * 1)
    (Metric.ball_mem_nhds t zero_lt_one) hmeas hInt hmeas'
    (by filter_upwards with t' ht'; exact fun x hx => hbdd x hx t' ht')
    hInt' hdiff).2

set_option maxHeartbeats 4000000 in
theorem hasDerivAt_hairAddF_circle_zero (c t : ℝ) (hc : 0 < c) (hsin : sin t ≠ 0) :
    HasDerivAt (fun t => hairAddF (c * cos t) (c * sin t)) 0 t := by
  have h := hasDerivAt_hairAddF_curve c t
  have hb : c * sin t ≠ 0 := mul_ne_zero hc.ne' hsin
  have hsplit : (∫ s in (-1:ℝ)..1,
        (c * sin t * s * exp (-(c * cos t) * s) *
            hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2)) +
          exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin t) * Real.sqrt (1 - s ^ 2)) * c * cos t)) =
      (c * sin t) * (∫ s in (-1:ℝ)..1, s * exp (-(c * cos t) * s) *
            hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2))) +
      (c * cos t) * (∫ s in (-1:ℝ)..1, exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin t) * Real.sqrt (1 - s ^ 2))) := by
    rw [show (fun s : ℝ => c * sin t * s * exp (-(c * cos t) * s) *
            hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2)) +
          exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin t) * Real.sqrt (1 - s ^ 2)) * c * cos t)
        = fun s => (c * sin t) * (s * exp (-(c * cos t) * s) *
            hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2))) +
          (c * cos t) * (exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin t) * Real.sqrt (1 - s ^ 2))) by funext s; ring]
    rw [intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · have h1 : Continuous fun s : ℝ => s * exp (-(c * cos t) * s) :=
        continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have h2 : Continuous fun s : ℝ => (c * sin t) * Real.sqrt (1 - s ^ 2) := by fun_prop
      have h3 : Continuous fun _ : ℝ => c * sin t := continuous_const
      exact (h3.mul (h1.mul (continuous_hairBesselI0.comp h2))).intervalIntegrable (-1) 1
    · have h1 : Continuous fun s : ℝ =>
          exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) := by fun_prop
      have h2 : Continuous fun s : ℝ => (c * sin t) * Real.sqrt (1 - s ^ 2) := by fun_prop
      have h3 : Continuous fun _ : ℝ => c * cos t := continuous_const
      exact (h3.mul (h1.mul (continuous_hairBesselI1.comp h2))).intervalIntegrable (-1) 1
  have hpde' : (c * sin t) * (∫ s in (-1:ℝ)..1, s * exp (-(c * cos t) * s) *
            hairBesselI0 ((c * sin t) * Real.sqrt (1 - s ^ 2))) +
      (c * cos t) * (∫ s in (-1:ℝ)..1, exp (-(c * cos t) * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 ((c * sin t) * Real.sqrt (1 - s ^ 2))) = 0 := by
    rw [add_comm]
    exact integral_F_pde (c * cos t) (c * sin t) hb
  rw [hsplit, hpde'] at h
  exact h

theorem continuous_hairAddF_circle (c : ℝ) :
    Continuous fun t => hairAddF (c * cos t) (c * sin t) :=
  continuous_iff_continuousAt.mpr
    (fun t => (hasDerivAt_hairAddF_curve c t).continuousAt)

theorem eq_of_hasDerivAt_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) : f a = f b := by
  rcases exists_hasDerivAt_eq_slope (f := f) (f' := fun _ => 0) hab hcont hderiv with
    ⟨c, hc, hc0⟩
  have hb : b - a ≠ 0 := (sub_ne_zero.mpr hab.ne')
  have hzero : f b - f a = 0 := by
    have hc0' : (f b - f a) / (b - a) = 0 := hc0.symm
    rw [div_eq_zero_iff] at hc0'
    rcases hc0' with h | h
    · exact h
    · exact absurd h hb
  linarith

set_option maxHeartbeats 2000000 in
theorem hairAddF_circle (c t : ℝ) (hc : 0 < c) (h0 : 0 ≤ t) (hpi : t ≤ π) :
    hairAddF (c * cos t) (c * sin t) = 2 * sinh c / c := by
  have hGcont : Continuous fun t => hairAddF (c * cos t) (c * sin t) :=
    continuous_hairAddF_circle c
  have hG : ∀ a b : ℝ, 0 ≤ a → b ≤ π → a ≤ b →
      hairAddF (c * cos a) (c * sin a) = hairAddF (c * cos b) (c * sin b) := by
    intro a b ha hb hab
    rcases lt_or_eq_of_le hab with hlt | heq
    · refine eq_of_hasDerivAt_eq_zero hlt hGcont.continuousOn (fun x hx => ?_)
      refine hasDerivAt_hairAddF_circle_zero c x hc ?_
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, ha]) (by linarith [hx.2, hb])).ne'
    · rw [heq]
  have hmid : hairAddF (c * cos (π / 2)) (c * sin (π / 2)) = 2 * sinh c / c := by
    have h1 : hairAddF 0 c = ∫ s in (-1:ℝ)..1,
        hairBesselI0 (c * Real.sqrt (1 - s ^ 2)) := by
      unfold hairAddF
      simp
    rw [show c * cos (π / 2) = 0 by rw [Real.cos_pi_div_two, mul_zero],
      show c * sin (π / 2) = c by rw [Real.sin_pi_div_two, mul_one], h1,
      integral_i0_zero c hc.ne']
  rcases le_total t (π / 2) with h | h
  · exact (hG t (π / 2) h0 (by linarith [Real.pi_pos]) h).trans hmid
  · exact ((hG (π / 2) t (by linarith [Real.pi_pos]) hpi h).symm).trans hmid

theorem hairAddF_even_second (a b : ℝ) : hairAddF a b = hairAddF a (-b) := by
  unfold hairAddF
  congr 1 with s
  rw [show (-b) * Real.sqrt (1 - s ^ 2) = -(b * Real.sqrt (1 - s ^ 2)) by ring,
    hairBesselI0_even]

set_option maxHeartbeats 2000000 in
theorem hairAddF_eq_sqrt (a b : ℝ) (hc : 0 < Real.sqrt (a ^ 2 + b ^ 2)) :
    hairAddF a b =
      2 * sinh (Real.sqrt (a ^ 2 + b ^ 2)) / Real.sqrt (a ^ 2 + b ^ 2) := by
  set c := Real.sqrt (a ^ 2 + b ^ 2) with hcdef
  have hcsq : c ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hcdef, Real.sq_sqrt (by positivity)]
  have hcne : c ≠ 0 := hc.ne'
  set t := Real.arccos (a / c) with htdef
  have hca2 : (a / c) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    nlinarith [sq_nonneg b]
  have hca1 : a / c ≤ 1 := by
    by_contra h
    push_neg at h
    nlinarith [hca2, h]
  have hcaneg : -1 ≤ a / c := by
    by_contra h
    push_neg at h
    nlinarith [hca2, h]
  have hcos : cos t = a / c := Real.cos_arccos hcaneg hca1
  have hsin : sin t = Real.sqrt (1 - (a / c) ^ 2) := Real.sin_arccos _
  have ht0 : 0 ≤ t := Real.arccos_nonneg _
  have htpi : t ≤ π := Real.arccos_le_pi _
  have hsinb : c * sin t = |b| := by
    rw [hsin]
    have h1 : 1 - (a / c) ^ 2 = (b / c) ^ 2 := by
      rw [div_pow, div_pow]
      field_simp [hcne]
      nlinarith [hcsq]
    rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hc]
    field_simp
  have hcosa : c * cos t = a := by
    rw [hcos]
    exact mul_div_cancel₀ a hcne
  have hcirc := hairAddF_circle c t hc ht0 htpi
  -- now convert
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have hbabs : |b| = -b := abs_of_neg hb
    rw [hcosa, hsinb] at hcirc
    rw [hbabs] at hcirc
    rw [hairAddF_even_second]
    exact hcirc
  · rw [hcosa, hsinb] at hcirc
    rw [hb] at hcirc
    rw [hb]
    simpa using hcirc
  · have hbabs : b = |b| := (abs_of_nonneg hb.le).symm
    rw [hcosa, hsinb] at hcirc
    rw [hbabs]
    exact hcirc

end HairSpec
