import HairSpec.I0BesselODE

/-!
# The Laplace-type transform for the Bessel addition identity

Defines `hairAddF a b = ∫_{−1}^{1} e^{−as} I₀(b√(1−s²)) ds`, proves its
partial derivatives with respect to `a` and `b` (differentiation under the
integral), and the key radial identity in integral form

    a * F_b + b * ∫ s e^{−as} I₀(b√(1−s²)) = 0,

i.e. `a F_b = b F_a`. Also proves continuity of `I₀`, `I₁` and `|I₁(z)| ≤ e^{|z|}`.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory

theorem continuous_hairBesselI0 : Continuous hairBesselI0 :=
  continuous_iff_continuousAt.mpr (fun z => (hasDerivAt_hairBesselI0 z).continuousAt)

theorem continuous_hairBesselI1 : Continuous hairBesselI1 := by
  unfold hairBesselI1
  have hf : Continuous (Function.uncurry fun (x : ℝ) (t : ℝ) => cos t * exp (x * cos t)) := by
    fun_prop
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (x : ℝ) (t : ℝ) => cos t * exp (x * cos t)) hf (-π) π
  exact h.const_mul (1 / (2 * π))

/-- The Laplace-type transform whose radiality proves the addition identity. -/
noncomputable def hairAddF (a b : ℝ) : ℝ :=
  ∫ s in (-1:ℝ)..1, exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2))

theorem abs_hairBesselI1_le_exp (z : ℝ) : |hairBesselI1 z| ≤ exp |z| := by
  unfold hairBesselI1
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * π))]
  have h : |∫ θ in (-π)..π, cos θ * exp (z * cos θ)| ≤ 2 * π * exp |z| := by
    have hbound : ∀ θ ∈ Set.uIoc (-π) π, ‖cos θ * exp (z * cos θ)‖ ≤ exp |z| := by
      intro θ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h2 : |cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have h3 : exp (z * cos θ) ≤ exp |z| := by
        rw [Real.exp_le_exp]
        calc z * cos θ ≤ |z * cos θ| := le_abs_self _
          _ = |z| * |cos θ| := by rw [abs_mul]
          _ ≤ |z| * 1 := by gcongr
          _ = |z| := by ring
      nlinarith [abs_nonneg (cos θ), Real.exp_pos (z * cos θ)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-π)) (b := π) hbound
    have hpi : |π - (-π)| = 2 * π := by
      rw [abs_of_pos (by linarith [Real.pi_pos])]
      ring
    rw [hpi, mul_comm, Real.norm_eq_abs] at this
    exact this
  have hpos : (0:ℝ) < 1 / (2 * π) := by positivity
  calc (1 / (2 * π)) * |∫ θ in (-π)..π, cos θ * exp (z * cos θ)|
      ≤ (1 / (2 * π)) * (2 * π * exp |z|) := by gcongr
    _ = exp |z| := by field_simp



set_option maxHeartbeats 3000000 in
theorem hasDerivAt_F_a (a b : ℝ) :
    HasDerivAt (fun a => hairAddF a b)
      (∫ s in (-1:ℝ)..1, -s * exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) a := by
  have hbdd : ∀ x ∈ Metric.ball a 1, ∀ s ∈ Set.uIoc (-1:ℝ) 1,
      ‖-s * exp (-x * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2))‖ ≤
        exp (|a| + 1) * exp |b| := by
    intro x hx s hs
    have hmem : s ∈ Set.Ioc (-1:ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hs
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_abs s, hs1, abs_nonneg s]
    have hx' : |x| ≤ |a| + 1 := by
      have hxz : |x - a| < 1 := by simpa [Real.dist_eq] using hx
      have h : |x| = |(x - a) + a| := by ring_nf
      calc |x| = |(x - a) + a| := h
        _ ≤ |x - a| + |a| := abs_add_le _ _
        _ ≤ 1 + |a| := by linarith
        _ = |a| + 1 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hexp : exp (-x * s) ≤ exp (|a| + 1) := by
      rw [Real.exp_le_exp]
      calc -x * s = -(x * s) := by ring
        _ ≤ |x * s| := neg_le_abs _
        _ = |x| * |s| := by rw [abs_mul]
        _ ≤ (|a| + 1) * 1 := by gcongr
        _ = |a| + 1 := by ring
    have hI0 : |hairBesselI0 (b * Real.sqrt (1 - s ^ 2))| ≤ exp |b| := by
      calc |hairBesselI0 (b * Real.sqrt (1 - s ^ 2))|
          = hairBesselI0 (b * Real.sqrt (1 - s ^ 2)) := abs_of_nonneg (hairBesselI0_nonneg _)
        _ ≤ exp |b * Real.sqrt (1 - s ^ 2)| := hairBesselI0_le_exp_abs _
        _ ≤ exp |b| := by
          rw [Real.exp_le_exp]
          calc |b * Real.sqrt (1 - s ^ 2)| = |b| * |Real.sqrt (1 - s ^ 2)| := by rw [abs_mul]
            _ = |b| * Real.sqrt (1 - s ^ 2) := by
                rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            _ ≤ |b| * 1 := by
                gcongr
                rw [Real.sqrt_le_one]
                nlinarith [sq_nonneg s]
            _ = |b| := by ring
    have hprod : |s| * exp (-x * s) * |hairBesselI0 (b * Real.sqrt (1 - s ^ 2))| ≤
        1 * exp (|a| + 1) * exp |b| := by
      apply mul_le_mul (mul_le_mul hs1 hexp (Real.exp_pos _).le (by norm_num)) hI0
      · positivity
      · positivity
    calc |s| * exp (-x * s) * |hairBesselI0 (b * Real.sqrt (1 - s ^ 2))|
        ≤ 1 * exp (|a| + 1) * exp |b| := hprod
      _ = exp (|a| + 1) * exp |b| := by ring
  have hmeas : ∀ᶠ x in nhds a, AEStronglyMeasurable
      (fun s : ℝ => exp (-x * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))
      (volume.restrict (Set.uIoc (-1) 1)) := by
    filter_upwards with x
    have hc : Continuous fun s : ℝ =>
        exp (-x * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)) := by
      apply Continuous.mul
      · fun_prop
      · exact continuous_hairBesselI0.comp (by fun_prop)
    exact hc.aestronglyMeasurable
  have hInt : IntervalIntegrable
      (fun s : ℝ => exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) volume (-1) 1 := by
    have hc : Continuous fun s : ℝ =>
        exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)) := by
      apply Continuous.mul
      · fun_prop
      · exact continuous_hairBesselI0.comp (by fun_prop)
    exact hc.intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable
      (fun s : ℝ => -s * exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))
      (volume.restrict (Set.uIoc (-1) 1)) := by
    have hc : Continuous fun s : ℝ =>
        -s * exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)) := by
      apply Continuous.mul
      · exact (continuous_id.neg).mul (by fun_prop)
      · exact continuous_hairBesselI0.comp (by fun_prop)
    exact hc.aestronglyMeasurable
  have hInt' : IntervalIntegrable (fun _ : ℝ => exp (|a| + 1) * exp |b|) volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have hdiff : ∀ᵐ s ∂volume, s ∈ Set.uIoc (-1) 1 → ∀ x ∈ Metric.ball a 1,
      HasDerivAt (fun x : ℝ => exp (-x * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))
        (-s * exp (-x * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) x := by
    filter_upwards with s _
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => -x * s) (-s) x := by
      simpa [mul_comm] using (hasDerivAt_id x).mul_const (-s)
    have h2 := (Real.hasDerivAt_exp (-x * s)).comp x h1
    have h3 := h2.mul_const (hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))
    have h4 : HasDerivAt (fun x : ℝ => exp (-x * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))
        (exp (-x * s) * (-s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) x := by
      simpa [Function.comp_def] using h3
    convert h4 using 1
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-1)) (b := 1) (x₀ := a) (s := Metric.ball a 1)
    (F := fun a s => exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))
    (F' := fun a s => -s * exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))
    (bound := fun _ => exp (|a| + 1) * exp |b|)
    (Metric.ball_mem_nhds a zero_lt_one) hmeas hInt hmeas'
    (by filter_upwards with t ht; exact fun x hx => hbdd x hx t ht)
    hInt' hdiff).2



set_option maxHeartbeats 3000000 in
theorem hasDerivAt_F_b (a b : ℝ) :
    HasDerivAt (fun b => hairAddF a b)
      (∫ s in (-1:ℝ)..1, exp (-a * s) * Real.sqrt (1 - s ^ 2) *
        hairBesselI1 (b * Real.sqrt (1 - s ^ 2))) b := by
  have hbdd : ∀ x ∈ Metric.ball b 1, ∀ s ∈ Set.uIoc (-1:ℝ) 1,
      ‖exp (-a * s) * Real.sqrt (1 - s ^ 2) * hairBesselI1 (x * Real.sqrt (1 - s ^ 2))‖ ≤
        exp |a| * exp (|b| + 1) := by
    intro x hx s hs
    have hmem : s ∈ Set.Ioc (-1:ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hs
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
    have hx' : |x| ≤ |b| + 1 := by
      have hxz : |x - b| < 1 := by simpa [Real.dist_eq] using hx
      have h : |x| = |(x - b) + b| := by ring_nf
      calc |x| = |(x - b) + b| := h
        _ ≤ |x - b| + |b| := abs_add_le _ _
        _ ≤ 1 + |b| := by linarith
        _ = |b| + 1 := by ring
    have hw0 : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
    have hw1 : Real.sqrt (1 - s ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [sq_nonneg s]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg hw0]
    have hexp : exp (-a * s) ≤ exp |a| := by
      rw [Real.exp_le_exp]
      calc -a * s = -(a * s) := by ring
        _ ≤ |a * s| := neg_le_abs _
        _ = |a| * |s| := by rw [abs_mul]
        _ ≤ |a| * 1 := by gcongr
        _ = |a| := by ring
    have hI1 : |hairBesselI1 (x * Real.sqrt (1 - s ^ 2))| ≤ exp (|b| + 1) := by
      calc |hairBesselI1 (x * Real.sqrt (1 - s ^ 2))|
          ≤ exp |x * Real.sqrt (1 - s ^ 2)| := abs_hairBesselI1_le_exp _
        _ ≤ exp (|b| + 1) := by
          rw [Real.exp_le_exp]
          calc |x * Real.sqrt (1 - s ^ 2)| = |x| * Real.sqrt (1 - s ^ 2) := by
                rw [abs_mul, abs_of_nonneg hw0]
            _ ≤ (|b| + 1) * 1 := by gcongr
            _ = |b| + 1 := by ring
    have hprod : exp (-a * s) * Real.sqrt (1 - s ^ 2) *
        |hairBesselI1 (x * Real.sqrt (1 - s ^ 2))| ≤
        exp |a| * 1 * exp (|b| + 1) := by
      apply mul_le_mul (mul_le_mul hexp hw1 hw0 (Real.exp_pos _).le) hI1
      · positivity
      · positivity
    calc exp (-a * s) * Real.sqrt (1 - s ^ 2) *
          |hairBesselI1 (x * Real.sqrt (1 - s ^ 2))|
        ≤ exp |a| * 1 * exp (|b| + 1) := hprod
      _ = exp |a| * exp (|b| + 1) := by ring
  have hmeas : ∀ᶠ x in nhds b, AEStronglyMeasurable
      (fun s : ℝ => exp (-a * s) * hairBesselI0 (x * Real.sqrt (1 - s ^ 2)))
      (volume.restrict (Set.uIoc (-1) 1)) := by
    filter_upwards with x
    have hc : Continuous fun s : ℝ =>
        exp (-a * s) * hairBesselI0 (x * Real.sqrt (1 - s ^ 2)) := by
      apply Continuous.mul
      · fun_prop
      · exact continuous_hairBesselI0.comp (by fun_prop)
    exact hc.aestronglyMeasurable
  have hInt : IntervalIntegrable
      (fun s : ℝ => exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) volume (-1) 1 := by
    have hc : Continuous fun s : ℝ =>
        exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)) := by
      apply Continuous.mul
      · fun_prop
      · exact continuous_hairBesselI0.comp (by fun_prop)
    exact hc.intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable
      (fun s : ℝ => exp (-a * s) * Real.sqrt (1 - s ^ 2) *
        hairBesselI1 (b * Real.sqrt (1 - s ^ 2)))
      (volume.restrict (Set.uIoc (-1) 1)) := by
    have hcI1 : Continuous hairBesselI1 := by
      unfold hairBesselI1
      fun_prop
    have hc : Continuous fun s : ℝ => exp (-a * s) * Real.sqrt (1 - s ^ 2) *
        hairBesselI1 (b * Real.sqrt (1 - s ^ 2)) := by
      apply Continuous.mul
      · apply Continuous.mul <;> fun_prop
      · exact hcI1.comp (by fun_prop)
    exact hc.aestronglyMeasurable
  have hInt' : IntervalIntegrable (fun _ : ℝ => exp |a| * exp (|b| + 1)) volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have hdiff : ∀ᵐ s ∂volume, s ∈ Set.uIoc (-1) 1 → ∀ x ∈ Metric.ball b 1,
      HasDerivAt (fun x : ℝ => exp (-a * s) * hairBesselI0 (x * Real.sqrt (1 - s ^ 2)))
        (exp (-a * s) * Real.sqrt (1 - s ^ 2) *
          hairBesselI1 (x * Real.sqrt (1 - s ^ 2))) x := by
    filter_upwards with s _
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x * Real.sqrt (1 - s ^ 2))
        (Real.sqrt (1 - s ^ 2)) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.sqrt (1 - s ^ 2))
    have h2 : HasDerivAt (fun x : ℝ => hairBesselI0 (x * Real.sqrt (1 - s ^ 2)))
        (hairBesselI1 (x * Real.sqrt (1 - s ^ 2)) * Real.sqrt (1 - s ^ 2)) x := by
      have := (hasDerivAt_hairBesselI0 (x * Real.sqrt (1 - s ^ 2))).comp x h1
      simpa [Function.comp_def, mul_comm] using this
    have h3 := h2.const_mul (exp (-a * s))
    convert h3 using 1
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-1)) (b := 1) (x₀ := b) (s := Metric.ball b 1)
    (F := fun b s => exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))
    (F' := fun b s => exp (-a * s) * Real.sqrt (1 - s ^ 2) *
      hairBesselI1 (b * Real.sqrt (1 - s ^ 2)))
    (bound := fun _ => exp |a| * exp (|b| + 1))
    (Metric.ball_mem_nhds b zero_lt_one) hmeas hInt hmeas'
    (by filter_upwards with t ht; exact fun x hx => hbdd x hx t ht)
    hInt' hdiff).2



set_option maxHeartbeats 4000000 in
theorem integral_F_pde (a b : ℝ) (hb : b ≠ 0) :
    a * (∫ s in (-1:ℝ)..1, exp (-a * s) * Real.sqrt (1 - s ^ 2) *
        hairBesselI1 (b * Real.sqrt (1 - s ^ 2))) +
      b * (∫ s in (-1:ℝ)..1, s * exp (-a * s) *
        hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) = 0 := by
  let φ : ℝ → ℝ := fun s => Real.sqrt (1 - s ^ 2) * exp (-a * s) *
    hairBesselI1 (b * Real.sqrt (1 - s ^ 2))
  have hderiv : ∀ s ∈ Set.Ioo (-1:ℝ) 1, HasDerivAt φ
      (-(a * Real.sqrt (1 - s ^ 2) * exp (-a * s) * hairBesselI1 (b * Real.sqrt (1 - s ^ 2)) +
        b * s * exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))) s := by
    intro s hs
    have hs2 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have hwpos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hwne : Real.sqrt (1 - s ^ 2) ≠ 0 := hwpos.ne'
    set w := Real.sqrt (1 - s ^ 2) with hwdef
    set e := exp (-a * s) with hedef
    set u := b * w with hudef
    have hu_ne : u ≠ 0 := mul_ne_zero hb hwne
    have hw : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2)) (-s / w) s := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * s) s := by
        have := ((hasDerivAt_id s).pow 2).const_sub 1
        simpa using this
      have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2))
          (1 / (2 * Real.sqrt (1 - s ^ 2)) * (-2 * s)) s :=
        (Real.hasDerivAt_sqrt (by nlinarith)).comp s h1
      have heq : 1 / (2 * w) * (-2 * s) = -s / w := by
        field_simp [hwne]
      rw [heq] at h2
      exact h2
    have he : HasDerivAt (fun s : ℝ => exp (-a * s)) (-a * e) s := by
      have h1 : HasDerivAt (fun s : ℝ => -a * s) (-a) s := by
        simpa using (hasDerivAt_id s).const_mul (-a)
      have h2 := (Real.hasDerivAt_exp (-a * s)).comp s h1
      have heq : exp (-a * s) * (-a) = -a * e := by ring
      rw [heq] at h2
      exact h2
    have hI1 : HasDerivAt (fun s : ℝ => hairBesselI1 (b * Real.sqrt (1 - s ^ 2)))
        ((hairBesselI0 u - hairBesselI1 u / u) * (-b * s / w)) s := by
      have h1 : HasDerivAt (fun s : ℝ => b * Real.sqrt (1 - s ^ 2)) (-b * s / w) s := by
        have := hw.const_mul b
        have heq : b * (-s / w) = -b * s / w := by ring
        rw [heq] at this
        exact this
      have := (hasDerivAt_hairBesselI1 u hu_ne).comp s h1
      simpa [Function.comp_def, hudef] using this
    have hwe : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2) * exp (-a * s))
        (-s / w * e + w * (-a * e)) s := hw.mul he
    have hphi := hwe.mul hI1
    have hfun : (fun s : ℝ => Real.sqrt (1 - s ^ 2) * exp (-a * s)) *
        (fun s : ℝ => hairBesselI1 (b * Real.sqrt (1 - s ^ 2))) = φ := by
      funext y; rfl
    rw [hfun] at hphi
    have hD : (-s / w * e + w * (-a * e)) *
          hairBesselI1 (b * Real.sqrt (1 - s ^ 2)) +
        (Real.sqrt (1 - s ^ 2) * exp (-a * s)) *
          ((hairBesselI0 u - hairBesselI1 u / u) * (-b * s / w)) =
        -(a * Real.sqrt (1 - s ^ 2) * exp (-a * s) * hairBesselI1 (b * Real.sqrt (1 - s ^ 2)) +
          b * s * exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) := by
      rw [hudef, hwdef, hedef]
      field_simp [hwne, hb, (Real.exp_pos (-a * s)).ne']
      ring
    convert hphi using 1
    exact hD.symm
  have hcont : Continuous φ := by
    unfold φ
    apply Continuous.mul
    · apply Continuous.mul <;> fun_prop
    · exact continuous_hairBesselI1.comp (by fun_prop)
  have hcontOn : ContinuousOn φ (Set.Icc (-1:ℝ) 1) := hcont.continuousOn
  have hint : IntervalIntegrable
      (fun s : ℝ => -(a * Real.sqrt (1 - s ^ 2) * exp (-a * s) *
        hairBesselI1 (b * Real.sqrt (1 - s ^ 2)) +
        b * s * exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.neg
    apply Continuous.add
    · apply Continuous.mul
      · apply Continuous.mul <;> fun_prop
      · exact continuous_hairBesselI1.comp (by fun_prop)
    · apply Continuous.mul
      · apply Continuous.mul <;> fun_prop
      · exact continuous_hairBesselI0.comp (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
    hcontOn (by intro s hs; exact hderiv s hs) hint
  have hbd : φ 1 - φ (-1) = 0 := by
    unfold φ
    rw [show 1 - (1:ℝ)^2 = 0 by norm_num, show 1 - (-1:ℝ)^2 = 0 by norm_num]
    simp
  rw [hbd] at h
  have hsplit : (∫ s in (-1:ℝ)..1,
      -(a * Real.sqrt (1 - s ^ 2) * exp (-a * s) * hairBesselI1 (b * Real.sqrt (1 - s ^ 2)) +
        b * s * exp (-a * s) * hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))) =
      -(a * (∫ s in (-1:ℝ)..1, exp (-a * s) * Real.sqrt (1 - s ^ 2) *
          hairBesselI1 (b * Real.sqrt (1 - s ^ 2))) +
        b * (∫ s in (-1:ℝ)..1, s * exp (-a * s) *
          hairBesselI0 (b * Real.sqrt (1 - s ^ 2)))) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add]
    · rw [show (fun s : ℝ => a * Real.sqrt (1 - s ^ 2) * exp (-a * s) *
          hairBesselI1 (b * Real.sqrt (1 - s ^ 2))) =
          fun s => a * (exp (-a * s) * Real.sqrt (1 - s ^ 2) *
            hairBesselI1 (b * Real.sqrt (1 - s ^ 2))) by funext s; ring]
      rw [show (fun s : ℝ => b * s * exp (-a * s) *
          hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) =
          fun s => b * (s * exp (-a * s) *
            hairBesselI0 (b * Real.sqrt (1 - s ^ 2))) by funext s; ring]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · apply Continuous.intervalIntegrable
      apply Continuous.mul
      · apply Continuous.mul <;> fun_prop
      · exact continuous_hairBesselI1.comp (by fun_prop)
    · apply Continuous.intervalIntegrable
      apply Continuous.mul
      · apply Continuous.mul
        · apply Continuous.mul <;> fun_prop
        · fun_prop
      · exact continuous_hairBesselI0.comp (by fun_prop)
  rw [hsplit] at h
  linarith

end HairSpec
