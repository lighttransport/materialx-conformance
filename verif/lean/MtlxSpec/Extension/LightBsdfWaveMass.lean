import MtlxSpec.Extension.LightBsdfWaveBrushed

/-! EXT-SUPPORT: EXT-006 — outward rounding of visible lobe masses. -/
namespace MtlxSpec.LightBsdfWave
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem visS_dm (m A : ℝ) (hA : 0 < A) :
    HasDerivAt (fun t => visS t A) ((m - A) / visS m A) m := by
  have hd := ((((hasDerivAt_id' m).const_sub A).pow 2).add_const (4*A))
  refine (hd.sqrt (by dsimp; positivity)).congr_deriv ?_
  change _ / (2 * visS m A) = _
  have := visS_pos m A hA
  field_simp
  ring

private theorem one_dm (m A : ℝ) (hA : 0 < A) :
    HasDerivAt (fun t => visibleOne t A) (2*A / visS m A ^ 3) m := by
  have hS := visS_pos m A hA
  have hx := ((hasDerivAt_id' m).const_sub A).div (visS_dm m A hA) hS.ne'
  refine ((hx.const_sub 1).div_const 2).congr_deriv ?_
  field_simp
  nlinarith [visS_sq m A hA]

-- Keep a single denominator for the derivative of the fourth-order lobe.
private theorem four_dm (m A : ℝ) (hA : 0 < A) :
    HasDerivAt (fun t => visibleFour t A)
      (20*A^4*(A+2-m)*((A+2-m)^2+3*(1-m)) / visS m A ^ 9) m := by
  let D := fun t : ℝ => (A-t)^2 + 4*A
  let N := fun t : ℝ => -(A-t)/2 * D t ^ 3 +
    4*A * ((A+t)/2 + (A-t)/4) * D t ^ 2 -
    16*A^2 * ((A+t)/16 + (1-t)*(3/8*(A-t) + (A+t)/8)) * D t +
    10*A^3 * (1-t) * (A+t)
  have he : (fun t => visibleFour t A) = fun t => 1/2 + N t / visS t A ^ 7 := by
    funext t
    have hS := visS_pos t A hA
    have hd : D t = visS t A ^ 2 := (visS_sq t A hA).symm
    unfold visibleFour
    simp only [← visW t A hA]
    simp only [N, hd, visX, visY]
    field_simp
    ring
  rw [he]
  have ht := hasDerivAt_id' m
  have hx := ht.const_sub A
  have hy := ht.const_add A
  have hz := ht.const_sub 1
  have hd := (hx.pow 2).add_const (4*A)
  have h1 := (hx.neg.div_const 2).mul (hd.pow 3)
  have h2 := (((hy.div_const 2).add (hx.div_const 4)).const_mul (4*A)).mul (hd.pow 2)
  have h3 := (((hy.div_const 16).add (hz.mul
    ((hx.const_mul (3/8)).add (hy.div_const 8)))).const_mul (16*A^2)).mul hd
  have h4 := (hz.const_mul (10*A^3)).mul hy
  have hN := ((h1.add h2).sub h3).add h4
  have hS := visS_pos m A hA
  refine (((hN.div ((visS_dm m A hA).pow 7) (pow_ne_zero _ hS.ne')).const_add (1/2))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  norm_num
  field_simp
  try rw [visS_sq m A hA]
  ring

/-- Increasing the squared cosine moves the visible disc towards the lobe centre. -/
theorem visibleMass_mono (n : ℕ) (A : ℝ) (hA : 0 < A) :
    MonotoneOn (fun m => visibleMass n m A) (Iic 1) := by
  unfold visibleMass
  by_cases hn : n = 4
  · simp only [hn, ite_true]
    have hd : Differentiable ℝ (fun m => visibleFour m A) :=
      fun m => (four_dm m A hA).differentiableAt
    refine monotoneOn_of_deriv_nonneg (convex_Iic _) hd.continuous.continuousOn
      hd.differentiableOn ?_
    intro m hm
    have hm' : m ≤ 1 := mem_Iic.mp (interior_subset hm)
    have h1 : 0 ≤ 1-m := by linarith
    have h2 : 0 < A+2-m := by linarith
    have := visS_pos m A hA
    rw [(four_dm m A hA).deriv]
    positivity
  · simp only [hn, ite_false]
    have hd : Differentiable ℝ (fun m => visibleOne m A) :=
      fun m => (one_dm m A hA).differentiableAt
    refine monotoneOn_of_deriv_nonneg (convex_Iic _) hd.continuous.continuousOn
      hd.differentiableOn ?_
    intro m _
    have := visS_pos m A hA
    rw [(one_dm m A hA).deriv]
    positivity

/-- Transfer the rounded projected cosine and evaluation allowance to a circle
bound. The hypotheses separate coordinate rounding from polynomial evaluation. -/
theorem guarded_circle (n : ℕ) (hn : n = 1 ∨ n = 4) (a b s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (has : a ≤ s) (hbs : b ≤ s) (v : ℝ × ℝ) (m raw err result : ℝ)
    (hm : 1 - ((a/s*v.1)^2 + (b/s*v.2)^2) ≤ m) (hm1 : m ≤ 1)
    (he : visibleMass n m (1/s^2) - raw ≤ err) (hp : raw + err ≤ result) :
    ∫ q in visible v, brushedDensity n a b q ≤ result := by
  have hs := ha.trans_le has
  refine (brushed_circle n hn a b s ha hb has hbs v).trans ?_
  refine (visibleMass_mono n (1/s^2) (by positivity) (hm.trans hm1) hm1 hm).trans ?_
  linarith

theorem halfMass_mono (n : ℕ) : Monotone (halfMass n) := by
  refine monotone_of_deriv_nonneg (fun x => (halfMass_hasDerivAt n x).differentiableAt) ?_
  intro x
  rw [(halfMass_hasDerivAt n x).deriv]
  unfold axisDensity
  split <;> positivity

/-- Upper bounds on the near and far half widths suffice, even if the
projected view extends slightly beyond the unit disc. -/
theorem guarded_strip (n : ℕ) (hn : n = 1 ∨ n = 4) (a b k : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (e v : ℝ × ℝ) (he : e.1^2 + e.2^2 = 1)
    (hw : k^2 * ((e.1/a)^2 + (e.2/b)^2) = 1) (near far raw err result : ℝ)
    (hl : -(k * (e.1*v.1 + e.2*v.2 - 1)) ≤ near)
    (hr : k * (e.1*v.1 + e.2*v.2 + 1) ≤ far)
    (herr : halfMass n near + halfMass n far - raw ≤ err) (hp : raw + err ≤ result) :
    ∫ q in visible v, brushedDensity n a b q ≤ result := by
  have h := halfMass_mono n hl
  rw [halfMass_neg] at h
  exact (brushed_strip n hn a b k ha hb hk e v he hw).trans (by linarith [halfMass_mono n hr])

/-- Clipping an upper bound at one is safe. One also covers scales outside
the range of the floating-point analysis. -/
theorem visible_le_one (n : ℕ) (hn : n = 1 ∨ n = 4) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (v : ℝ × ℝ) : ∫ q in visible v, brushedDensity n a b q ≤ 1 := by
  have h := brushed_mass n hn a b ha hb
  have hi := Integrable.of_integral_ne_zero (h.trans_ne one_ne_zero)
  rw [← h]
  exact integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall (brushedDensity_nonneg n a b ha hb)) hi

end MtlxSpec.LightBsdfWave
