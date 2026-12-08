import HairSpec.FastResponseConcrete
import HairSpec.I0Bound
import HairSpec.WrappedEnergy
import HairSpec.TiltFurnaceRenderer

/-!
# The fast response error at a concrete sample

`hairResponse_fast_concrete` with every input fixed or derived: `η = 31/20` at the
configuration-5 exit geometry (`F = hairFresnel_cfg5 ∈ [0.07855, 0.07857]`), all four
lobe variances `v_p = 1/4` (the fast kernel's branch edge), azimuthal roughness
`s_p = 1`, arbitrary incident/exit inclinations, arbitrary azimuthal offsets and any
optical path `σ ℓ ≥ 0`. The bounds `B = 41/10` on `M_p` (`hairMp_le_unit`: the
true maximum is `4/(1 - e⁻⁸) ≈ 4.0013`), `G = 1` on `N_p` and `γ = 136·10⁻⁵` are
proved here from the definitions, so the result is a number: `|fast − spec| ≤ 8/100`.
-/

namespace HairSpec

open Real

lemma exp_four_bounds : (5459 / 100 : ℝ) ≤ exp 4 ∧ exp 4 ≤ (546 / 10 : ℝ) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  constructor
  · calc (5459 / 100 : ℝ) ≤ 2.7182818283 ^ 4 := by norm_num
      _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h1.le 4
  · calc exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (exp_pos 1).le h2.le 4
      _ ≤ 546 / 10 := by norm_num

/-- For unit `(sin, cos)` pairs, `M_p ≤ e^{1/v} / (2v sinh(1/v))`: the exponent
`-sin θ_i sin θ_o + |cos θ_i cos θ_o| = cos(θ_i ± θ_o) ≤ 1`. -/
theorem hairMp_le_unit {v si ci so co : ℝ} (hv : 0 < v) (hi : si ^ 2 + ci ^ 2 = 1)
    (ho : so ^ 2 + co ^ 2 = 1) :
    hairMp v si ci so co ≤ exp (1 / v) / (2 * v * sinh (1 / v)) := by
  unfold hairMp
  have hsh : 0 < sinh (1 / v) := Real.sinh_pos_iff.mpr (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hx : -(si * so) + |ci * co| ≤ 1 := by
    rw [abs_mul]
    have h1 := sq_abs ci
    have h2 := sq_abs co
    have key : (-(si * so) + |ci| * |co|) ^ 2 + (si * |co| + |ci| * so) ^ 2 = 1 := by
      nlinarith
    nlinarith [sq_nonneg (si * |co| + |ci| * so)]
  calc exp (-(si * so) / v) * hairBesselI0 (ci * co / v)
      ≤ exp (-(si * so) / v) * exp |ci * co / v| :=
        mul_le_mul_of_nonneg_left (hairBesselI0_le_exp_abs _) (exp_pos _).le
    _ = exp ((-(si * so) + |ci * co|) / v) := by
        rw [← Real.exp_add, abs_div, abs_of_pos hv]; ring_nf
    _ ≤ exp (1 / v) := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx hv.le)

/-- `M_p ≤ 41/10` at `v = 1/4`, any angles (the maximum is `4/(1 - e⁻⁸) ≈ 4.0013`). -/
lemma hairMp_quarter_le (θi θo : ℝ) :
    hairMp (1 / 4) (sin θi) (cos θi) (sin θo) (cos θo) ≤ 41 / 10 := by
  refine (hairMp_le_unit (by norm_num) (sin_sq_add_cos_sq θi) (sin_sq_add_cos_sq θo)).trans ?_
  have e2 : (1 : ℝ) / (1 / 4) = 4 := by norm_num
  rw [e2, Real.sinh_eq, Real.exp_neg]
  obtain ⟨E1, E2⟩ := exp_four_bounds
  set E := exp 4
  have hE : 0 < E := exp_pos 4
  have hEi : E * E⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
  have hi : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hden : 0 < 2 * (1 / 4) * ((E - E⁻¹) / 2) := by nlinarith
  rw [div_le_iff₀ hden]
  nlinarith

lemma logisticScale_one : (1 / 2 : ℝ) ≤ hairLogisticScale 1 ∧ hairLogisticScale 1 ≤ 1 := by
  unfold hairLogisticScale
  rw [one_mul]
  have hπ1 := Real.pi_gt_three
  have hπ2 := Real.pi_lt_four
  constructor
  · rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [Real.sqrt_le_one]; linarith

lemma logisticTrim_one : (1 / 2 : ℝ) ≤ hairLogisticTrim 1 := by
  obtain ⟨_, h2⟩ := logisticScale_one
  have hsp := hairLogisticScale_pos 1 one_pos
  unfold hairLogisticTrim hairLogisticCdf
  set c := hairLogisticScale 1
  have hπ := Real.pi_gt_three
  have ha : 3 ≤ π / c := by rw [le_div_iff₀ hsp]; nlinarith
  set u := exp (-π / c)
  have hu0 : 0 < u := exp_pos _
  have hu : u ≤ 1 / 3 := by
    have : exp (π / c) ≥ 3 := by linarith [Real.add_one_le_exp (π / c)]
    have e : u = (exp (π / c))⁻¹ := by rw [← Real.exp_neg, ← neg_div]
    rw [e]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have e2 : exp (-(-π) / c) = u⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [e2]
  have : 1 / (1 + u⁻¹) = u / (u + 1) := by field_simp
  rw [this, show (1 : ℝ) + u = u + 1 by ring, ← sub_div, le_div_iff₀ (by linarith)]
  linarith

lemma logistic_one_prod : (1 / 4 : ℝ) ≤ hairLogisticScale 1 * hairLogisticTrim 1 := by
  obtain ⟨h1, _⟩ := logisticScale_one
  have := logisticTrim_one
  nlinarith

/-- **Fast response error at a concrete sample.** -/
theorem hairResponse_fast_sample (θi : Lobe → ℝ) (θo : ℝ) (d : Lobe → ℝ) {sigma path : ℝ}
    (hd : 0 ≤ sigma * path) :
    let F := hairFresnel (31 / 20) (cos (13 / 20)) (√(1 - (7 / 10) ^ 2))
    |hairResponse F (hairFastTransmittance sigma path)
        (fun p => hairMpFast (1 / 4) (sin (θi p)) (cos (θi p)) (sin θo) (cos θo))
        (hairNpLobeFast d fun _ => 1) -
      hairResponse F (exp (-(sigma * path)))
        (fun p => hairMp (1 / 4) (sin (θi p)) (cos (θi p)) (sin θo) (cos θo))
        (hairNpLobe d fun _ => 1)| ≤ 8 / 100 := by
  intro F
  obtain ⟨F1', F2'⟩ := hairFresnel_cfg5
  have F1 : (7855 / 100000 : ℝ) ≤ F := F1'
  have F2 : F ≤ (7857 / 100000 : ℝ) := F2'
  clear_value F
  have hP := logistic_one_prod
  have hP0 : 0 < hairLogisticScale 1 * hairLogisticTrim 1 := by linarith
  have h := hairResponse_fast_concrete (F := F) (B := 41 / 10) (G := 1) (γ := 136 / 10 ^ 5)
    (fun _ => 1 / 4) (fun p => sin (θi p)) (fun p => cos (θi p)) (fun _ => sin θo)
    (fun _ => cos θo) d (fun _ => 1) (by linarith) (by linarith) hd
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => one_pos)
    (fun p => hairMp_quarter_le (θi p) θo)
    (by
      intro p
      unfold hairNpLobe
      split_ifs
      · rw [abs_of_pos (by positivity)]
        rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
      · unfold hairNpOf
        have hsp := hairLogisticScale_pos 1 one_pos
        have htr := hairLogisticTrim_pos 1 one_pos
        rw [abs_of_nonneg (div_nonneg (hairLogistic_nonneg _ _ hsp) htr.le),
          div_le_one htr]
        refine (hairLogistic_le_quarter _ _ hsp).trans ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith)
    (by
      intro p
      rw [div_le_iff₀ hP0]
      nlinarith)
  refine h.trans ?_
  have hc : (9214 / 10000 : ℝ) ≤ 1 - F := by linarith
  have hq : 3 / (1 - F) ^ 2 ≤ (36 / 10 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hc hc (by norm_num) (by linarith)]
  have : (34 / 10 ^ 5 : ℝ) * (3 + 3 / (1 - F) ^ 2) ≤ 34 / 10 ^ 5 * (3 + 36 / 10) := by
    gcongr
  nlinarith

end HairSpec
