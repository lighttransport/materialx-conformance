import HairSpec.I0RiccatiBound
import HairSpec.I0LaplaceGaussianSharp2

/-!
# `R → 0` and the two-sided bound for the three-term asymptote

`J(z) → 1` follows from the upper/lower Laplace cores with `z`-dependent constants
(`hairI0LaplaceJ_upper_core`, `hairI0LaplaceJ_lower_core`) and exponentially small tails.
Hence `log J → 0`, `R = A - log I₀ → 0`, and with the monotonicity from
`I0RiccatiBound`:  `-5/(16 z⁴) ≤ R(z) ≤ 0` for `z ≥ 4`.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real Filter Topology

theorem sqrt_div_two_pi_le_self {z : ℝ} (hz : 1 ≤ z) : Real.sqrt (z / (2 * π)) ≤ z := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have hpi := Real.pi_gt_three
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem tendsto_exp_neg_mul' {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℝ => Real.exp (-c * z)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  refine h.congr (fun z => ?_)
  simp [Function.comp]

theorem tendsto_mul_exp_neg' {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℝ => z * Real.exp (-c * z)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hc)).const_mul (1 / c)
  simp only [mul_zero] at h
  refine h.congr (fun z => ?_)
  simp only [Function.comp, id, pow_one]
  field_simp

theorem tendsto_one_div_pow_mul (k : ℝ) (hk : 0 < k) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun z : ℝ => 1 / (k * z ^ n)) atTop (𝓝 0) := by
  have hg : Tendsto (fun z : ℝ => k * z ^ n) atTop atTop :=
    (tendsto_pow_atTop hn).const_mul_atTop hk
  exact tendsto_const_nhds.div_atTop hg

/-- Explicit deviation bound for `|J - 1|`. -/
noncomputable def hairJDevBound (z : ℝ) : ℝ :=
  1 / (8 * z) + 1 / (5 * z ^ 2) +
    ((2 / Real.sin 1) * (z * Real.exp (-(1 - Real.cos 1) * z)) + π * (z * Real.exp (-1 * z))) +
    4 * Real.exp (-(1 / 2) * z) + (59 / 180) * (z * Real.exp (-(1 / 4) * z)) +
    1 / (480 * z) + 7 / (96 * z ^ 3)

theorem abs_hairI0LaplaceJ_sub_one_le {z : ℝ} (hz : 16 ≤ z) :
    |hairI0LaplaceJ z - 1| ≤ hairJDevBound z := by
  have hzpos : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hS := sqrt_div_two_pi_le_self hz1
  have hS0 := Real.sqrt_nonneg (z / (2 * π))
  have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hcos : Real.cos 1 < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (by linarith [Real.pi_gt_three]) (by norm_num : (0 : ℝ) < 1)
  have hc : 0 < 1 - Real.cos 1 := by linarith
  have hex1 : 0 ≤ Real.exp (-(1 - Real.cos 1) * z) := (Real.exp_pos _).le
  -- upper
  have hεdef : 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-z * (1 - Real.cos 1)) / (z * Real.sin 1) +
      (π / 2) * Real.exp (-z))) ≤
      (2 / Real.sin 1) * (z * Real.exp (-(1 - Real.cos 1) * z)) + π * (z * Real.exp (-1 * z)) := by
    have hrw : Real.exp (-z * (1 - Real.cos 1)) = Real.exp (-(1 - Real.cos 1) * z) := by
      congr 1; ring
    have hrw2 : Real.exp (-z) = Real.exp (-1 * z) := by congr 1; ring
    rw [hrw, hrw2]
    have hinner : 0 ≤ Real.exp (-(1 - Real.cos 1) * z) / (z * Real.sin 1) +
        (π / 2) * Real.exp (-1 * z) := by positivity
    calc 2 * (Real.sqrt (z / (2 * π)) * (Real.exp (-(1 - Real.cos 1) * z) / (z * Real.sin 1) +
          (π / 2) * Real.exp (-1 * z)))
        ≤ 2 * (z * (Real.exp (-(1 - Real.cos 1) * z) / (z * Real.sin 1) +
          (π / 2) * Real.exp (-1 * z))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hS hinner
      _ = (2 / Real.sin 1) * (Real.exp (-(1 - Real.cos 1) * z)) + π * (z * Real.exp (-1 * z)) := by
          field_simp
      _ ≤ (2 / Real.sin 1) * (z * Real.exp (-(1 - Real.cos 1) * z)) + π * (z * Real.exp (-1 * z)) := by
          have : Real.exp (-(1 - Real.cos 1) * z) ≤ z * Real.exp (-(1 - Real.cos 1) * z) := by
            nlinarith
          have h2 : 0 ≤ 2 / Real.sin 1 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left this h2]
  have hup := hairI0LaplaceJ_upper_core hzpos hεdef
  -- lower
  have hT1 := integral_Ioi_one_exp_le hzpos
  have hT4 := integral_Ioi_one_pow4_le hz
  have hErr1 : 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2)) ≤
      4 * Real.exp (-(1 / 2) * z) := by
    have hsz : Real.sqrt (z / (2 * π)) / z ≤ 1 := by
      rw [div_le_one hzpos]; exact hS
    have hrw : Real.exp (-z / 2) = Real.exp (-(1 / 2) * z) := by congr 1; ring
    calc 2 * (Real.sqrt (z / (2 * π)) * ∫ x in Set.Ioi (1 : ℝ), Real.exp (-z * x ^ 2 / 2))
        ≤ 2 * (Real.sqrt (z / (2 * π)) * ((2 / z) * Real.exp (-z / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hT1 hS0
      _ = 4 * ((Real.sqrt (z / (2 * π)) / z) * Real.exp (-(1 / 2) * z)) := by
          rw [hrw]; ring
      _ ≤ 4 * (1 * Real.exp (-(1 / 2) * z)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hsz (Real.exp_pos _).le
      _ = 4 * Real.exp (-(1 / 2) * z) := by ring
  have hErr4 : (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
      ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2)) ≤
      (59 / 180) * (z * Real.exp (-(1 / 4) * z)) := by
    have hrw : Real.exp (-z / 4) = Real.exp (-(1 / 4) * z) := by congr 1; ring
    have he4 : Real.exp (-4) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    have hq : 0 ≤ Real.exp (-(1 / 4) * z) := (Real.exp_pos _).le
    calc (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
          ∫ x in Set.Ioi (1 : ℝ), x ^ 4 * Real.exp (-z * x ^ 2 / 2))
        ≤ (59 * z / 720) * (Real.sqrt (z / (2 * π)) *
          (Real.exp (-4) * ((4 / z) * Real.exp (-z / 4)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hT4 hS0
      _ = (59 / 180) * (Real.exp (-4) * (Real.sqrt (z / (2 * π)) * Real.exp (-(1 / 4) * z))) := by
          rw [hrw]; field_simp; norm_num
      _ ≤ (59 / 180) * (1 * (z * Real.exp (-(1 / 4) * z))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h1 : Real.sqrt (z / (2 * π)) * Real.exp (-(1 / 4) * z) ≤ z * Real.exp (-(1 / 4) * z) :=
            mul_le_mul_of_nonneg_right hS hq
          have h2 : 0 ≤ Real.sqrt (z / (2 * π)) * Real.exp (-(1 / 4) * z) := by positivity
          nlinarith
      _ = (59 / 180) * (z * Real.exp (-(1 / 4) * z)) := by ring
  have hlow := hairI0LaplaceJ_lower_core hzpos hErr1 hErr4 (le_refl (1 / (480 * z)))
    (le_refl (7 / (96 * z ^ 3)))
  have hn1 : 0 ≤ 1 / (8 * z) := by positivity
  have hn2 : 0 ≤ 1 / (5 * z ^ 2) := by positivity
  have hn3 : 0 ≤ 4 * Real.exp (-(1 / 2) * z) := by positivity
  have hn4 : 0 ≤ (59 / 180) * (z * Real.exp (-(1 / 4) * z)) := by positivity
  have hn5 : 0 ≤ 1 / (480 * z) := by positivity
  have hn6 : 0 ≤ 7 / (96 * z ^ 3) := by positivity
  have hn7 : 0 ≤ (2 / Real.sin 1) * (z * Real.exp (-(1 - Real.cos 1) * z)) +
      π * (z * Real.exp (-1 * z)) := by positivity
  unfold hairJDevBound
  rw [abs_le]
  constructor <;> linarith

theorem tendsto_hairJDevBound : Tendsto hairJDevBound atTop (𝓝 0) := by
  have hc : 0 < 1 - Real.cos 1 := by
    have h : Real.cos 1 < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
        (by linarith [Real.pi_gt_three]) (by norm_num : (0 : ℝ) < 1)
    linarith
  have h1 : Tendsto (fun z : ℝ => 1 / (8 * z ^ 1)) atTop (𝓝 0) :=
    tendsto_one_div_pow_mul 8 (by norm_num) (by norm_num)
  have h2 := tendsto_one_div_pow_mul 5 (by norm_num) (n := 2) (by norm_num)
  have h3 := (tendsto_mul_exp_neg' hc).const_mul (2 / Real.sin 1)
  have h4 := (tendsto_mul_exp_neg' (by norm_num : (0 : ℝ) < 1)).const_mul π
  have h5 := (tendsto_exp_neg_mul' (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 4
  have h6 := (tendsto_mul_exp_neg' (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (59 / 180)
  have h7 : Tendsto (fun z : ℝ => 1 / (480 * z ^ 1)) atTop (𝓝 0) :=
    tendsto_one_div_pow_mul 480 (by norm_num) (by norm_num)
  have h8 := tendsto_one_div_pow_mul 96 (by norm_num) (n := 3) (by norm_num)
  have h8' : Tendsto (fun z : ℝ => 7 * (1 / (96 * z ^ 3))) atTop (𝓝 0) := by
    simpa using h8.const_mul 7
  have hsum := ((((((h1.add h2).add (h3.add h4)).add h5).add h6).add h7).add h8')
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr (fun z => ?_)
  unfold hairJDevBound
  simp only [pow_one]
  ring

theorem tendsto_hairI0LaplaceJ : Tendsto hairI0LaplaceJ atTop (𝓝 1) := by
  have h : Tendsto (fun z => |hairI0LaplaceJ z - 1|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun z => abs_nonneg _)
      ((eventually_ge_atTop 16).mono fun z hz => abs_hairI0LaplaceJ_sub_one_le hz)
      tendsto_hairJDevBound
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.dist_eq] using h

theorem tendsto_hairRicResid : Tendsto hairRicResid atTop (𝓝 0) := by
  have hlog : Tendsto (fun z => Real.log (hairI0LaplaceJ z)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log (one_ne_zero)).tendsto.comp tendsto_hairI0LaplaceJ
    rw [Real.log_one] at this
    exact this
  have hc1 : Tendsto (fun z : ℝ => 1 / (8 * z ^ 1)) atTop (𝓝 0) :=
    tendsto_one_div_pow_mul 8 (by norm_num) (by norm_num)
  have hc2 := tendsto_one_div_pow_mul 16 (by norm_num) (n := 2) (by norm_num)
  have hc3 := tendsto_one_div_pow_mul 384 (by norm_num) (n := 3) (by norm_num)
  have hc3' : Tendsto (fun z : ℝ => 25 * (1 / (384 * z ^ 3))) atTop (𝓝 0) := by
    simpa using hc3.const_mul 25
  have hsum := (((hc1.add hc2).add hc3').sub hlog)
  simp only [add_zero, sub_zero] at hsum
  refine hsum.congr' ((eventually_gt_atTop 0).mono fun z hz => ?_)
  unfold hairRicResid hairAsym3
  rw [log_hairBesselI0_eq_logJ hz]
  simp only [pow_one]
  ring

/-- The three-term asymptote never exceeds `log I₀` for `z ≥ 4`. -/
theorem hairRicResid_nonpos {z : ℝ} (hz : 4 ≤ z) : hairRicResid z ≤ 0 := by
  refine ge_of_tendsto tendsto_hairRicResid ((eventually_ge_atTop z).mono fun Z hZ => ?_)
  exact hairRicResid_mono (Set.mem_Ici.2 hz) (Set.mem_Ici.2 (hz.trans hZ)) hZ

theorem hairRicResid_ge {z : ℝ} (hz : 4 ≤ z) : -(5 / (16 * z ^ 4)) ≤ hairRicResid z := by
  have h := le_of_tendsto (tendsto_hairRicResid.sub_const (5 / (16 * z ^ 4)))
    ((eventually_ge_atTop z).mono fun Z hZ => by
      have := hairRicResid_increment_le hz hZ
      have hZ4 : 0 ≤ 5 / (16 * Z ^ 4) := by
        have : 0 < Z := by linarith
        positivity
      show hairRicResid Z - 5 / (16 * z ^ 4) ≤ hairRicResid z
      linarith)
  linarith

/-- **Rigorous two-sided bound for the three-term asymptote.** -/
theorem logI0_asymptotic_three_term_bound {z : ℝ} (hz : 4 ≤ z) :
    |(z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2) + 25 / (384 * z ^ 3)) -
        Real.log (hairBesselI0 z)| ≤ 5 / (16 * z ^ 4) := by
  have h1 := hairRicResid_nonpos hz
  have h2 := hairRicResid_ge hz
  have hz0 : 0 < 5 / (16 * z ^ 4) := by
    have : 0 < z := by linarith
    positivity
  rw [abs_le]
  unfold hairRicResid hairAsym3 at h1 h2
  constructor <;> linarith

end HairSpec
