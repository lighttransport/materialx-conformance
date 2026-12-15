import MtlxSpec.Extension.LightBsdfBinary32Bound

/-! EXT-SUPPORT: EXT-003 — rounding-error propagation for the Schlick albedo bound `B`. -/
namespace MtlxSpec.LightBsdf
open MtlxSpec.Binary32
set_option maxHeartbeats 4000000

/-- A tight bound on the unit roundoff, used by the reserve estimates. -/
theorem u32q_le_tight : u32q ≤ 1/100000 := by unfold u32q pow2; norm_num

/-- The square of the unit roundoff, absorbed with slack. -/
theorem u32q_sq_le : u32q * u32q ≤ u32q / 1000 := by
  have h : u32q * u32q ≤ u32q * (1/1000) :=
    mul_le_mul_of_nonneg_left u32q_le u32q_nonneg
  have e : u32q * (1/1000) = u32q / 1000 := by ring
  rwa [e] at h

/-- Magnitude bound from an approximation: `|x - e| ≤ E`, `0 ≤ e ≤ M`, `E ≤ K` give
`|x| ≤ M + K`. -/
theorem abs_le_of_approx {x e E M K : ℚ} (h : |x - e| ≤ E) (he0 : 0 ≤ e) (heM : e ≤ M)
    (hE : E ≤ K) : |x| ≤ M + K := by
  have hb := abs_le.mp h
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

/-- Reserve bound: `u32q·x + eta32q + y ≤ N·u32q` if `x ≤ Kx`, `y ≤ Ky·u32q`,
`0 ≤ Kx, Ky` and `Kx + Ky + 1 ≤ N`. -/
theorem reserve_le {x y Kx Ky : ℚ} {N : ℚ} (hx : x ≤ Kx) (hy : y ≤ Ky * u32q)
    (hKx : 0 ≤ Kx) (hKy : 0 ≤ Ky) (hN : Kx + Ky + 1 ≤ N) :
    u32q * x + eta32q + y ≤ N * u32q := by
  have h1 : u32q * x ≤ Kx * u32q := by
    calc u32q * x ≤ u32q * Kx := mul_le_mul_of_nonneg_left hx u32q_nonneg
      _ = Kx * u32q := by rw [mul_comm]
  have h2 : y + eta32q ≤ Ky * u32q + u32q := by linarith [eta32q_le_u32q]
  nlinarith [h1, h2, u32q_nonneg, hKx, hKy, hN]

/-- Product of two bounded magnitudes stays under `1000`. -/
theorem abs_mul_lt {a b A B : ℚ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A * B ≤ 1000) : (|a * b| < magnitudeRat maxFinite + pow2 103) := by
  have h : |a| * |b| ≤ 1000 := (mul_le_mul ha hb (abs_nonneg _) hA).trans hAB
  rw [abs_mul]
  have hth : ((1000 : ℚ) < magnitudeRat maxFinite + pow2 103) := by
    rw [maxFinite_value]; norm_num [pow2]
  linarith [abs_nonneg a, abs_nonneg b]

/-- Error of rounding a nonnegative literal no larger than `100`. -/
theorem round32_lit_error (c : ℚ) (h0 : 0 ≤ c) (h1 : c ≤ 100) :
    |round32 c - c| ≤ c * u32q + eta32q := by
  have h := round32_error c (lt_maxMag (x := c) (by rw [abs_of_nonneg h0]; linarith))
  rw [abs_of_nonneg h0] at h
  calc |round32 c - c| ≤ u32q * c + eta32q := h
    _ = c * u32q + eta32q := by rw [mul_comm]

/-- Magnitude of a rounded literal, from its exact magnitude plus rounding error. -/
theorem round32_lit_abs (c N : ℚ) (h0 : 0 ≤ c) (h1 : c ≤ 100)
    (hN : c + c * u32q + eta32q ≤ N) : |round32 c| ≤ N := by
  have he := round32_lit_error c h0 h1
  have h := abs_add_le (round32 c - c) c
  have h' : |round32 c| ≤ |round32 c - c| + c := by
    have h2 : round32 c - c + c = round32 c := by ring
    rw [h2, show |(c:ℚ)| = c from abs_of_nonneg h0] at h
    exact h
  linarith

/-- Rounding keeps a value in `[0,1]` in `[0,1]`. -/
theorem round32_unit {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ round32 q ∧ round32 q ≤ 1 :=
  roundRat_unit_interval q h0 h1

/-- Error of a rounded square from an approximate operand in `[0,1]`. -/
theorem round32_sq_error {x x' ex : ℚ} (hx : |x' - x| ≤ ex) (hx'0 : 0 ≤ x') (hx'1 : x' ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |round32 (x' * x') - x ^ 2| ≤ u32q + eta32q + (ex + (1 + ex) * ex) := by
  have hex : 0 ≤ ex := le_trans (abs_nonneg _) hx
  have hx'abs : |x'| ≤ 1 := by rw [abs_of_nonneg hx'0]; exact hx'1
  have hxx1 : |x' * x'| ≤ 1 := by rw [abs_mul]; nlinarith [hx'abs, abs_nonneg x', u32q_sq_le]
  have hfin : |x' * x'| < magnitudeRat maxFinite + pow2 103 := lt_maxMag (by linarith)
  have hr := round32_error (x' * x') hfin
  have hu : u32q * |x' * x'| ≤ u32q := by
    nlinarith [mul_le_mul_of_nonneg_left hxx1 u32q_nonneg, u32q_sq_le]
  have hxy : |x' * x' - x ^ 2| ≤ ex + (1 + ex) * ex := by
    have hxabs : |x| ≤ 1 + ex := by
      have h := abs_sub_abs_le_abs_sub x x'
      have hxx : |x - x'| ≤ ex := by rwa [abs_sub_comm] at hx
      linarith [h, hxx, hx'abs]
    have e : x' * x' - x ^ 2 = (x' - x) * x' + x * (x' - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(x' - x) * x'| ≤ ex * 1 := by
      rw [abs_mul]; exact mul_le_mul hx hx'abs (abs_nonneg _) hex
    have h2 : |x * (x' - x)| ≤ (1 + ex) * ex := by
      rw [abs_mul]; exact mul_le_mul hxabs hx (abs_nonneg _) (by linarith)
    linarith
  calc |round32 (x' * x') - x ^ 2|
      = |(round32 (x' * x') - x' * x') + (x' * x' - x ^ 2)| := by ring_nf
    _ ≤ |round32 (x' * x') - x' * x'| + |x' * x' - x ^ 2| := abs_add_le _ _
    _ ≤ u32q * |x' * x'| + eta32q + (ex + (1 + ex) * ex) := by linarith
    _ ≤ u32q + eta32q + (ex + (1 + ex) * ex) := by linarith [hu]


theorem b_denom_error2 (μ : ℚ) (hμ0 : 1/64 ≤ μ) (hμ1 : μ ≤ 1)
    (scaleE : ℚ) (hscaleE0 : 0 ≤ scaleE) (hscaleE1 : scaleE ≤ 9)
    (s' : ℚ) (hs : |s' - scaleE| ≤ 200 * u32q) (hs'abs : |s'| ≤ 10) :
    |round32 (1 + round32 (s' / round32 (μ + round32 (87/1000)))) -
      (1 + scaleE / (μ + 87/1000))| ≤ 10000 * u32q := by
  have hμ0' : 0 ≤ μ := by linarith
  have h87 : |round32 (87/1000) - 87/1000| ≤ 2 * u32q := by
    have h := round32_lit_error (87/1000) (by norm_num) (by norm_num)
    linarith only [h, u32q_nonneg, u32q_le_tight, eta32q_le_u32q]
  have h87abs : |round32 (87/1000)| ≤ 1 :=
    round32_lit_abs (87/1000) 1 (by norm_num) (by norm_num) (by linarith only [u32q_le_tight, eta32q_le_u32q, u32q_nonneg])
  have hden : |round32 (μ + round32 (87/1000)) - (μ + 87/1000)| ≤ 6 * u32q := by
    have hfin : |μ + round32 (87/1000)| < magnitudeRat maxFinite + pow2 103 :=
      lt_maxMag (by linarith only [abs_add_le μ (round32 (87/1000)),
        (abs_of_nonneg hμ0' : |μ| = μ), h87abs, hμ1])
    have h := round32_add_error μ μ (87/1000) (round32 (87/1000)) 0 (2*u32q) (by simp) h87 hfin
    have habs : |μ| + |round32 (87/1000)| ≤ 2 := by rw [abs_of_nonneg hμ0']; linarith [h87abs, hμ1]
    have hmul := mul_le_mul_of_nonneg_left habs u32q_nonneg
    nlinarith [h, hmul, u32q_le_tight, eta32q_le_u32q, u32q_nonneg]
  have hden'0 : 0 < round32 (μ + round32 (87/1000)) := by
    have := abs_le.mp hden; linarith [hμ0, u32q_le_tight]
  have hdenE0 : 0 < μ + 87/1000 := by linarith
  have hdenabs : (1/10 : ℚ) ≤ |round32 (μ + round32 (87/1000))| := by
    rw [abs_of_pos hden'0]; linarith [hμ0, abs_le.mp hden, u32q_le_tight]
  have hdenEabs : (1/10 : ℚ) ≤ |μ + 87/1000| := by rw [abs_of_pos hdenE0]; linarith
  have hD : (1/10 : ℚ) ≤ round32 (μ + round32 (87/1000)) := by
    rw [← abs_of_pos hden'0]; exact hdenabs
  have hquotabs : |s' / round32 (μ + round32 (87/1000))| ≤ 100 := by
    rw [abs_div, abs_of_pos hden'0, div_le_iff₀ hden'0]
    nlinarith [hs'abs, hD]
  have hq : |round32 (s' / round32 (μ + round32 (87/1000))) - scaleE / (μ + 87/1000)| ≤
      9000 * u32q := by
    have hfin : (|s' / round32 (μ + round32 (87/1000))| < magnitudeRat maxFinite + pow2 103) := by
      apply lt_maxMag
      rw [abs_div, abs_of_pos hden'0, div_le_iff₀ hden'0]
      nlinarith [hs'abs, hD]
    have h := round32_div_error scaleE s' (μ + 87/1000) (round32 (μ + round32 (87/1000)))
      (200*u32q) (6*u32q) 10 (1/10) hs hden hs'abs hdenabs hdenEabs (by norm_num) hfin
    have : u32q * (10 / (1/10)) + eta32q +
        (200*u32q / (1/10) + (10 + 200*u32q) * (6*u32q) / ((1/10) * (1/10))) ≤ 9000 * u32q := by
      unfold u32q eta32q pow2; norm_num
    have hm : u32q * |s' / round32 (μ + round32 (87/1000))| ≤ u32q * 100 :=
      mul_le_mul_of_nonneg_left hquotabs u32q_nonneg
    linarith [h, this, hm]
  have hqabs : |round32 (s' / round32 (μ + round32 (87/1000)))| ≤ 100 := by
    have hb := abs_le_of_approx hq (by positivity : (0:ℚ) ≤ scaleE / (μ + 87/1000))
      (by rw [div_le_iff₀ hdenE0]; nlinarith [hscaleE1, hdenE0] : scaleE / (μ + 87/1000) ≤ 90)
      (le_refl (9000 * u32q))
    nlinarith [hb, u32q_le_tight, u32q_nonneg]
  have hfin2 : |1 + round32 (s' / round32 (μ + round32 (87/1000)))| < magnitudeRat maxFinite + pow2 103 :=
    lt_maxMag (by nlinarith [abs_add_le (1:ℚ) (round32 (s' / round32 (μ + round32 (87/1000)))), hqabs])
  have h := round32_add_error 1 1 (scaleE / (μ + 87/1000))
    (round32 (s' / round32 (μ + round32 (87/1000)))) 0 (9000*u32q) (by simp) hq hfin2
  have : u32q * (|(1:ℚ)| + |round32 (s' / round32 (μ + round32 (87/1000)))|) + eta32q +
      (0 + 9000*u32q) ≤ 10000 * u32q := by
    rw [abs_one]
    have hsum : (1:ℚ) + |round32 (s' / round32 (μ + round32 (87/1000)))| ≤ 101 := by linarith [hqabs]
    have hmul := mul_le_mul_of_nonneg_left hsum u32q_nonneg
    nlinarith [hmul, u32q_le_tight, eta32q_le_u32q, u32q_nonneg]
  linarith [h, this]

theorem b_poly_error2 (o o' o2 o2' : ℚ)
    (ho : |o' - o| ≤ 3 * u32q) (ho2 : |o2' - o2| ≤ 9 * u32q)
    (ho'0 : 0 ≤ o') (ho'1 : o' ≤ 1) (ho0 : 0 ≤ o) (ho1 : o ≤ 1)
    (ho20 : 0 ≤ o2) (ho21 : o2 ≤ 1) (ho2'0 : 0 ≤ o2') (ho2'1 : o2' ≤ 1) :
    |round32 (round32 (round32 (17/1000) + round32 (round32 (11/250) * o')) +
        round32 (round32 (61/500) * o2')) - (17/1000 + 11/250 * o + 61/500 * o2)| ≤ 200 * u32q := by
  have hoabs : |o'| ≤ 1 := by rw [abs_of_nonneg ho'0]; exact ho'1
  have ho2abs : |o2'| ≤ 1 := by rw [abs_of_nonneg ho2'0]; exact ho2'1
  have hc1 : |round32 (11/250) - 11/250| ≤ 2 * u32q := by
    have h := round32_lit_error (11/250) (by norm_num) (by norm_num)
    linarith only [h, u32q_nonneg, u32q_le_tight, eta32q_le_u32q]
  have hc1abs : |round32 (11/250)| ≤ 1 :=
    round32_lit_abs (11/250) 1 (by norm_num) (by norm_num) (by linarith only [u32q_le_tight, eta32q_le_u32q, u32q_nonneg])
  have hc2 : |round32 (61/500) - 61/500| ≤ 2 * u32q := by
    have h := round32_lit_error (61/500) (by norm_num) (by norm_num)
    linarith only [h, u32q_nonneg, u32q_le_tight, eta32q_le_u32q]
  have hc2abs : |round32 (61/500)| ≤ 1 :=
    round32_lit_abs (61/500) 1 (by norm_num) (by norm_num) (by linarith only [u32q_le_tight, eta32q_le_u32q, u32q_nonneg])
  have hc0 : |round32 (17/1000) - 17/1000| ≤ 2 * u32q := by
    have h := round32_lit_error (17/1000) (by norm_num) (by norm_num)
    linarith only [h, u32q_nonneg, u32q_le_tight, eta32q_le_u32q]
  have hc0abs : |round32 (17/1000)| ≤ 1 :=
    round32_lit_abs (17/1000) 1 (by norm_num) (by norm_num) (by linarith only [u32q_le_tight, eta32q_le_u32q, u32q_nonneg])
  have hm1 : |round32 (round32 (11/250) * o') - 11/250 * o| ≤ 11 * u32q := by
    have hfin := abs_mul_lt hc1abs hoabs (by norm_num) (by norm_num) (by linarith only [u32q_le_tight])
    have h := round32_mul_error (11/250) (round32 (11/250)) o o' (2*u32q) (3*u32q)
      1 1 hc1 ho hc1abs hoabs hfin
    have : u32q * (1 * 1) + eta32q + (1 * (2*u32q) + (1 + 2*u32q) * (3*u32q)) ≤ 11 * u32q := by
      unfold u32q eta32q pow2; norm_num
    linarith [h, this]
  have hm1abs : |round32 (round32 (11/250) * o')| ≤ 1 := by
    have hb := abs_le_of_approx hm1 (by positivity : (0:ℚ) ≤ 11/250 * o)
      (by linarith only [ho1] : 11/250 * o ≤ 11/250) (le_refl (11 * u32q))
    linarith only [hb, u32q_le_tight, u32q_nonneg]
  have hm2 : |round32 (round32 (61/500) * o2') - 61/500 * o2| ≤ 18 * u32q := by
    have hfin := abs_mul_lt hc2abs ho2abs (by norm_num) (by norm_num) (by linarith only [u32q_le_tight])
    have h := round32_mul_error (61/500) (round32 (61/500)) o2 o2' (2*u32q) (9*u32q)
      1 1 hc2 ho2 hc2abs ho2abs hfin
    have : u32q * (1 * 1) + eta32q + (1 * (2*u32q) + (1 + 2*u32q) * (9*u32q)) ≤ 18 * u32q := by
      unfold u32q eta32q pow2; norm_num
    linarith [h, this]
  have hm2abs : |round32 (round32 (61/500) * o2')| ≤ 1 := by
    have hb := abs_le_of_approx hm2 (by positivity : (0:ℚ) ≤ 61/500 * o2)
      (by linarith only [ho21] : 61/500 * o2 ≤ 61/500) (le_refl (18 * u32q))
    linarith only [hb, u32q_le_tight, u32q_nonneg]
  have hs : |round32 (round32 (17/1000) + round32 (round32 (11/250) * o')) -
      (17/1000 + 11/250 * o)| ≤ 18 * u32q := by
    have hfin : |round32 (17/1000) + round32 (round32 (11/250) * o')| <
        magnitudeRat maxFinite + pow2 103 :=
      lt_maxMag (by nlinarith [abs_add_le (round32 (17/1000)) (round32 (round32 (11/250) * o')),
        hc0abs, hm1abs])
    have h := round32_add_error (17/1000) (round32 (17/1000)) (11/250 * o)
      (round32 (round32 (11/250) * o')) (2*u32q) (11*u32q) hc0 hm1 hfin
    have habs : |round32 (17/1000)| + |round32 (round32 (11/250) * o')| ≤ 2 := by linarith [hc0abs, hm1abs]
    have hmul := mul_le_mul_of_nonneg_left habs u32q_nonneg
    nlinarith [h, hmul, u32q_le_tight, eta32q_le_u32q, u32q_nonneg]
  have hfin : |round32 (round32 (17/1000) + round32 (round32 (11/250) * o')) +
      round32 (round32 (61/500) * o2')| < magnitudeRat maxFinite + pow2 103 :=
    lt_maxMag (by
      have htri := abs_add_le (round32 (round32 (17/1000) + round32 (round32 (11/250) * o')))
        (round32 (round32 (61/500) * o2'))
      have h2 : |round32 (round32 (17/1000) + round32 (round32 (11/250) * o'))| ≤ 2 := by
        have hb := abs_le_of_approx hs (by positivity : (0:ℚ) ≤ 17/1000 + 11/250 * o)
          (by nlinarith [ho1] : 17/1000 + 11/250 * o ≤ 1) (le_refl (18 * u32q))
        nlinarith [hb, u32q_le_tight, u32q_nonneg]
      linarith [htri, h2, hm2abs])
  have h := round32_add_error (17/1000 + 11/250 * o)
    (round32 (round32 (17/1000) + round32 (round32 (11/250) * o')))
    (61/500 * o2) (round32 (round32 (61/500) * o2')) (18*u32q) (18*u32q) hs hm2 hfin
  have h1 : |round32 (round32 (17/1000) + round32 (round32 (11/250) * o'))| ≤ 2 := by
    have hb := abs_le_of_approx hs (by positivity : (0:ℚ) ≤ 17/1000 + 11/250 * o)
      (by nlinarith [ho1] : 17/1000 + 11/250 * o ≤ 1) (le_refl (18 * u32q))
    nlinarith [hb, u32q_le_tight, u32q_nonneg]
  have hsum : |round32 (round32 (17/1000) + round32 (round32 (11/250) * o'))| +
      |round32 (round32 (61/500) * o2')| ≤ 3 := by linarith [h1, hm2abs]
  have hmul := mul_le_mul_of_nonneg_left hsum u32q_nonneg
  nlinarith [h, hmul, u32q_le_tight, eta32q_le_u32q, u32q_nonneg]

theorem b_num_error2 (o o' o2 o2' : ℚ)
    (ho : |o' - o| ≤ 3 * u32q) (ho2 : |o2' - o2| ≤ 9 * u32q)
    (ho'0 : 0 ≤ o') (ho'1 : o' ≤ 1) (ho0 : 0 ≤ o) (ho1 : o ≤ 1)
    (ho20 : 0 ≤ o2) (ho21 : o2 ≤ 1) (ho2'0 : 0 ≤ o2') (ho2'1 : o2' ≤ 1) :
    |round32 (round32 (round32 (round32 (29/25) * o2') * o2') * o') - 29/25 * o2 ^ 2 * o| ≤ 3000 * u32q := by
  have hoabs : |o'| ≤ 1 := by rw [abs_of_nonneg ho'0]; exact ho'1
  have ho2abs : |o2'| ≤ 1 := by rw [abs_of_nonneg ho2'0]; exact ho2'1
  have hc : |round32 (29/25) - 29/25| ≤ 3 * u32q := by
    have h := round32_lit_error (29/25) (by norm_num) (by norm_num)
    nlinarith [h, u32q_nonneg, u32q_le_tight, eta32q_le_u32q]
  have hcabs : |round32 (29/25)| ≤ 2 :=
    round32_lit_abs (29/25) 2 (by norm_num) (by norm_num) (by nlinarith [u32q_le_tight, eta32q_le_u32q, u32q_nonneg])
  have ha1 : |round32 (round32 (29/25) * o2') - 29/25 * o2| ≤ 40 * u32q := by
    have hfin := abs_mul_lt hcabs ho2abs (by norm_num) (by norm_num) (by nlinarith [u32q_le_tight])
    have h := round32_mul_error (29/25) (round32 (29/25)) o2 o2' (3*u32q) (9*u32q)
      2 1 hc ho2 hcabs ho2abs hfin
    have : u32q * (2 * 1) + eta32q + (1 * (3*u32q) + (2 + 3*u32q) * (9*u32q)) ≤ 40 * u32q := by
      unfold u32q eta32q pow2; norm_num
    linarith [h, this]
  have ha1abs : |round32 (round32 (29/25) * o2')| ≤ 3 := by
    have hb := abs_le_of_approx ha1 (by positivity : (0:ℚ) ≤ 29/25 * o2)
      (by nlinarith [ho21] : 29/25 * o2 ≤ 29/25) (le_refl (40 * u32q))
    nlinarith [hb, u32q_le_tight, u32q_nonneg]
  have ha2 : |round32 (round32 (round32 (29/25) * o2') * o2') - 29/25 * o2 ^ 2| ≤ 300 * u32q := by
    have hfin := abs_mul_lt ha1abs ho2abs (by norm_num) (by norm_num) (by nlinarith [u32q_le_tight])
    have h := round32_mul_error (29/25 * o2) (round32 (round32 (29/25) * o2')) o2 o2'
      (40*u32q) (9*u32q) 3 1 ha1 ho2 ha1abs ho2abs hfin
    have hpe : 29/25 * o2 * o2 = 29/25 * o2 ^ 2 := by ring
    have : u32q * (3 * 1) + eta32q + (1 * (40*u32q) + (3 + 40*u32q) * (9*u32q)) ≤ 300 * u32q := by
      unfold u32q eta32q pow2; norm_num
    rw [hpe] at h
    linarith [h, this]
  have ha2abs : |round32 (round32 (round32 (29/25) * o2') * o2')| ≤ 3 := by
    have hb := abs_le_of_approx ha2 (by positivity : (0:ℚ) ≤ 29/25 * o2 ^ 2)
      (by nlinarith [ho21, ho20] : 29/25 * o2 ^ 2 ≤ 29/25) (le_refl (300 * u32q))
    nlinarith [hb, u32q_le_tight, u32q_nonneg]
  have hfin := abs_mul_lt ha2abs hoabs (by norm_num) (by norm_num) (by nlinarith [u32q_le_tight])
  have h := round32_mul_error (29/25 * o2 ^ 2) (round32 (round32 (round32 (29/25) * o2') * o2'))
    o o' (300*u32q) (3*u32q) 3 1 ha2 ho ha2abs hoabs hfin
  have : u32q * (3 * 1) + eta32q + (1 * (300*u32q) + (3 + 300*u32q) * (3*u32q)) ≤ 3000 * u32q := by
    unfold u32q eta32q pow2; norm_num
  linarith [h, this]

theorem b_scale_error2 (α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |round32 (round32 (round32 (37/50) * α) + round32 (round32 (round32 (77/10) * α) * α)) -
      (37/50 * α + 77/10 * α ^ 2)| ≤ 200 * u32q := by
  have hαabs : |α| ≤ 1 := by rw [abs_of_nonneg hα0]; exact hα1
  have hc1 : |round32 (37/50) - 37/50| ≤ 2 * u32q := by
    have h := round32_lit_error (37/50) (by norm_num) (by norm_num)
    nlinarith [h, u32q_nonneg, u32q_le_tight, eta32q_le_u32q]
  have hc1abs : |round32 (37/50)| ≤ 1 :=
    round32_lit_abs (37/50) 1 (by norm_num) (by norm_num) (by nlinarith [u32q_le_tight, eta32q_le_u32q, u32q_nonneg])
  have hc2 : |round32 (77/10) - 77/10| ≤ 9 * u32q := by
    have h := round32_lit_error (77/10) (by norm_num) (by norm_num)
    nlinarith [h, u32q_nonneg, u32q_le_tight, eta32q_le_u32q]
  have hc2abs : |round32 (77/10)| ≤ 8 :=
    round32_lit_abs (77/10) 8 (by norm_num) (by norm_num) (by nlinarith [u32q_le_tight, eta32q_le_u32q, u32q_nonneg])
  have ht1 : |round32 (round32 (37/50) * α) - 37/50 * α| ≤ 5 * u32q := by
    have hfin := abs_mul_lt hc1abs hαabs (by norm_num) (by norm_num) (by nlinarith [u32q_le_tight])
    have h := round32_mul_error (37/50) (round32 (37/50)) α α (2*u32q) 0
      1 1 hc1 (by simp) hc1abs hαabs hfin
    have : u32q * (1 * 1) + eta32q + (1 * (2*u32q) + (1 + 2*u32q) * 0) ≤ 5 * u32q := by
      unfold u32q eta32q pow2; norm_num
    linarith [h, this]
  have ht1abs : |round32 (round32 (37/50) * α)| ≤ 1 := by
    have hb := abs_le_of_approx ht1 (by positivity : (0:ℚ) ≤ 37/50 * α)
      (by nlinarith [hα1] : 37/50 * α ≤ 37/50) (le_refl (5 * u32q))
    nlinarith [hb, u32q_le_tight, u32q_nonneg]
  have ht2 : |round32 (round32 (77/10) * α) - 77/10 * α| ≤ 20 * u32q := by
    have hfin := abs_mul_lt hc2abs hαabs (by norm_num) (by norm_num) (by nlinarith [u32q_le_tight])
    have h := round32_mul_error (77/10) (round32 (77/10)) α α (9*u32q) 0
      8 1 hc2 (by simp) hc2abs hαabs hfin
    have : u32q * (8 * 1) + eta32q + (1 * (9*u32q) + (8 + 9*u32q) * 0) ≤ 20 * u32q := by
      unfold u32q eta32q pow2; norm_num
    linarith [h, this]
  have ht2abs : |round32 (round32 (77/10) * α)| ≤ 8 := by
    have hb := abs_le_of_approx ht2 (by positivity : (0:ℚ) ≤ 77/10 * α)
      (by nlinarith [hα1] : 77/10 * α ≤ 77/10) (le_refl (20 * u32q))
    nlinarith [hb, u32q_le_tight, u32q_nonneg]
  have ht3 : |round32 (round32 (round32 (77/10) * α) * α) - 77/10 * α ^ 2| ≤ 80 * u32q := by
    have hfin := abs_mul_lt ht2abs hαabs (by norm_num) (by norm_num) (by nlinarith [u32q_le_tight])
    have h := round32_mul_error (77/10 * α) (round32 (round32 (77/10) * α)) α α
      (20*u32q) 0 8 1 ht2 (by simp) ht2abs hαabs hfin
    have hpe : 77/10 * α * α = 77/10 * α ^ 2 := by ring
    have : u32q * (8 * 1) + eta32q + (1 * (20*u32q) + (8 + 20*u32q) * 0) ≤ 80 * u32q := by
      unfold u32q eta32q pow2; norm_num
    rw [hpe] at h
    linarith [h, this]
  have ht3abs : |round32 (round32 (round32 (77/10) * α) * α)| ≤ 8 := by
    have hb := abs_le_of_approx ht3 (by positivity : (0:ℚ) ≤ 77/10 * α ^ 2)
      (by nlinarith [hα1] : 77/10 * α ^ 2 ≤ 77/10) (le_refl (80 * u32q))
    nlinarith [hb, u32q_le_tight, u32q_nonneg]
  have hfin : (|round32 (round32 (37/50) * α) + round32 (round32 (round32 (77/10) * α) * α)| <
      magnitudeRat maxFinite + pow2 103) := by
    have htri := abs_add_le (round32 (round32 (37/50) * α))
      (round32 (round32 (round32 (77/10) * α) * α))
    exact lt_maxMag (by linarith [htri, ht1abs, ht3abs])
  have h := round32_add_error (37/50 * α) (round32 (round32 (37/50) * α))
    (77/10 * α ^ 2) (round32 (round32 (round32 (77/10) * α) * α))
    (5*u32q) (80*u32q) ht1 ht3 hfin
  have hsum : |round32 (round32 (37/50) * α)| +
      |round32 (round32 (round32 (77/10) * α) * α)| ≤ 9 := by linarith [ht1abs, ht3abs]
  have hmul := mul_le_mul_of_nonneg_left hsum u32q_nonneg
  nlinarith [h, hmul, u32q_le_tight, eta32q_le_u32q, u32q_nonneg]


theorem bRaw32_error2 (α μ : ℚ) (hα0 : 1/64 ≤ α) (hα1 : α ≤ 1)
    (hμ0 : 1/64 ≤ μ) (hμ1 : μ ≤ 1) :
    |bRaw32 α μ - bCornerQ μ α μ| ≤ 200000 * u32q := by
  unfold bRaw32 bCornerQ
  dsimp only
  have hμ0' : 0 ≤ μ := by linarith
  have hα0' : 0 ≤ α := by linarith
  have hαabs : |α| ≤ 1 := by rw [abs_of_nonneg hα0']; exact hα1
  set o := 1 - μ with ho_def
  have ho0 : 0 ≤ o := by rw [ho_def]; linarith
  have ho1 : o ≤ 1 := by rw [ho_def]; linarith
  set o2 := o ^ 2 with ho2_def
  have ho20 : 0 ≤ o2 := by rw [ho2_def]; exact sq_nonneg _
  have ho21 : o2 ≤ 1 := by rw [ho2_def]; nlinarith only [ho0, ho1]
  set o' := round32 o with ho'_def
  have ho'0 : 0 ≤ o' := by rw [ho'_def]; exact round32_nonneg ho0 (by linarith)
  have ho'1 : o' ≤ 1 := by rw [ho'_def]; exact (round32_unit ho0 ho1).2
  have ho_err : |o' - o| ≤ 3 * u32q := by
    rw [ho'_def, ho_def]
    have hfin : |1 - μ| < magnitudeRat maxFinite + pow2 103 :=
      lt_maxMag (by rw [abs_of_nonneg ho0]; linarith)
    have h := round32_sub_error 1 1 μ μ 0 0 (by simp) (by simp) hfin
    have h' : |round32 (1 - μ) - (1 - μ)| ≤ u32q * (|(1:ℚ)| + |μ|) + eta32q := by
      have h2 := h; rw [zero_add] at h2; simpa using h2
    have hμabs : |μ| ≤ 1 := by rw [abs_of_nonneg hμ0']; exact hμ1
    have habs : |(1:ℚ)| + |μ| ≤ 2 := by rw [abs_one]; linarith
    have hmul := mul_le_mul_of_nonneg_left habs u32q_nonneg
    have hconst : u32q * 2 + eta32q ≤ 3 * u32q := by unfold u32q eta32q pow2; norm_num
    linarith [h', hmul, hconst]
  set o2' := round32 (o' * o') with ho2'_def
  have ho2'0 : 0 ≤ o2' := by rw [ho2'_def]; exact round32_nonneg (by positivity) (by nlinarith [ho'1])
  have ho2'1 : o2' ≤ 1 := by rw [ho2'_def]; exact (round32_unit (by positivity) (by nlinarith [ho'1])).2
  have ho2_err : |o2' - o2| ≤ 9 * u32q := by
    rw [ho2'_def, ho2_def]
    have h := round32_sq_error ho_err ho'0 ho'1 ho0 ho1
    refine h.trans ?_
    linarith only [u32q_nonneg, u32q_le_tight, eta32q_le_u32q, u32q_sq_le,
      mul_nonneg u32q_nonneg u32q_nonneg, mul_nonneg u32q_nonneg eta32q_nonneg]
  -- poly
  set poly' := round32 (round32 (round32 (17/1000) + round32 (round32 (11/250) * o')) +
      round32 (round32 (61/500) * o2')) with hpoly'_def
  set polyE := 17/1000 + 11/250 * o + 61/500 * o2 with hpolyE_def
  have hpoly : |poly' - polyE| ≤ 200 * u32q := by
    rw [hpoly'_def, hpolyE_def]
    exact b_poly_error2 o o' o2 o2' ho_err ho2_err ho'0 ho'1 ho0 ho1 ho20 ho21 ho2'0 ho2'1
  have hpolyabs : |poly'| ≤ 3 := by
    have h0 : 0 ≤ polyE := by rw [hpolyE_def]; positivity
    have h1 : polyE ≤ 2 := by rw [hpolyE_def]; nlinarith [ho0, ho1]
    have hK : 200 * u32q ≤ 1 := by unfold u32q pow2; norm_num
    have := abs_le_of_approx hpoly h0 h1 hK; linarith
  -- num
  set num' := round32 (round32 (round32 (round32 (29/25) * o2') * o2') * o') with hnum'_def
  set numE := 29/25 * o2 ^ 2 * o with hnumE_def
  have hnum : |num' - numE| ≤ 3000 * u32q := by
    rw [hnum'_def, hnumE_def]
    exact b_num_error2 o o' o2 o2' ho_err ho2_err ho'0 ho'1 ho0 ho1 ho20 ho21 ho2'0 ho2'1
  have hnumE0 : 0 ≤ numE := by rw [hnumE_def]; positivity
  have hnumE1 : numE ≤ 2 := by rw [hnumE_def]; nlinarith [ho0, ho1]
  have hnumabs : |num'| ≤ 3 := by
    have hK : 3000 * u32q ≤ 1 := by unfold u32q pow2; norm_num
    have := abs_le_of_approx hnum hnumE0 hnumE1 hK; linarith
  -- scale
  set sc' := round32 (round32 (round32 (37/50) * α) + round32 (round32 (round32 (77/10) * α) * α))
    with hsc'_def
  set scE := 37/50 * α + 77/10 * α ^ 2 with hscE_def
  have hscale : |sc' - scE| ≤ 200 * u32q := by
    rw [hsc'_def, hscE_def]
    exact b_scale_error2 α hα0' hα1
  have hscE0 : 0 ≤ scE := by rw [hscE_def]; positivity
  have hscE1 : scE ≤ 9 := by rw [hscE_def]; nlinarith [hα0', hα1]
  have hsc'abs : |sc'| ≤ 10 := by
    have hK : 200 * u32q ≤ 1 := by unfold u32q pow2; norm_num
    have := abs_le_of_approx hscale hscE0 hscE1 hK; linarith
  -- denom
  set den' := round32 (1 + round32 (sc' / round32 (μ + round32 (87/1000)))) with hden'_def
  set denE := 1 + scE / (μ + 87/1000) with hdenE_def
  have hden : |den' - denE| ≤ 10000 * u32q := by
    rw [hden'_def, hdenE_def]
    exact b_denom_error2 μ hμ0 hμ1 scE hscE0 hscE1 sc' hscale hsc'abs
  have hdenE0 : 0 < denE := by rw [hdenE_def]; positivity
  have hdenE1 : 1 ≤ denE := by
    rw [hdenE_def]
    have hq : 0 ≤ scE / (μ + 87/1000) := div_nonneg hscE0 (by linarith)
    linarith
  have hdenabs : (1/2 : ℚ) ≤ |den'| := by
    have hd'0 : 0 < den' := by
      have hb := abs_le.mp hden
      have hu1 : 10000 * u32q ≤ 1/2 := by unfold u32q pow2; norm_num
      linarith [hb.1, hdenE1, hu1]
    rw [abs_of_pos hd'0]
    have hb := abs_le.mp hden
    have hu1 : 10000 * u32q ≤ 1/2 := by unfold u32q pow2; norm_num
    linarith [hb.1, hdenE1, hu1]
  -- quotient
  set quo' := round32 (num' / den') with hquo'_def
  set quoE := numE / denE with hquoE_def
  have hquot : |quo' - quoE| ≤ 150000 * u32q := by
    rw [hquo'_def, hquoE_def]
    have hd'0 : 0 < den' := by
      have hb := abs_le.mp hden
      have hu1 : 10000 * u32q ≤ 1/2 := by unfold u32q pow2; norm_num
      linarith [hb.1, hdenE1, hu1]
    have hdhalf : (1/2 : ℚ) ≤ den' := by rw [← abs_of_pos hd'0]; exact hdenabs
    have hfin : (|num' / den'| < magnitudeRat maxFinite + pow2 103) := by
      apply lt_maxMag
      rw [abs_div, abs_of_pos hd'0, div_le_iff₀ hd'0]
      nlinarith [hnumabs, hdhalf]
    have h := round32_div_error numE num' denE den' (3000*u32q) (10000*u32q) 3 (1/2)
      hnum hden hnumabs hdenabs (by rw [abs_of_pos hdenE0]; linarith [hdenE1]) (by norm_num) hfin
    have hconst : u32q * (3 / (1/2)) + eta32q +
        (3000*u32q / (1/2) + (3 + 3000*u32q) * (10000*u32q) / ((1/2) * (1/2))) ≤ 150000 * u32q := by
      unfold u32q eta32q pow2; norm_num
    linarith [h, hconst]
  have hquoabs : |quo'| ≤ 3 := by
    have hb := abs_le.mp hquot
    have h2 : quoE ≤ 2 := by
      rw [hquoE_def, div_le_iff₀ hdenE0]
      have hdenEpos : 0 ≤ denE := le_trans zero_le_one hdenE1
      nlinarith [hnumE1, hdenE1]
    have hu1 : 150000 * u32q ≤ 1 := by unfold u32q pow2; norm_num
    have hquoE0 : 0 ≤ quoE := by rw [hquoE_def]; positivity
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2, h2, hquoE0, hu1]
  -- final
  have hfin : (|poly' + quo'| < magnitudeRat maxFinite + pow2 103) := by
    apply lt_maxMag
    have htri := abs_add_le poly' quo'
    linarith [htri, hpolyabs, hquoabs]
  have h := round32_add_error polyE poly' quoE quo' (200*u32q) (150000*u32q) hpoly hquot hfin
  have hsum : |poly'| + |quo'| ≤ 6 := by linarith [hpolyabs, hquoabs]
  have hmul := mul_le_mul_of_nonneg_left hsum u32q_nonneg
  have hgoal : polyE + (29/25 * o ^ 5) / (1 + scE / (μ + 87/1000)) = polyE + quoE := by
    rw [hquoE_def, hnumE_def, hdenE_def, hscE_def]
    congr 1
    rw [ho2_def]; ring
  rw [hgoal]
  have hsum2 : u32q * (|poly'| + |quo'|) ≤ 6 * u32q := by
    rw [show (6:ℚ) * u32q = u32q * 6 from by ring]
    exact mul_le_mul_of_nonneg_left hsum u32q_nonneg
  have hbnd : u32q * (|poly'| + |quo'|) + eta32q + (200*u32q + 150000*u32q) ≤ 200000 * u32q := by
    have hu : u32q ≤ 1/100000 := u32q_le_tight
    have he : eta32q ≤ u32q := eta32q_le_u32q
    nlinarith [hsum2, hu, he, u32q_nonneg]
  linarith [h, hbnd]

end MtlxSpec.LightBsdf
