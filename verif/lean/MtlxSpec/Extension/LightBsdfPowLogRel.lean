import MtlxSpec.Extension.LightBsdfPowLog

/-! EXT-SUPPORT: EXT-003 — relative error of the walk's `log2` of the mantissa.

`log2Frac_error` bounds the rounded `log2` by an absolute `6 u`. For a mantissa on the binary32
grid the error is proportional to `|s|`, `s = (M-1)/(M+1)`: near `M = 1` the numerator and the
quotient have relative errors only, so `log2Frac M` is accurate in the relative sense. -/
namespace MtlxSpec.LightBsdf.Pow
open MtlxSpec.Binary32 MtlxSpec.VerifiedTrig

private theorem eta_tiny : eta32q ≤ u32q * u32q / 1000000 := by
  unfold eta32q u32q pow2; norm_num

private theorem eta_small2 : eta32q ≤ u32q / 1000 := by unfold eta32q u32q pow2; norm_num

private theorem ln2A : (6931 : ℚ) / 10000 < ln2Approx ∧ ln2Approx < 6932 / 10000 := by
  norm_num [ln2Approx]

private theorem u24 : u32q = 1 / 2 ^ 24 := by unfold u32q pow2; norm_num

/-- On the binary32 grid, `M ≠ 1` keeps `|s|` away from zero: `|s| ≥ 2^-24 / 3`. -/
theorem s_lower_of_grid (M : ℚ) (h1 : 7 / 10 ≤ M) (h2 : M ≤ 3 / 2)
    (hg : ∃ k : ℤ, M = (k : ℚ) / 2 ^ 24) (hM : M ≠ 1) :
    u32q / 3 ≤ |(M - 1) / (M + 1)| := by
  have hu := u32q_nonneg
  have hM1 : (0 : ℚ) < M + 1 := by linarith
  obtain ⟨k, hk⟩ := hg
  have hz : (k - 2 ^ 24 : ℤ) ≠ 0 := by
    intro h
    apply hM
    have : (k : ℚ) = 2 ^ 24 := by exact_mod_cast (sub_eq_zero.1 h)
    rw [hk, this]; norm_num
  have hone : (1 : ℚ) ≤ |((k - 2 ^ 24 : ℤ) : ℚ)| := by exact_mod_cast Int.one_le_abs hz
  have hM1abs : u32q ≤ |M - 1| := by
    have : M - 1 = ((k - 2 ^ 24 : ℤ) : ℚ) / 2 ^ 24 := by rw [hk]; push_cast; ring
    rw [this, abs_div, u24]
    have : |(2 : ℚ) ^ 24| = 2 ^ 24 := abs_of_pos (by positivity)
    rw [this]
    exact div_le_div_of_nonneg_right hone (by positivity)
  rw [abs_div, abs_of_pos hM1, le_div_iff₀ hM1]
  have h5 : M + 1 ≤ 5 / 2 := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ u32q / 3)
  linarith only [h6, hM1abs, hu]

set_option maxHeartbeats 8000000 in
/-- **Relative error of the rounded `log2` of the mantissa.** For `M ∈ [7/10, 3/2]` on the grid of
multiples of `2^-24` (every binary32 mantissa of `lb_log2`), `log2Frac M` is within `21 · 2^-24 · |s|`
of the polynomial value `s · P(s²)`, `s = (M-1)/(M+1)`. -/
theorem log2Frac_rel_error (M : ℚ) (h1 : 7 / 10 ≤ M) (h2 : M ≤ 3 / 2)
    (hg : ∃ k : ℤ, M = (k : ℚ) / 2 ^ 24) :
    |log2Frac M - logExactVal M| ≤ 21 * u32q * |(M - 1) / (M + 1)| := by
  have hu := u32q_nonneg
  have hu1 := u32q_le
  have hu7 : u32q ≤ 1 / 10000000 := by unfold u32q pow2; norm_num
  have hη := eta32q_nonneg
  have hηs := eta_small2
  have hηt := eta_tiny
  have hM1 : (0 : ℚ) < M + 1 := by linarith
  set s : ℚ := (M - 1) / (M + 1) with hs
  have hs5 : |s| ≤ 1 / 5 := by
    rw [abs_le]; constructor
    · rw [hs, le_div_iff₀ hM1]; linarith
    · rw [hs, div_le_iff₀ hM1]; linarith
  by_cases hM : M = 1
  · have hz0 : round32 0 = 0 := by rw [round32, roundRat_value_zero]
    subst hM
    have e1 : log2Frac 1 = 0 := by
      simp [log2Frac, hz0]
    have e2 : logExactVal 1 = 0 := by simp [logExactVal]
    rw [e1, e2, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hu) (abs_nonneg _)
  obtain ⟨k, hk⟩ := hg
  have hz : (k - 2 ^ 24 : ℤ) ≠ 0 := by
    intro h
    apply hM
    have : (k : ℚ) = 2 ^ 24 := by exact_mod_cast (sub_eq_zero.1 h)
    rw [hk, this]; norm_num
  have hone : (1 : ℚ) ≤ |((k - 2 ^ 24 : ℤ) : ℚ)| := by exact_mod_cast Int.one_le_abs hz
  have hM1abs : u32q ≤ |M - 1| := by
    have : M - 1 = ((k - 2 ^ 24 : ℤ) : ℚ) / 2 ^ 24 := by rw [hk]; push_cast; ring
    rw [this, abs_div, u24]
    have : |(2 : ℚ) ^ 24| = 2 ^ 24 := abs_of_pos (by positivity)
    rw [this]
    exact div_le_div_of_nonneg_right hone (by positivity)
  have hsabs : u32q / 3 ≤ |s| := by
    rw [hs, abs_div, abs_of_pos hM1, le_div_iff₀ hM1]
    nlinarith
  -- numerator and denominator, relative errors
  have hn := round32_error (M - 1) (lt_maxMag (by rw [abs_le]; constructor <;> linarith))
  set n := round32 (M - 1) with hndef
  have en : |n - (M - 1)| ≤ 1001 / 1000 * u32q * |M - 1| := by
    have h5 := mul_le_mul_of_nonneg_left hM1abs hu
    linarith only [hn, hηt, h5, mul_nonneg hu (abs_nonneg (M - 1))]
  have hd := round32_error (M + 1) (lt_maxMag (by rw [abs_le]; constructor <;> linarith))
  set d := round32 (M + 1) with hddef
  have ed : |d - (M + 1)| ≤ 1001 / 1000 * u32q * (M + 1) := by
    rw [abs_of_pos hM1] at hd
    have h5 := mul_le_mul_of_nonneg_left hu1 hu
    have h6 : u32q * 1 ≤ u32q * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hu
    linarith only [hd, hηt, h5, h6, hu]
  have hdpos : (999 / 1000 : ℚ) * (M + 1) ≤ d := by
    have h3 := (abs_le.1 ed).1
    have h4 : u32q * (M + 1) ≤ 1 / 10000000 * (M + 1) := mul_le_mul_of_nonneg_right hu7 hM1.le
    linarith only [h3, h4, hM1]
  have hd0 : 0 < d := by linarith only [hdpos, hM1]
  -- the quotient, relative
  have hnd : |n / d - s| ≤ 2005 / 1000 * u32q * |s| := by
    have key : n / d - s = ((n - (M - 1)) * (M + 1) - (M - 1) * (d - (M + 1))) / (d * (M + 1)) := by
      rw [hs]; field_simp; ring
    rw [key, abs_div, abs_of_pos (mul_pos hd0 hM1), div_le_iff₀ (mul_pos hd0 hM1)]
    have h3 : |(n - (M - 1)) * (M + 1) - (M - 1) * (d - (M + 1))| ≤
        1001 / 1000 * u32q * |M - 1| * (M + 1) + |M - 1| * (1001 / 1000 * u32q * (M + 1)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hM1]
      exact add_le_add (mul_le_mul_of_nonneg_right en hM1.le) (mul_le_mul_of_nonneg_left ed (abs_nonneg _))
    refine h3.trans ?_
    have hsM : |s| * (M + 1) = |M - 1| := by
      rw [hs, abs_div, abs_of_pos hM1]; field_simp
    rw [← hsM]
    have h8 : 999 / 1000 * (M + 1) * (M + 1) ≤ d * (M + 1) := mul_le_mul_of_nonneg_right hdpos hM1.le
    have h9 := mul_nonneg (mul_nonneg hu (abs_nonneg s)) (sub_nonneg.2 h8)
    nlinarith [h9, mul_nonneg (mul_nonneg hu (abs_nonneg s)) (mul_pos hM1 hM1).le]
  have hndabs : |n / d| ≤ 1003 / 1000 * |s| := by
    have := abs_sub_abs_le_abs_sub (n / d) s
    have h5 : 2005 / 1000 * u32q * |s| ≤ 3 / 1000 * |s| := by
      have : 2005 / 1000 * u32q ≤ 3 / 1000 := by linarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    linarith
  have hq := round32_error (n / d) (lt_maxMag (by
    rw [abs_div]; have := abs_nonneg s
    have : |n| / |d| ≤ 1 := by
      rw [← abs_div]; linarith
    linarith))
  set sq := round32 (n / d) with hsq
  have heta_s : eta32q ≤ u32q / 1000 * |s| := by
    have : u32q * u32q / 1000000 ≤ u32q / 1000 * |s| := by
      have h5 := mul_le_mul_of_nonneg_left hsabs (by positivity : 0 ≤ u32q / 1000)
      have h6 := mul_nonneg hu hu
      linarith only [h5, h6]
    linarith
  have es : |sq - s| ≤ 301 / 100 * u32q * |s| := by
    have h4 : |sq - n / d| ≤ 1003 / 1000 * u32q * |s| + eta32q := by
      have := mul_le_mul_of_nonneg_left hndabs hu
      linarith
    have h5 := abs_sub_le sq (n / d) s
    linarith only [h4, hnd, h5, heta_s, mul_nonneg hu (abs_nonneg s)]
  have es' : |sq - s| ≤ 11 * u32q / 10 := by
    have : 301 / 100 * u32q * |s| ≤ 301 / 100 * u32q * (1 / 5) :=
      mul_le_mul_of_nonneg_left hs5 (by positivity)
    linarith
  have hsqb : |sq| ≤ 202 / 1000 := by
    have := abs_sub_abs_le_abs_sub sq s; linarith
  have hη1 : eta32q ≤ 1 / 1000 := by linarith
  have x1 : u32q * u32q ≤ u32q / 1000 := by
    have := mul_le_mul_of_nonneg_left hu1 hu; linarith only [this]
  have x2 : u32q * eta32q ≤ u32q / 1000 := by
    have := mul_le_mul_of_nonneg_left hη1 hu; linarith only [this]
  have x3 : eta32q * eta32q ≤ u32q / 1000 := by
    have := mul_le_mul_of_nonneg_left hη1 hη; linarith only [this, hηs, hu]
  -- square
  have hz := round32_mul_error s sq s sq (11 * u32q / 10) (11 * u32q / 10) (202 / 1000)
    (202 / 1000) es' es' hsqb hsqb (lt_maxMag (by
      rw [abs_mul]; nlinarith only [abs_nonneg sq, hsqb]))
  set z := round32 (sq * sq) with hzdef
  have ez : |z - s * s| ≤ u32q / 2 := by
    have : u32q * (202 / 1000 * (202 / 1000)) + eta32q +
        (202 / 1000 * (11 * u32q / 10) + (202 / 1000 + 11 * u32q / 10) * (11 * u32q / 10))
        ≤ u32q / 2 := by ring_nf; linarith
    linarith
  have hss : |s * s| ≤ 1 / 25 := by
    rw [abs_mul]; nlinarith only [abs_nonneg s, hs5]
  have hzb : |z| ≤ 1 / 20 := by
    have := abs_sub_abs_le_abs_sub z (s * s); linarith
  -- polynomial
  have hrh := rh_error z (1 / 20) 3 (4 * u32q) hzb (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num; linarith) (by linarith) logCoefs logCoefs_exact
  have hnear : Near (3 * u32q + eta32q) logCoefs logExact := by
    have c3 : ∀ c ∈ logExact, |c| ≤ 3 := by
      intro c hc
      have := ln2A
      have hl0 : 0 < ln2Approx := by linarith
      have h2a : 0 < 2 / ln2Approx := by positivity
      have key : 2 / ln2Approx ≤ 3 := by rw [div_le_iff₀ hl0]; linarith
      simp only [logExact, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · rw [abs_of_pos h2a]; exact key
      all_goals
        rw [abs_of_pos (div_pos h2a (by norm_num))]
        exact (div_le_self h2a.le (by norm_num)).trans key
    have each : ∀ c ∈ logExact, |round32 c - c| ≤ 3 * u32q + eta32q := by
      intro c hc
      have h3 := c3 c hc
      have := round32_error c (lt_maxMag (h3.trans (by norm_num)))
      have := mul_le_mul_of_nonneg_left h3 u32q_nonneg
      linarith
    simp only [logCoefs, logExact] at each ⊢
    refine Near.cons ?_ (Near.cons ?_ (Near.cons ?_ (Near.cons ?_ (Near.cons ?_ Near.nil)))) <;>
      exact each _ (by simp [logExact])
  have hnear' := hornerQ_near z (1 / 20) (3 * u32q + eta32q) hzb (by norm_num) (by norm_num)
    (by linarith) hnear
  have hlip := hornerQ_lipschitz logExact z (s * s) (1 / 20) (by norm_num) hzb
    (by linarith)
  have hbud : derivativeBudget logExact (1 / 20) ≤ 6 / 5 := by
    have := ln2A
    have hl0 : 0 < ln2Approx := by linarith
    have hq0 : 0 < 2 / ln2Approx := by positivity
    have hq1 : 2 / ln2Approx ≤ 289 / 100 := by rw [div_le_iff₀ hl0]; linarith
    have e : ∀ k : ℚ, 0 < k → |2 / ln2Approx / k| = 2 / ln2Approx / k :=
      fun k hk => abs_of_pos (div_pos hq0 hk)
    simp only [derivativeBudget, absoluteBudget, logExact]
    rw [e 3 (by norm_num), e 5 (by norm_num), e 7 (by norm_num), e 9 (by norm_num)]
    linarith
  have hPerr : |rh logCoefs z - hornerQ logExact (s * s)| ≤ 78 * u32q / 10 := by
    have a1 : |hornerQ logCoefs z - hornerQ logExact z| ≤ (3 * u32q + eta32q) / (1 - 1 / 20) := hnear'
    have a2 : |hornerQ logExact z - hornerQ logExact (s * s)| ≤ 6 / 5 * (u32q / 2) := by
      refine hlip.trans ?_
      exact mul_le_mul hbud ez (abs_nonneg _) (by norm_num)
    have a3 := abs_sub_le (rh logCoefs z) (hornerQ logCoefs z) (hornerQ logExact z)
    have a4 := hrh.1
    have a5 := abs_sub_le (rh logCoefs z) (hornerQ logExact z) (hornerQ logExact (s * s))
    norm_num at a1
    linarith
  have hy : |rh logCoefs z| ≤ 3162 / 1000 := by
    have := hrh.2
    norm_num at this
    linarith
  have hsq_abs : |sq| ≤ 1001 / 1000 * |s| := by
    have := abs_sub_abs_le_abs_sub sq s
    have h5 : 301 / 100 * u32q * |s| ≤ 1 / 1000 * |s| := by
      have : 301 / 100 * u32q ≤ 1 / 1000 := by linarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    linarith
  have hT : |sq * rh logCoefs z| ≤ 3162 / 1000 * (1001 / 1000 * |s|) := by
    rw [abs_mul]
    calc |sq| * |rh logCoefs z| ≤ (1001 / 1000 * |s|) * (3162 / 1000) :=
          mul_le_mul hsq_abs hy (abs_nonneg _) (by positivity)
      _ = 3162 / 1000 * (1001 / 1000 * |s|) := by ring
  have hrnd := round32_error (sq * rh logCoefs z) (lt_maxMag (by
    rw [abs_mul]; nlinarith only [abs_nonneg sq, abs_nonneg (rh logCoefs z), hsqb, hy]))
  have h6 : |sq * rh logCoefs z - s * hornerQ logExact (s * s)| ≤ 17319 / 1000 * u32q * |s| := by
    have e : sq * rh logCoefs z - s * hornerQ logExact (s * s) =
        (sq - s) * rh logCoefs z + s * (rh logCoefs z - hornerQ logExact (s * s)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul es hy (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul_of_nonneg_left hPerr (abs_nonneg s)
    nlinarith only [a1, a2, mul_nonneg hu (abs_nonneg s)]
  change |round32 (sq * rh logCoefs z) - s * hornerQ logExact (s * s)| ≤ 21 * u32q * |s|
  have habs := abs_sub_le (round32 (sq * rh logCoefs z)) (sq * rh logCoefs z) (s * hornerQ logExact (s * s))
  have h7 : u32q * |sq * rh logCoefs z| ≤ 3166 / 1000 * u32q * |s| := by
    have h5 := mul_le_mul_of_nonneg_left hT hu
    nlinarith only [h5, mul_nonneg hu (abs_nonneg s)]
  linarith [habs, hrnd, h7, h6, heta_s]

private theorem u_real_rel : (u32q : ℝ) = 1 / 16777216 := by norm_num [u32q, pow2]

/-- **The rounded `log2` of the mantissa vs the real `log₂ M`, relative to `|s|`**, together with
`2.88 |s| ≤ |log₂ M|`: the error is at most `28 · 2^-24 · |s|`, so at most `9.8 · 2^-24 · |log₂ M|`. -/
theorem log2Frac_rel_logb (M : ℚ) (h1 : 7 / 10 ≤ M) (h2 : M ≤ 3 / 2)
    (hg : ∃ k : ℤ, M = (k : ℚ) / 2 ^ 24) :
    |((log2Frac M : ℚ) : ℝ) - Real.logb 2 (M : ℝ)| ≤
        28 * (u32q : ℝ) * |((((M - 1) / (M + 1) : ℚ)) : ℝ)| ∧
      288 / 100 * |((((M - 1) / (M + 1) : ℚ)) : ℝ)| ≤ |Real.logb 2 (M : ℝ)| := by
  have hM1 : (0 : ℚ) < M + 1 := by linarith
  have hs5 : |((M - 1) / (M + 1) : ℚ)| ≤ 1 / 5 := by
    rw [abs_le]; constructor
    · rw [le_div_iff₀ hM1]; linarith
    · rw [div_le_iff₀ hM1]; linarith
  set s : ℚ := (M - 1) / (M + 1) with hs
  have hsR : |(s : ℝ)| ≤ 1 / 5 := by
    have := (Rat.cast_le (K := ℝ)).2 hs5; push_cast at this; rwa [← Rat.cast_abs] at this ⊢
    <;> simpa using this
  have hMr : ((1 + (s : ℝ)) / (1 - (s : ℝ))) = (M : ℝ) := by
    have h : (M : ℝ) + 1 ≠ 0 := by exact_mod_cast hM1.ne'
    rw [hs]; push_cast; field_simp; ring
  have htr := logPoly_error_logb (s := (s : ℝ)) (by linarith [abs_nonneg (s : ℝ)])
  rw [hMr] at htr
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  have hrat := ln2_gap
  have hlpos : (0 : ℝ) < Real.log 2 := by linarith
  have hapos : (0 : ℝ) < (ln2Approx : ℝ) := by norm_num [ln2Approx]
  have hsa := abs_nonneg (s : ℝ)
  have hLb : |logPoly (s : ℝ)| ≤ 11 / 5 * |(s : ℝ)| := by
    have hs2 : (s : ℝ) ^ 2 ≤ 1 / 25 := by
      have h := pow_le_pow_left₀ (abs_nonneg (s : ℝ)) hsR 2
      rw [sq_abs] at h; linarith only [h]
    have hs4 : (s : ℝ) ^ 4 ≤ 1 / 625 := by
      have h := mul_le_mul_of_nonneg_left hs2 (sq_nonneg (s : ℝ))
      linarith only [h, hs2]
    have hs6 : (s : ℝ) ^ 6 ≤ 1 / 15625 := by
      have h := mul_le_mul_of_nonneg_left hs2 (pow_nonneg (sq_nonneg (s : ℝ)) 2)
      linarith only [h, hs4]
    have hs8 : (s : ℝ) ^ 8 ≤ 1 / 390625 := by
      have h := mul_le_mul_of_nonneg_left hs4 (pow_nonneg (sq_nonneg (s : ℝ)) 2)
      linarith only [h, hs4]
    unfold logPoly
    rw [abs_mul, abs_mul]
    have hin : |1 + (s : ℝ) ^ 2 / 3 + (s : ℝ) ^ 4 / 5 + (s : ℝ) ^ 6 / 7 + (s : ℝ) ^ 8 / 9| ≤ 11 / 10 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    rw [h2]
    have h5 := mul_le_mul_of_nonneg_left hin (abs_nonneg (s : ℝ))
    linarith only [h5]
  have hLlow : 2 * |(s : ℝ)| ≤ |logPoly (s : ℝ)| := by
    unfold logPoly
    rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have : 1 ≤ |1 + (s : ℝ) ^ 2 / 3 + (s : ℝ) ^ 4 / 5 + (s : ℝ) ^ 6 / 7 + (s : ℝ) ^ 8 / 9| := by
      rw [abs_of_nonneg (by positivity)]
      have h0 : 0 ≤ (s : ℝ) ^ 2 / 3 + (s : ℝ) ^ 4 / 5 + (s : ℝ) ^ 6 / 7 + (s : ℝ) ^ 8 / 9 := by positivity
      linarith only [h0]
    have h5 := mul_le_mul_of_nonneg_left this (abs_nonneg (s : ℝ))
    linarith only [h5]
  have e2 : |logPoly (s : ℝ) / (ln2Approx : ℝ) - logPoly (s : ℝ) / Real.log 2| ≤ 1 / 10 ^ 9 * |(s : ℝ)| := by
    have : logPoly (s : ℝ) / (ln2Approx : ℝ) - logPoly (s : ℝ) / Real.log 2 =
        logPoly (s : ℝ) * (Real.log 2 - (ln2Approx : ℝ)) / ((ln2Approx : ℝ) * Real.log 2) := by
      field_simp
    rw [this, abs_div, abs_mul, abs_of_pos (mul_pos hapos hlpos)]
    rw [div_le_iff₀ (mul_pos hapos hlpos)]
    have hd : |Real.log 2 - (ln2Approx : ℝ)| ≤ 1 / 10 ^ 10 := by rw [abs_sub_comm]; exact hrat
    have hpp : (0.48 : ℝ) ≤ (ln2Approx : ℝ) * Real.log 2 := by
      have h693 : (0.693 : ℝ) < (ln2Approx : ℝ) := by norm_num [ln2Approx]
      have h693' : (0.693 : ℝ) < Real.log 2 := by linarith only [hl0]
      nlinarith only [h693, h693']
    have h5 := mul_le_mul hLb hd (abs_nonneg _) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left hpp (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 9 * |(s : ℝ)|)
    linarith only [h5, h6, hsa]
  have e3 : 2 * (|(s : ℝ)| ^ 11 / (1 - |(s : ℝ)|)) / Real.log 2 ≤ 37 / 100000000 * |(s : ℝ)| := by
    have h10 : |(s : ℝ)| ^ 10 ≤ (1 / 5) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hsR 10
    have hd : (4 / 5 : ℝ) ≤ 1 - |(s : ℝ)| := by linarith
    have e : |(s : ℝ)| ^ 11 = |(s : ℝ)| * |(s : ℝ)| ^ 10 := by ring
    rw [e, div_le_iff₀ hlpos]
    have : |(s : ℝ)| * |(s : ℝ)| ^ 10 / (1 - |(s : ℝ)|) ≤ |(s : ℝ)| * ((1 / 5) ^ 10 / (4 / 5)) := by
      rw [← mul_div_assoc]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h10 hsa) (by norm_num) hd |>.trans
        (by rw [mul_div_assoc])
    have h6 := mul_le_mul_of_nonneg_left hl0.le hsa
    linarith only [this, h6, hsa]
  have e1 : |((log2Frac M : ℚ) : ℝ) - ((logExactVal M : ℚ) : ℝ)| ≤ 21 * (u32q : ℝ) * |(s : ℝ)| := by
    have := (Rat.cast_le (K := ℝ)).2 (log2Frac_rel_error M h1 h2 hg)
    rw [← Rat.cast_sub, ← Rat.cast_abs]
    push_cast at this ⊢
    simpa [hs] using this
  rw [logExactVal_cast M hM1, ← hs] at e1
  have t1 := abs_sub_le ((log2Frac M : ℚ) : ℝ) (logPoly (s : ℝ) / (ln2Approx : ℝ))
    (Real.logb 2 (M : ℝ))
  have t2 := abs_sub_le (logPoly (s : ℝ) / (ln2Approx : ℝ)) (logPoly (s : ℝ) / Real.log 2)
    (Real.logb 2 (M : ℝ))
  have hu := u_real_rel
  have e3' := htr.trans e3
  refine ⟨?_, ?_⟩
  · rw [hu] at e1 ⊢
    linarith [t1, t2, e1, e2, e3']
  · have hq : 2 * |(s : ℝ)| / Real.log 2 ≤ |logPoly (s : ℝ) / Real.log 2| := by
      rw [abs_div, abs_of_pos hlpos]
      exact div_le_div_of_nonneg_right hLlow hlpos.le
    have hb : |logPoly (s : ℝ) / Real.log 2| - |Real.logb 2 (M : ℝ)| ≤
        |logPoly (s : ℝ) / Real.log 2 - Real.logb 2 (M : ℝ)| := abs_sub_abs_le_abs_sub _ _
    have hdiv : 2 * |(s : ℝ)| / Real.log 2 ≥ 2885 / 1000 * |(s : ℝ)| := by
      rw [ge_iff_le, le_div_iff₀ hlpos]
      have h6 := mul_le_mul_of_nonneg_left hl1.le hsa
      linarith only [h6, hsa]
    linarith only [hq, hdiv, hb, e3', hsa]

end MtlxSpec.LightBsdf.Pow
