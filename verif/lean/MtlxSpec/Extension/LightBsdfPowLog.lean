import MtlxSpec.Extension.LightBsdfPowExp

/-! EXT-SUPPORT: EXT-003 — error of the walk's `log2` of the mantissa. -/
namespace MtlxSpec.LightBsdf.Pow
open MtlxSpec.Binary32 MtlxSpec.VerifiedTrig

/-- Exact coefficients of `(2 / ln2Approx) (1 + z/3 + z²/5 + z³/7 + z⁴/9)`. -/
def logExact : List ℚ :=
  [2 / ln2Approx, 2 / ln2Approx / 3, 2 / ln2Approx / 5, 2 / ln2Approx / 7, 2 / ln2Approx / 9]

/-- The binary32 coefficient list of `lb_log2`. -/
def logCoefs : List ℚ := logExact.map round32

/-- SPEC: MaterialX.PBRSpec.md L375-389. `log2` of a mantissa `M ∈ [7/10, 3/2]` as
`lb_log2` computes it: `s = (M-1)/(M+1)`, `z = s²`, `log2 M ≈ s · P(z)`. -/
def log2Frac (M : ℚ) : ℚ :=
  let n := round32 (M - 1)
  let d := round32 (M + 1)
  let s := round32 (n / d)
  let z := round32 (s * s)
  round32 (s * rh logCoefs z)

private theorem ln2A : (6931 : ℚ) / 10000 < ln2Approx ∧ ln2Approx < 6932 / 10000 := by
  norm_num [ln2Approx]

theorem logCoefs_exact : ∀ c ∈ logCoefs, |c| ≤ 3 ∧ round32 c = c := by
  intro c hc
  simp only [logCoefs, logExact, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> constructor <;> decide +kernel


/-- The exact value the polynomial approximates: `s · P(s²)` with `s = (M-1)/(M+1)`. -/
def logExactVal (M : ℚ) : ℚ :=
  (M - 1) / (M + 1) * hornerQ logExact ((M - 1) / (M + 1) * ((M - 1) / (M + 1)))

private theorem eta_small' : eta32q ≤ u32q / 1000 := by unfold eta32q u32q pow2; norm_num

set_option maxHeartbeats 4000000 in
/-- **The rounded `log2` of the mantissa matches its polynomial** within `6 · 2^-24`. -/
theorem log2Frac_error (M : ℚ) (h1 : 7 / 10 ≤ M) (h2 : M ≤ 3 / 2) :
    |log2Frac M - logExactVal M| ≤ 6 * u32q := by
  have hu := u32q_nonneg
  have hu1 := u32q_le
  have hη := eta32q_nonneg
  have hηs := eta_small'
  set s : ℚ := (M - 1) / (M + 1) with hs
  have hM1 : 0 < M + 1 := by linarith
  have hs5 : |s| ≤ 1 / 5 := by
    rw [abs_le]; constructor
    · rw [hs, le_div_iff₀ hM1]; linarith
    · rw [hs, div_le_iff₀ hM1]; linarith
  -- numerator
  have hn := round32_error (M - 1) (lt_maxMag (by rw [abs_le]; constructor <;> linarith))
  have hn1 : |M - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  set n := round32 (M - 1) with hndef
  have en : |n - (M - 1)| ≤ u32q / 2 + eta32q := by
    have := mul_le_mul_of_nonneg_left hn1 u32q_nonneg; linarith
  -- denominator
  have hd := round32_error (M + 1) (lt_maxMag (by rw [abs_le]; constructor <;> linarith))
  have hd1 : |M + 1| ≤ 5 / 2 := by rw [abs_le]; constructor <;> linarith
  set d := round32 (M + 1) with hddef
  have ed : |d - (M + 1)| ≤ 5 * u32q / 2 + eta32q := by
    have := mul_le_mul_of_nonneg_left hd1 u32q_nonneg
    have h' : |M + 1| = M + 1 := abs_of_pos hM1
    rw [h'] at hd; nlinarith
  have hdlow : (169 : ℚ) / 100 ≤ |d| := by
    have := abs_sub_abs_le_abs_sub (M + 1) d
    rw [abs_sub_comm] at this
    have h' : |M + 1| = M + 1 := abs_of_pos hM1
    nlinarith [abs_nonneg d]
  have hnb : |n| ≤ 51 / 100 := by
    have := abs_sub_abs_le_abs_sub n (M - 1); linarith
  -- quotient
  have hq := round32_div_error (M - 1) n (M + 1) d (u32q / 2 + eta32q) (5 * u32q / 2 + eta32q)
    (51 / 100) (169 / 100) en ed hnb hdlow (by rw [abs_of_pos hM1]; linarith) (by norm_num)
    (lt_maxMag (by
      rw [abs_div]
      have : |n| / |d| ≤ (51 / 100) / (169 / 100) :=
        div_le_div₀ (by norm_num) hnb (by norm_num) hdlow
      linarith))
  set sq := round32 (n / d) with hsq
  have es : |sq - s| ≤ 11 * u32q / 10 := by
    have e1 : (51 / 100 : ℚ) / (169 / 100) * u32q + eta32q +
        ((u32q / 2 + eta32q) / (169 / 100) +
          (51 / 100 + (u32q / 2 + eta32q)) * (5 * u32q / 2 + eta32q) / ((169 / 100) * (169 / 100)))
        ≤ 11 * u32q / 10 := by
      have hη1 : eta32q ≤ 1 / 1000 := by linarith
      have x1 : u32q * u32q ≤ u32q / 1000 := by nlinarith
      have x2 : u32q * eta32q ≤ u32q / 1000 := by nlinarith
      have x3 : eta32q * eta32q ≤ u32q / 1000 := by nlinarith
      ring_nf
      linarith
    rw [hs]; linarith
  have hη1 : eta32q ≤ 1 / 1000 := by linarith
  have x1 : u32q * u32q ≤ u32q / 1000 := by nlinarith
  have x2 : u32q * eta32q ≤ u32q / 1000 := by nlinarith
  have x3 : eta32q * eta32q ≤ u32q / 1000 := by nlinarith
  have hsqb : |sq| ≤ 202 / 1000 := by
    have := abs_sub_abs_le_abs_sub sq s; linarith
  -- square
  have hz := round32_mul_error s sq s sq (11 * u32q / 10) (11 * u32q / 10) (202 / 1000)
    (202 / 1000) es es hsqb hsqb (lt_maxMag (by
      rw [abs_mul]; nlinarith [abs_nonneg sq]))
  set z := round32 (sq * sq) with hzdef
  have ez : |z - s * s| ≤ u32q / 2 := by
    have : u32q * (202 / 1000 * (202 / 1000)) + eta32q +
        (202 / 1000 * (11 * u32q / 10) + (202 / 1000 + 11 * u32q / 10) * (11 * u32q / 10))
        ≤ u32q / 2 := by ring_nf; linarith
    linarith
  have hss : |s * s| ≤ 1 / 25 := by
    rw [abs_mul]; nlinarith [abs_nonneg s]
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
  have hfin := round32_mul_error s sq (hornerQ logExact (s * s)) (rh logCoefs z)
    (11 * u32q / 10) (78 * u32q / 10) (202 / 1000) (3162 / 1000) es hPerr hsqb hy
    (lt_maxMag (by rw [abs_mul]; nlinarith [abs_nonneg sq, abs_nonneg (rh logCoefs z)]))
  change |round32 (sq * rh logCoefs z) - s * hornerQ logExact (s * s)| ≤ 6 * u32q
  ring_nf at hfin ⊢
  nlinarith


private theorem u_real' : (u32q : ℝ) = (1 / 2) ^ 24 := by norm_num [u32q, pow2]

theorem logExactVal_cast (M : ℚ) (hM : 0 < M + 1) :
    ((logExactVal M : ℚ) : ℝ) = logPoly (((M - 1) / (M + 1) : ℚ) : ℝ) / (ln2Approx : ℝ) := by
  have hl : (ln2Approx : ℝ) ≠ 0 := by norm_num [ln2Approx]
  simp only [logExactVal, logExact, hornerQ, logPoly]
  push_cast
  generalize ((M : ℝ) - 1) / ((M : ℝ) + 1) = t
  field_simp
  ring

/-- **The rounded `log2` of the mantissa vs the real `log₂ M`**: within `8 · 2^-24`
for `M ∈ [7/10, 3/2]` (series truncation `≈ 1.3 · 2^-24`, rounding `6 · 2^-24`). -/
theorem log2Frac_logb (M : ℚ) (h1 : 7 / 10 ≤ M) (h2 : M ≤ 3 / 2) :
    |((log2Frac M : ℚ) : ℝ) - Real.logb 2 (M : ℝ)| ≤ 8 * (u32q : ℝ) := by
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
  have hLb : |logPoly (s : ℝ)| ≤ 1 / 2 := by
    have hs2 : (s : ℝ) ^ 2 ≤ 1 / 25 := by
      have := abs_le.1 hsR; nlinarith
    have hs4 : (s : ℝ) ^ 4 ≤ 1 / 625 := by nlinarith [sq_nonneg ((s : ℝ) ^ 2), sq_nonneg (s : ℝ)]
    have hs6 : (s : ℝ) ^ 6 ≤ 1 / 15625 := by
      have : (s : ℝ) ^ 6 = (s : ℝ) ^ 4 * (s : ℝ) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (s : ℝ), pow_nonneg (sq_nonneg (s : ℝ)) 2]
    have hs8 : (s : ℝ) ^ 8 ≤ 1 / 390625 := by
      have : (s : ℝ) ^ 8 = (s : ℝ) ^ 4 * (s : ℝ) ^ 4 := by ring
      rw [this]; nlinarith [pow_nonneg (sq_nonneg (s : ℝ)) 2]
    unfold logPoly
    rw [abs_mul, abs_mul]
    have hin : |1 + (s : ℝ) ^ 2 / 3 + (s : ℝ) ^ 4 / 5 + (s : ℝ) ^ 6 / 7 + (s : ℝ) ^ 8 / 9| ≤ 11 / 10 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    rw [h2]
    have := mul_le_mul hsR hin (abs_nonneg _) (by norm_num)
    nlinarith
  have e2 : |logPoly (s : ℝ) / (ln2Approx : ℝ) - logPoly (s : ℝ) / Real.log 2| ≤ 1 / 10 ^ 9 := by
    have : logPoly (s : ℝ) / (ln2Approx : ℝ) - logPoly (s : ℝ) / Real.log 2 =
        logPoly (s : ℝ) * (Real.log 2 - (ln2Approx : ℝ)) / ((ln2Approx : ℝ) * Real.log 2) := by
      field_simp
    rw [this, abs_div, abs_mul, abs_of_pos (mul_pos hapos hlpos)]
    rw [div_le_iff₀ (mul_pos hapos hlpos)]
    have hd : |Real.log 2 - (ln2Approx : ℝ)| ≤ 1 / 10 ^ 10 := by rw [abs_sub_comm]; exact hrat
    have hpp : (0.48 : ℝ) ≤ (ln2Approx : ℝ) * Real.log 2 := by
      have : (0.693 : ℝ) < (ln2Approx : ℝ) := by norm_num [ln2Approx]
      nlinarith
    have := mul_le_mul hLb hd (abs_nonneg _) (by norm_num)
    nlinarith
  have e3 : 2 * (|(s : ℝ)| ^ 11 / (1 - |(s : ℝ)|)) / Real.log 2 ≤ 1 / 10 ^ 7 := by
    have h11 : |(s : ℝ)| ^ 11 ≤ (1 / 5) ^ 11 := pow_le_pow_left₀ (abs_nonneg _) hsR 11
    have hd : (4 / 5 : ℝ) ≤ 1 - |(s : ℝ)| := by linarith
    rw [div_le_iff₀ hlpos]
    have : |(s : ℝ)| ^ 11 / (1 - |(s : ℝ)|) ≤ (1 / 5) ^ 11 / (4 / 5) :=
      div_le_div₀ (by positivity) h11 (by norm_num) hd
    nlinarith
  have e1 : |((log2Frac M : ℚ) : ℝ) - ((logExactVal M : ℚ) : ℝ)| ≤ 6 * (u32q : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 (log2Frac_error M h1 h2)
    rw [← Rat.cast_sub, ← Rat.cast_abs]
    simpa using this
  rw [logExactVal_cast M hM1] at e1
  have t1 := abs_sub_le ((log2Frac M : ℚ) : ℝ) (logPoly (s : ℝ) / (ln2Approx : ℝ))
    (Real.logb 2 (M : ℝ))
  have t2 := abs_sub_le (logPoly (s : ℝ) / (ln2Approx : ℝ)) (logPoly (s : ℝ) / Real.log 2)
    (Real.logb 2 (M : ℝ))
  have hur : (u32q : ℝ) = (1 / 2) ^ 24 := u_real'
  have hu : (u32q : ℝ) = 1 / 16777216 := by rw [hur]; norm_num
  have e3' := htr.trans e3
  rw [hu] at e1 ⊢
  linarith

end MtlxSpec.LightBsdf.Pow
