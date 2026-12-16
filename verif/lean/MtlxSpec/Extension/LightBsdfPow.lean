import MtlxSpec.Extension.LightBsdfPowLog
import MtlxSpec.Extension.LightBsdfPowLogRel

/-! EXT-003 — error bound for the walk's own `powf`.

`lb_powf(x, y) = exp2(y · log2 x)` with `log2` and `exp2` the polynomials of
`LightBsdfPowLog` and `LightBsdfPowExp`. This file composes their bounds. -/
namespace MtlxSpec.LightBsdf.Pow
open MtlxSpec.Binary32

private theorem u_real'' : (u32q : ℝ) = 1 / 16777216 := by norm_num [u32q, pow2]

/-- SPEC: MaterialX.PBRSpec.md L375-389. The exp2 stage of `lb_powf`: `t` is the binary32
product `y · log2 x`, `k` an integer with `|t - k| ≤ 1/2`, `f = t - k` rounded, and the result
the polynomial `P(f)` scaled by the exact power `2^k`. -/
def exp2Stage (t : ℚ) (k : ℤ) : ℚ := rh expCoefs (round32 (t - k)) * 2 ^ k

/-- **exp2 stage error.** If `t` is within `1/100` of the exact exponent `τ`, the result is
within a relative `35 · 2^-24 + 1.4 · |t - τ|` of `2^τ`. -/
theorem exp2Stage_error (t : ℚ) (k : ℤ) (τ : ℝ) (hk : |t - k| ≤ 1 / 2)
    (hτ : |(t : ℝ) - τ| ≤ 1 / 100) :
    |(exp2Stage t k : ℝ) - (2 : ℝ) ^ τ| ≤
      (2 : ℝ) ^ τ * (35 * (u32q : ℝ) + 7 / 5 * |(t : ℝ) - τ|) := by
  have hu := u32q_nonneg
  have hu1 := u32q_le
  have hη := eta32q_nonneg
  have hηs : eta32q ≤ u32q / 1000 := by unfold eta32q u32q pow2; norm_num
  have hur := u_real''
  set f : ℚ := round32 (t - k) with hf
  have hr := round32_error (t - k) (lt_maxMag (by
    rw [abs_le] at hk ⊢; constructor <;> linarith [hk.1, hk.2]))
  have ef : |f - (t - k)| ≤ u32q / 2 + eta32q := by
    have := mul_le_mul_of_nonneg_left hk u32q_nonneg; linarith
  have hf13 : |f| ≤ 13 / 25 := by
    have := abs_sub_abs_le_abs_sub f (t - k)
    have h4 : u32q / 2 + eta32q ≤ 1 / 100 := by linarith
    linarith
  have hpoly := exp2_poly_error f hf13
  -- the exact reduced exponent
  set b : ℝ := τ - (k : ℝ) with hb
  have hfb : |(f : ℝ) - b| ≤ (u32q : ℝ) / 2 + (eta32q : ℝ) + |(t : ℝ) - τ| := by
    have h1 : |(f : ℝ) - ((t : ℝ) - (k : ℝ))| ≤ (u32q : ℝ) / 2 + (eta32q : ℝ) := by
      have h : |((f - (t - k) : ℚ) : ℝ)| ≤ ((u32q / 2 + eta32q : ℚ) : ℝ) := by
        rw [← Rat.cast_abs]; exact_mod_cast ef
      push_cast at h; exact h
    have e : (f : ℝ) - b = ((f : ℝ) - ((t : ℝ) - (k : ℝ))) + ((t : ℝ) - τ) := by rw [hb]; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have hbb : |b| ≤ 51 / 100 := by
    have hk' : |(t : ℝ) - (k : ℝ)| ≤ 1 / 2 := by
      have h : |((t - k : ℚ) : ℝ)| ≤ ((1 / 2 : ℚ) : ℝ) := by
        rw [← Rat.cast_abs]; exact_mod_cast hk
      push_cast at h; exact h
    have e : b = ((t : ℝ) - (k : ℝ)) - ((t : ℝ) - τ) := by rw [hb]; ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  have hpow : ∀ x : ℝ, (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := fun x =>
    by rw [Real.rpow_def_of_pos two_pos]
  have h2b : (646 / 1000 : ℝ) ≤ (2 : ℝ) ^ b := by
    rw [hpow]
    have := Real.add_one_le_exp (Real.log 2 * b)
    have hb1 := (abs_le.1 hbb).1
    nlinarith
  have hfd : |(f : ℝ) - b| ≤ 11 / 1000 := by
    have : (u32q : ℝ) / 2 + (eta32q : ℝ) ≤ 1 / 1000 := by
      have hη' : (eta32q : ℝ) ≤ (u32q : ℝ) / 1000 := by
        have := (Rat.cast_le (K := ℝ)).2 hηs; push_cast at this; exact this
      rw [hur] at hη' ⊢
      linarith
    linarith
  have hexp : |(2 : ℝ) ^ (f : ℝ) - (2 : ℝ) ^ b| ≤ (2 : ℝ) ^ b * (14 / 10 * |(f : ℝ) - b|) := by
    have e : (2 : ℝ) ^ (f : ℝ) = (2 : ℝ) ^ b * Real.exp (Real.log 2 * ((f : ℝ) - b)) := by
      rw [hpow, hpow, ← Real.exp_add]; congr 1; ring
    rw [e]
    have hw : |Real.log 2 * ((f : ℝ) - b)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.log 2)]; nlinarith [abs_nonneg ((f : ℝ) - b)]
    have h1 := Real.abs_exp_sub_one_le hw
    have e2 : (2 : ℝ) ^ b * Real.exp (Real.log 2 * ((f : ℝ) - b)) - (2 : ℝ) ^ b =
        (2 : ℝ) ^ b * (Real.exp (Real.log 2 * ((f : ℝ) - b)) - 1) := by ring
    rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ b)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine h1.trans ?_
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.log 2)]
    nlinarith [abs_nonneg ((f : ℝ) - b)]
  have hτk : (2 : ℝ) ^ τ = (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ b := by
    rw [hb, ← Real.rpow_intCast, ← Real.rpow_add two_pos]; congr 1; ring
  have hstage : (exp2Stage t k : ℝ) = ((rh expCoefs f : ℚ) : ℝ) * (2 : ℝ) ^ (k : ℤ) := by
    simp only [exp2Stage]; push_cast; rfl
  have h2k : (0 : ℝ) < (2 : ℝ) ^ (k : ℤ) := by positivity
  rw [hstage, hτk]
  have hdiff : ((rh expCoefs f : ℚ) : ℝ) * (2 : ℝ) ^ (k : ℤ) - (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ b =
      (2 : ℝ) ^ (k : ℤ) * (((rh expCoefs f : ℚ) : ℝ) - (2 : ℝ) ^ b) := by ring
  rw [hdiff, abs_mul, abs_of_pos h2k]
  have htri := abs_sub_le (((rh expCoefs f : ℚ) : ℝ)) ((2 : ℝ) ^ (f : ℝ)) ((2 : ℝ) ^ b)
  have hb0 : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hmain : |((rh expCoefs f : ℚ) : ℝ) - (2 : ℝ) ^ b| ≤
      (2 : ℝ) ^ b * (35 * (u32q : ℝ) + 7 / 5 * |(t : ℝ) - τ|) := by
    have hq : 22 * (u32q : ℝ) ≤ (2 : ℝ) ^ b * (342 / 10 * (u32q : ℝ)) := by
      nlinarith [(by exact_mod_cast hu : (0 : ℝ) ≤ u32q)]
    have h3 : (2 : ℝ) ^ b * (14 / 10 * |(f : ℝ) - b|) ≤
        (2 : ℝ) ^ b * (14 / 10 * ((u32q : ℝ) / 2 + (eta32q : ℝ) + |(t : ℝ) - τ|)) :=
      mul_le_mul_of_nonneg_left (by linarith) hb0.le
    have hη' : (eta32q : ℝ) ≤ (u32q : ℝ) / 1000 := by
      have := (Rat.cast_le (K := ℝ)).2 hηs; push_cast at this; exact this
    have hu' : (0 : ℝ) ≤ u32q := by exact_mod_cast hu
    nlinarith [mul_nonneg hb0.le hu', mul_nonneg hb0.le (abs_nonneg ((t : ℝ) - τ))]
  exact mul_le_mul_of_nonneg_left hmain h2k.le |>.trans_eq (by ring)


/-- The exponent `t = y · log2 x` as `lb_powf` computes it: `x = M · 2^E`, `L = E + log2 M`
rounded once, `t = y L` rounded once. -/
def expoStage (M : ℚ) (E : ℤ) (y : ℚ) : ℚ := round32 (y * round32 ((E : ℚ) + log2Frac M))

/-- Pure-real core of the exponent error: with `L0 = log2 x`, `τ = y L0`, the two roundings
and the `8 u` error of `log2Frac` give `|t - τ| ≤ 9u|y| + 2.1u|τ| + u/100`. -/
theorem expo_error_core (y L0 l Lq t u η : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 1000) (hη : 0 ≤ η)
    (hηs : η ≤ u / 1000) (hl : |l - L0| ≤ 8 * u)
    (hLq : |Lq - l| ≤ u * |l| + η) (ht : |t - y * Lq| ≤ u * |y * Lq| + η) :
    |t - y * L0| ≤ 9 * u * |y| + 21 / 10 * u * |y * L0| + u / 100 := by
  have hy := abs_nonneg y
  have hT : |y * L0| = |y| * |L0| := abs_mul y L0
  set T := |y * L0| with hTdef
  have hl' : |l| ≤ |L0| + 8 * u := by
    have := abs_sub_abs_le_abs_sub l L0; linarith
  have hLq0 : |Lq - L0| ≤ u * |L0| + 8 * u + (8 * u * u + η) := by
    have h1 := abs_sub_le Lq l L0
    have := mul_le_mul_of_nonneg_left hl' hu0
    nlinarith
  have hLq1 : |Lq - L0| ≤ u * |L0| + 8 * u + 11 / 1000 * u := by
    have : 8 * u * u ≤ 8 / 1000 * u := by nlinarith
    linarith
  have hB : |y * Lq - y * L0| ≤ u * T + |y| * (8 * u + 11 / 1000 * u) := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hLq1 hy
    rw [hT]; nlinarith
  have hyL : |y * Lq| ≤ T + (u * T + |y| * (8 * u + 11 / 1000 * u)) := by
    have := abs_sub_abs_le_abs_sub (y * Lq) (y * L0)
    linarith
  set B := u * T + |y| * (8 * u + 11 / 1000 * u) with hBdef
  have hT0 : 0 ≤ T := abs_nonneg _
  have hB0 : 0 ≤ B := by positivity
  have h1 := abs_sub_le t (y * Lq) (y * L0)
  have h2 := mul_le_mul_of_nonneg_left hyL hu0
  have hBu : u * B ≤ 1 / 1000 * B := mul_le_mul_of_nonneg_right hu1 hB0
  have hBT : B ≤ 2 / 1000 * T + |y| * (9 / 1000) := by
    rw [hBdef]
    have : u * T ≤ 1 / 1000 * T := mul_le_mul_of_nonneg_right hu1 hT0
    have h3 : |y| * (8 * u + 11 / 1000 * u) ≤ |y| * (9 / 1000) := by
      apply mul_le_mul_of_nonneg_left _ hy; linarith
    linarith
  have hBB : B ≤ u * T + |y| * (8 * u + 11 / 1000 * u) := le_refl _
  nlinarith [mul_nonneg hy hu0, mul_nonneg hT0 hu0, mul_nonneg hB0 hu0]


theorem lt_maxMag_big {x : ℚ} (hx : |x| ≤ 1000000) : |x| < magnitudeRat maxFinite + pow2 103 := by
  have h : (1000000 : ℚ) < magnitudeRat maxFinite + pow2 103 := by
    rw [maxFinite_value]; norm_num [pow2]
  linarith

theorem logb_mant_le (M : ℚ) (h1 : 7 / 10 ≤ M) (h2 : M ≤ 3 / 2) :
    |Real.logb 2 (M : ℝ)| ≤ 3 / 4 := by
  have hM : (7 / 10 : ℝ) ≤ M := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have hM2 : (M : ℝ) ≤ 3 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  have hMp : (0 : ℝ) < M := by linarith
  have hl := Real.log_two_gt_d9
  have hup := Real.log_le_sub_one_of_pos hMp
  have hlow := Real.log_le_sub_one_of_pos (inv_pos.2 hMp)
  rw [Real.log_inv] at hlow
  have hinv : (M : ℝ)⁻¹ ≤ 10 / 7 := by
    rw [inv_le_comm₀ hMp (by norm_num)]; linarith
  have habs : |Real.log (M : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [Real.logb, abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.log 2), div_le_iff₀ (by linarith)]
  linarith

/-- The `lb_powf` model: `x = M · 2^E`, then the exponent stage and the exp2 stage. -/
def powfModel (M : ℚ) (E : ℤ) (y : ℚ) (k : ℤ) : ℚ := exp2Stage (expoStage M E y) k

/-- **Verified `powf`.** For `x = M · 2^E` (`M ∈ [7/10, 3/2]`, `|E| ≤ 150`), a binary32 `y` with
`|y| ≤ 1000`, exponent `τ = y log₂ x` with `|τ| ≤ 100` and `k` the nearest integer to the rounded
exponent, the result is within the relative error `36 u + 13 u |y| + 3 u |τ|` of `x^y`
(`u = 2^-24`): about `2^-19.2` plus a term growing with the exponent. -/
theorem powf_error (M : ℚ) (E : ℤ) (y : ℚ) (k : ℤ) (h1 : 7 / 10 ≤ M) (h2 : M ≤ 3 / 2)
    (hE : |(E : ℚ)| ≤ 150) (hy : |y| ≤ 1000)
    (hτ : |(y : ℝ) * ((E : ℝ) + Real.logb 2 (M : ℝ))| ≤ 100)
    (hk : |expoStage M E y - k| ≤ 1 / 2) :
    |(powfModel M E y k : ℝ) - ((M : ℝ) * (2 : ℝ) ^ E) ^ (y : ℝ)| ≤
      ((M : ℝ) * (2 : ℝ) ^ E) ^ (y : ℝ) *
        (36 * (u32q : ℝ) + 13 * (u32q : ℝ) * |(y : ℝ)| +
          3 * (u32q : ℝ) * |(y : ℝ) * ((E : ℝ) + Real.logb 2 (M : ℝ))|) := by
  have hu := u32q_nonneg
  have hu1 := u32q_le
  have hη := eta32q_nonneg
  have hηs : eta32q ≤ u32q / 1000 := by unfold eta32q u32q pow2; norm_num
  have hur := u_real''
  have hMp : (0 : ℝ) < M := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; linarith
  set l := log2Frac M with hldef
  have hl := log2Frac_logb M h1 h2
  have hlb := logb_mant_le M h1 h2
  have hlq : |l| ≤ 1 := by
    have h8 : 8 * (u32q : ℝ) ≤ 1 / 4 := by rw [hur]; norm_num
    have : |(l : ℝ)| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (l : ℝ) (Real.logb 2 (M : ℝ)); linarith
    have h' : ((|l| : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by rw [Rat.cast_abs]; simpa using this
    exact_mod_cast h'
  set q : ℚ := (E : ℚ) + l with hq
  have hqb : |q| ≤ 151 := by
    have := abs_add_le (E : ℚ) l; rw [hq]; linarith
  have hLqe := round32_error q (lt_maxMag (by linarith))
  set Lq := round32 q with hLq
  have hLqb : |Lq| ≤ 152 := by
    have := abs_sub_abs_le_abs_sub Lq q
    have h3 := mul_le_mul_of_nonneg_left hqb u32q_nonneg
    linarith
  have hyLq : |y * Lq| ≤ 1000000 := by
    rw [abs_mul]; nlinarith [abs_nonneg y, abs_nonneg Lq]
  have hte := round32_error (y * Lq) (lt_maxMag_big hyLq)
  have ht : expoStage M E y = round32 (y * Lq) := rfl
  set t := expoStage M E y with htdef
  -- real versions
  set L0 : ℝ := (E : ℝ) + Real.logb 2 (M : ℝ) with hL0
  have hl' : |((q : ℚ) : ℝ) - L0| ≤ 8 * (u32q : ℝ) := by
    have : ((q : ℚ) : ℝ) - L0 = (l : ℝ) - Real.logb 2 (M : ℝ) := by rw [hq, hL0]; push_cast; ring
    rw [this]; exact hl
  have hLq' : |(Lq : ℝ) - ((q : ℚ) : ℝ)| ≤ (u32q : ℝ) * |((q : ℚ) : ℝ)| + (eta32q : ℝ) := by
    have h : |((Lq - q : ℚ) : ℝ)| ≤ ((u32q * |q| + eta32q : ℚ) : ℝ) := by
      rw [← Rat.cast_abs]; exact_mod_cast hLqe
    push_cast at h; exact h
  have ht' : |(t : ℝ) - (y : ℝ) * (Lq : ℝ)| ≤ (u32q : ℝ) * |(y : ℝ) * (Lq : ℝ)| + (eta32q : ℝ) := by
    have h : |((t - y * Lq : ℚ) : ℝ)| ≤ ((u32q * |y * Lq| + eta32q : ℚ) : ℝ) := by
      rw [← Rat.cast_abs]; exact_mod_cast hte
    push_cast at h; exact h
  have hηR : (eta32q : ℝ) ≤ (u32q : ℝ) / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 hηs; push_cast at this; exact this
  have hu0R : (0 : ℝ) ≤ u32q := by exact_mod_cast hu
  have hu1R : (u32q : ℝ) ≤ 1 / 1000 := by rw [hur]; norm_num
  have hη0R : (0 : ℝ) ≤ eta32q := by exact_mod_cast hη
  have hcore := expo_error_core (y : ℝ) L0 ((q : ℚ) : ℝ) (Lq : ℝ) (t : ℝ) (u32q : ℝ)
    (eta32q : ℝ) hu0R hu1R hη0R hηR hl' hLq' ht'
  have hyR : |(y : ℝ)| ≤ 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 hy; push_cast at this; rwa [← Rat.cast_abs] at this ⊢
    <;> simpa using this
  have hτ0 : |(y : ℝ) * L0| ≤ 100 := hτ
  have het : |(t : ℝ) - (y : ℝ) * L0| ≤ 1 / 100 := by
    rw [hur] at hcore hu0R
    nlinarith [abs_nonneg (y : ℝ), abs_nonneg ((y : ℝ) * L0)]
  have hstage := exp2Stage_error t k ((y : ℝ) * L0) hk het
  have hx : ((M : ℝ) * (2 : ℝ) ^ E) ^ (y : ℝ) = (2 : ℝ) ^ ((y : ℝ) * L0) := by
    have h2M : (2 : ℝ) ^ (Real.logb 2 (M : ℝ)) = M := Real.rpow_logb two_pos (by norm_num) hMp
    have e : (M : ℝ) * (2 : ℝ) ^ E = (2 : ℝ) ^ L0 := by
      rw [hL0, Real.rpow_add two_pos, h2M, Real.rpow_intCast]; ring
    rw [e, ← Real.rpow_mul two_pos.le]; congr 1; ring
  rw [hx]
  have hpm : powfModel M E y k = exp2Stage t k := rfl
  rw [hpm]
  refine hstage.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hur] at hcore hu0R ⊢
  nlinarith [abs_nonneg (y : ℝ), abs_nonneg ((y : ℝ) * L0), abs_nonneg ((t : ℝ) - (y : ℝ) * L0)]

set_option maxHeartbeats 4000000 in
/-- **Verified `powf`, relative form.** Same as `powf_error` without the bound on `|y|`: for
`x = M · 2^E` (`M ∈ [7/10, 3/2]` on the binary32 grid, `|E| ≤ 150`), any `y` with exponent
`τ = y log₂ x`, `|τ| ≤ 100`, and `k` the nearest integer to the rounded exponent, the result is
within the relative error `36 u + 36 u |τ|` of `x^y`. The logarithm is accurate relative to
itself (`log2Frac_rel_logb`), so a large `y` with `x` near one no longer loses accuracy. -/
theorem powf_error_rel (M : ℚ) (E : ℤ) (y : ℚ) (k : ℤ) (h1 : 7 / 10 ≤ M) (h2 : M ≤ 3 / 2)
    (hg : ∃ j : ℤ, M = (j : ℚ) / 2 ^ 24) (hE : |(E : ℚ)| ≤ 150)
    (hτ : |(y : ℝ) * ((E : ℝ) + Real.logb 2 (M : ℝ))| ≤ 100)
    (hk : |expoStage M E y - k| ≤ 1 / 2) :
    |(powfModel M E y k : ℝ) - ((M : ℝ) * (2 : ℝ) ^ E) ^ (y : ℝ)| ≤
      ((M : ℝ) * (2 : ℝ) ^ E) ^ (y : ℝ) *
        (36 * (u32q : ℝ) + 36 * (u32q : ℝ) * |(y : ℝ) * ((E : ℝ) + Real.logb 2 (M : ℝ))|) := by
  have hu := u32q_nonneg
  have hη := eta32q_nonneg
  have hur := u_real''
  have hu0R : (0 : ℝ) ≤ u32q := by exact_mod_cast hu
  have hu7 : (u32q : ℝ) ≤ 1 / 10000000 := by rw [hur]; norm_num
  have hMp : (0 : ℝ) < M := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; linarith
  have hηR : (eta32q : ℝ) ≤ (u32q : ℝ) * (u32q : ℝ) / 1000000 := by
    have : eta32q ≤ u32q * u32q / 1000000 := by unfold eta32q u32q pow2; norm_num
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
  have hη0R : (0 : ℝ) ≤ eta32q := by exact_mod_cast hη
  have huu : (u32q : ℝ) * (u32q : ℝ) ≤ (u32q : ℝ) * (1 / 10000000) :=
    mul_le_mul_of_nonneg_left hu7 hu0R
  set l := log2Frac M with hldef
  obtain ⟨hlerr, hslow⟩ := log2Frac_rel_logb M h1 h2 hg
  have hs5 : |(((M - 1) / (M + 1) : ℚ) : ℝ)| ≤ 1 / 5 := by
    have hM1 : (0 : ℚ) < M + 1 := by linarith
    have : |((M - 1) / (M + 1) : ℚ)| ≤ 1 / 5 := by
      rw [abs_le]; constructor
      · rw [le_div_iff₀ hM1]; linarith
      · rw [div_le_iff₀ hM1]; linarith
    have h' := (Rat.cast_le (K := ℝ)).2 this
    rw [Rat.cast_abs] at h'
    simpa using h'
  set sR : ℝ := |(((M - 1) / (M + 1) : ℚ) : ℝ)| with hsR
  have hsR0 : 0 ≤ sR := abs_nonneg _
  set L0 : ℝ := (E : ℝ) + Real.logb 2 (M : ℝ) with hL0
  set q : ℚ := (E : ℚ) + l with hq
  have hqR : (q : ℝ) = (E : ℝ) + (l : ℝ) := by rw [hq]; push_cast; ring
  have hqL : |(q : ℝ) - L0| ≤ 28 * (u32q : ℝ) * sR := by
    have : (q : ℝ) - L0 = (l : ℝ) - Real.logb 2 (M : ℝ) := by rw [hqR, hL0]; ring
    rw [this]; exact hlerr
  have hlb := logb_mant_le M h1 h2
  have hE0 : E = 0 ∨ 1 ≤ |(E : ℝ)| := by
    rcases eq_or_ne E 0 with h | h
    · left; exact h
    · right; have : (1 : ℤ) ≤ |E| := Int.one_le_abs h
      have h' : ((1 : ℤ) : ℝ) ≤ ((|E| : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h'
  have hLge : 1 / 4 ≤ |L0| ∨ E = 0 := by
    rcases hE0 with h | h
    · right; exact h
    · left
      have h3 := abs_sub_abs_le_abs_sub (E : ℝ) (-(Real.logb 2 (M : ℝ)))
      rw [abs_neg] at h3
      have e : (E : ℝ) - -Real.logb 2 (M : ℝ) = L0 := by rw [hL0]; ring
      rw [e] at h3; linarith only [h3, h, hlb]
  have hqA : |(q : ℝ) - L0| ≤ 23 * (u32q : ℝ) * |L0| := by
    refine hqL.trans ?_
    rcases hLge with hL | h
    · have : 28 * (u32q : ℝ) * sR ≤ 28 * (u32q : ℝ) * (1 / 5) :=
        mul_le_mul_of_nonneg_left hs5 (by positivity)
      have h4 := mul_le_mul_of_nonneg_left hL hu0R
      linarith only [this, h4, hu0R]
    · have hL : L0 = Real.logb 2 (M : ℝ) := by rw [hL0, h]; simp
      rw [hL]
      have h4 := mul_le_mul_of_nonneg_left hslow hu0R
      have h5 := mul_nonneg hu0R (abs_nonneg (Real.logb 2 (M : ℝ)))
      linarith only [h4, h5]
  have hτ0 : |(y : ℝ)| * |L0| ≤ 100 := by rw [← abs_mul]; exact hτ
  have hx : ((M : ℝ) * (2 : ℝ) ^ E) ^ (y : ℝ) = (2 : ℝ) ^ ((y : ℝ) * L0) := by
    have h2M : (2 : ℝ) ^ (Real.logb 2 (M : ℝ)) = M := Real.rpow_logb two_pos (by norm_num) hMp
    have e : (M : ℝ) * (2 : ℝ) ^ E = (2 : ℝ) ^ L0 := by
      rw [hL0, Real.rpow_add two_pos, h2M, Real.rpow_intCast]; ring
    rw [e, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have hpm : powfModel M E y k = exp2Stage (expoStage M E y) k := rfl
  -- the exponent error: `|t - τ| ≤ 25.2 u |τ| + η`
  have hexp : |((expoStage M E y : ℚ) : ℝ) - (y : ℝ) * L0| ≤
      252 / 10 * (u32q : ℝ) * |(y : ℝ) * L0| + (eta32q : ℝ) := by
    by_cases hdeg : M = 1 ∧ E = 0
    · obtain ⟨hM, hE'⟩ := hdeg
      have hz0 : round32 0 = 0 := by rw [round32, roundRat_value_zero]
      have h0 : expoStage M E y = 0 := by
        subst hM; subst hE'
        simp [expoStage, log2Frac, hz0]
      have hL : L0 = 0 := by rw [hL0, hE']; subst hM; simp
      rw [h0, hL]; simp; positivity
    · have hLlow : (u32q : ℝ) / 2 ≤ |L0| := by
        rcases hLge with hL | h
        · linarith only [hL, hu7]
        · have hM : M ≠ 1 := fun hM => hdeg ⟨hM, h⟩
          have hsl := s_lower_of_grid M h1 h2 hg hM
          have hsl' : (u32q : ℝ) / 3 ≤ sR := by
            have h' := (Rat.cast_le (K := ℝ)).2 hsl
            rw [hsR]
            push_cast at h' ⊢
            exact h'
          have hL : L0 = Real.logb 2 (M : ℝ) := by rw [hL0, h]; simp
          rw [hL]; linarith only [hsl', hslow, hu0R]
      have hL0a : |L0| ≤ 152 := by
        have h3 := abs_add_le (E : ℝ) (Real.logb 2 (M : ℝ))
        have hEr : |(E : ℝ)| ≤ 150 := by
          have h' := (Rat.cast_le (K := ℝ)).2 hE
          rw [Rat.cast_abs] at h'
          simpa using h'
        rw [hL0]; linarith only [h3, hEr, hlb]
      have hu_L : (u32q : ℝ) * |L0| ≤ 1 / 10000000 * |L0| :=
        mul_le_mul_of_nonneg_right hu7 (abs_nonneg L0)
      have hqup : |(q : ℝ)| ≤ |L0| + 23 * (u32q : ℝ) * |L0| := by
        have h3 := abs_sub_abs_le_abs_sub (q : ℝ) L0
        linarith only [h3, hqA]
      have hqlow : (99 / 100 : ℝ) * |L0| ≤ |(q : ℝ)| := by
        have h3 := abs_sub_abs_le_abs_sub L0 (q : ℝ)
        rw [abs_sub_comm] at h3
        linarith only [h3, hqA, hu_L, abs_nonneg L0]
      have hqQ : |q| ≤ 1000 := by
        have : |(q : ℝ)| ≤ 1000 := by linarith only [hqup, hL0a, hu_L]
        exact_mod_cast this
      have hLqe := round32_error q (lt_maxMag hqQ)
      set Lq := round32 q with hLqdef
      have hLqR : |(Lq : ℝ) - (q : ℝ)| ≤ 1001 / 1000 * (u32q : ℝ) * |(q : ℝ)| := by
        have h : |((Lq - q : ℚ) : ℝ)| ≤ ((u32q * |q| + eta32q : ℚ) : ℝ) := by
          rw [← Rat.cast_abs]; exact_mod_cast hLqe
        push_cast at h
        have hqg : (99 / 100 : ℝ) * ((u32q : ℝ) / 2) ≤ |(q : ℝ)| := by
          have := mul_le_mul_of_nonneg_left hLlow (by norm_num : (0 : ℝ) ≤ 99 / 100)
          linarith only [this, hqlow]
        have h4 := mul_le_mul_of_nonneg_left hqg hu0R
        have e1 : (eta32q : ℝ) ≤ 1 / 1000 * (u32q : ℝ) * |(q : ℝ)| := by
          nlinarith only [hηR, h4, hu0R]
        linarith only [h, e1]
      have hLqL : |(Lq : ℝ) - L0| ≤ 241 / 10 * (u32q : ℝ) * |L0| := by
        have h3 := abs_sub_le (Lq : ℝ) (q : ℝ) L0
        have h4 := mul_le_mul_of_nonneg_left hqup hu0R
        have h5 : (u32q : ℝ) * (u32q : ℝ) * |L0| ≤ (u32q : ℝ) * (1 / 10000000) * |L0| :=
          mul_le_mul_of_nonneg_right huu (abs_nonneg L0)
        nlinarith only [h3, hLqR, hqA, h4, h5, hu_L, hu0R, mul_nonneg hu0R (abs_nonneg L0)]
      have hLq' : |(Lq : ℝ)| ≤ |L0| + 241 / 10 * (u32q : ℝ) * |L0| := by
        have h3 := abs_sub_abs_le_abs_sub (Lq : ℝ) L0
        linarith only [h3, hLqL]
      have hyLq2 : |(y : ℝ) * (Lq : ℝ)| ≤ (1 + 241 / 10 * (u32q : ℝ)) * |(y : ℝ) * L0| := by
        rw [abs_mul, abs_mul]
        calc |(y : ℝ)| * |(Lq : ℝ)| ≤ |(y : ℝ)| * (|L0| + 241 / 10 * (u32q : ℝ) * |L0|) :=
              mul_le_mul_of_nonneg_left hLq' (abs_nonneg _)
          _ = (1 + 241 / 10 * (u32q : ℝ)) * (|(y : ℝ)| * |L0|) := by ring
      have hyLq : |(y : ℝ) * (Lq : ℝ)| ≤ 101 := by
        have h3 := mul_le_mul_of_nonneg_left hτ (by positivity : (0 : ℝ) ≤ 1 + 241 / 10 * (u32q : ℝ))
        linarith only [hyLq2, h3, hu7]
      have hyLqQ : |y * Lq| ≤ 1000 := by
        have : |((y * Lq : ℚ) : ℝ)| ≤ 1000 := by push_cast; linarith only [hyLq]
        exact_mod_cast this
      have hte := round32_error (y * Lq) (lt_maxMag hyLqQ)
      have ht : expoStage M E y = round32 (y * Lq) := rfl
      have hte' : |((expoStage M E y : ℚ) : ℝ) - (y : ℝ) * (Lq : ℝ)| ≤
          (u32q : ℝ) * |(y : ℝ) * (Lq : ℝ)| + (eta32q : ℝ) := by
        rw [ht]
        have h : |((round32 (y * Lq) - y * Lq : ℚ) : ℝ)| ≤ ((u32q * |y * Lq| + eta32q : ℚ) : ℝ) := by
          rw [← Rat.cast_abs]; exact_mod_cast hte
        push_cast at h; exact h
      have e1 : (y : ℝ) * (Lq : ℝ) - (y : ℝ) * L0 = (y : ℝ) * ((Lq : ℝ) - L0) := by ring
      have hyd : |(y : ℝ) * ((Lq : ℝ) - L0)| ≤ 241 / 10 * (u32q : ℝ) * |(y : ℝ) * L0| := by
        rw [abs_mul, abs_mul]
        calc |(y : ℝ)| * |(Lq : ℝ) - L0| ≤ |(y : ℝ)| * (241 / 10 * (u32q : ℝ) * |L0|) :=
              mul_le_mul_of_nonneg_left hLqL (abs_nonneg _)
          _ = 241 / 10 * (u32q : ℝ) * (|(y : ℝ)| * |L0|) := by ring
      have h5 := abs_sub_le ((expoStage M E y : ℚ) : ℝ) ((y : ℝ) * (Lq : ℝ)) ((y : ℝ) * L0)
      rw [e1] at h5
      have h6 := mul_le_mul_of_nonneg_left hyLq2 hu0R
      have hττ : (u32q : ℝ) * (u32q : ℝ) * |(y : ℝ) * L0| ≤ (u32q : ℝ) * (1 / 10000000) * |(y : ℝ) * L0| :=
        mul_le_mul_of_nonneg_right huu (abs_nonneg _)
      nlinarith only [h5, hte', hyd, h6, hττ, hu0R, mul_nonneg hu0R (abs_nonneg ((y : ℝ) * L0))]
  have hτa := abs_nonneg ((y : ℝ) * L0)
  have het : |((expoStage M E y : ℚ) : ℝ) - (y : ℝ) * L0| ≤ 1 / 100 := by
    have h8 : 252 / 10 * (u32q : ℝ) * |(y : ℝ) * L0| ≤ 252 / 10 * (u32q : ℝ) * 100 :=
      mul_le_mul_of_nonneg_left hτ (by positivity)
    linarith only [hexp, h8, hηR, huu, hu7, hu0R]
  have hstage := exp2Stage_error (expoStage M E y) k ((y : ℝ) * L0) hk het
  rw [hx, hpm]
  refine hstage.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [hexp, hηR, huu, hu7, hu0R, hτa]

end MtlxSpec.LightBsdf.Pow
