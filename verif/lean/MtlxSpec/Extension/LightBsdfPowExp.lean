import MtlxSpec.Extension.LightBsdfPowRound

/-! EXT-SUPPORT: EXT-003 — error of the walk's `exp2` on the reduced range. -/
namespace MtlxSpec.LightBsdf.Pow
open MtlxSpec.Binary32 MtlxSpec.VerifiedTrig

/-- Coefficient lists related entrywise within `δ`. -/
inductive Near (δ : ℚ) : List ℚ → List ℚ → Prop
  | nil : Near δ [] []
  | cons {c d cs ds} : |c - d| ≤ δ → Near δ cs ds → Near δ (c :: cs) (d :: ds)

/-- Perturbing coefficients by `δ` moves the polynomial by at most `δ / (1 - Z)`. -/
theorem hornerQ_near (z Z δ : ℚ) (hz : |z| ≤ Z) (hZ : 0 ≤ Z) (hZ1 : Z < 1) (hδ : 0 ≤ δ) :
    ∀ {cs ds : List ℚ}, Near δ cs ds → |hornerQ cs z - hornerQ ds z| ≤ δ / (1 - Z) := by
  intro cs ds h
  induction h with
  | nil =>
    simp only [hornerQ, sub_self, abs_zero]
    exact div_nonneg hδ (by linarith)
  | @cons c d cs ds hcd _ ih =>
    simp only [hornerQ]
    have e : c + z * hornerQ cs z - (d + z * hornerQ ds z) =
        (c - d) + z * (hornerQ cs z - hornerQ ds z) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : |z * (hornerQ cs z - hornerQ ds z)| ≤ Z * (δ / (1 - Z)) := by
      rw [abs_mul]; exact mul_le_mul hz ih (abs_nonneg _) hZ
    have h1m : (0 : ℚ) < 1 - Z := by linarith
    have : δ + Z * (δ / (1 - Z)) = δ / (1 - Z) := by field_simp; ring
    linarith

/-- Rational form of the exp2 coefficient `(ln2Approx)^k / k!`. -/
def expCq (k : ℕ) : ℚ := ln2Approx ^ k / (k.factorial : ℚ)

theorem expC_eq (k : ℕ) : expC k = (expCq k : ℝ) := by
  simp [expC, expCq]

/-- The binary32 coefficient list of `lb_exp2`: the leading one, then `expCq 1 … expCq 6`
rounded to binary32. -/
def expCoefs : List ℚ :=
  [1, round32 (expCq 1), round32 (expCq 2), round32 (expCq 3), round32 (expCq 4),
    round32 (expCq 5), round32 (expCq 6)]

theorem expCoefs_exact : ∀ c ∈ expCoefs, |c| ≤ 1 ∧ round32 c = c := by
  intro c hc
  simp only [expCoefs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> decide +kernel

/-- The exact coefficients `1, expCq 1, …, expCq 6`. -/
def expExact : List ℚ :=
  [expCq 0, expCq 1, expCq 2, expCq 3, expCq 4, expCq 5, expCq 6]

private theorem expCq_le (k : ℕ) (hk : k ≤ 6) : |expCq k| ≤ 1 := by
  interval_cases k <;> norm_num [expCq, ln2Approx, Nat.factorial, abs_of_nonneg]

private theorem round32_coef (k : ℕ) (hk : k ≤ 6) :
    |round32 (expCq k) - expCq k| ≤ u32q + eta32q := by
  have h := round32_error (expCq k) (lt_maxMag ((expCq_le k hk).trans (by norm_num)))
  have := mul_le_mul_of_nonneg_left (expCq_le k hk) u32q_nonneg
  linarith

theorem expCoefs_near : Near (u32q + eta32q) expCoefs expExact := by
  have h0 : |(1 : ℚ) - expCq 0| ≤ u32q + eta32q := by
    have := u32q_nonneg; have := eta32q_nonneg
    norm_num [expCq]
    linarith
  simp only [expCoefs, expExact]
  refine Near.cons h0 ?_
  refine Near.cons (round32_coef 1 (by norm_num)) ?_
  refine Near.cons (round32_coef 2 (by norm_num)) ?_
  refine Near.cons (round32_coef 3 (by norm_num)) ?_
  refine Near.cons (round32_coef 4 (by norm_num)) ?_
  refine Near.cons (round32_coef 5 (by norm_num)) ?_
  refine Near.cons (round32_coef 6 (by norm_num)) ?_
  exact Near.nil


private theorem eta_small : eta32q ≤ u32q / 1000 := by unfold eta32q u32q pow2; norm_num

private theorem u_real : (u32q : ℝ) = (1 / 2) ^ 24 := by norm_num [u32q, pow2]

theorem hornerQ_expExact (f : ℚ) : ((hornerQ expExact f : ℚ) : ℝ) = expPoly (f : ℝ) := by
  have h0 : (expCq 0 : ℝ) = 1 := by norm_num [expCq]
  simp only [expExact, hornerQ, expPoly, expC_eq]
  push_cast
  rw [h0]
  ring

/-- **exp2 on the reduced range.** For `|f| ≤ 13/25` the binary32 polynomial of `lb_exp2`
is within `22 · 2^-24` of `2^f` (about `1.3 · 10^-6`, below `2^-19.5`). -/
theorem exp2_poly_error (f : ℚ) (hf : |f| ≤ 13 / 25) :
    |((rh expCoefs f : ℚ) : ℝ) - (2 : ℝ) ^ (f : ℝ)| ≤ 22 * (u32q : ℝ) := by
  have hu := u32q_nonneg
  have hu1 := u32q_le
  have hη := eta32q_nonneg
  have hηs := eta_small
  have hrh := rh_error f (13 / 25) 1 (13 * u32q) hf (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num; nlinarith) (by nlinarith) expCoefs expCoefs_exact
  have hnear := hornerQ_near f (13 / 25) (u32q + eta32q) hf (by norm_num) (by norm_num)
    (by linarith) expCoefs_near
  have hser := expPoly_error (f := (f : ℝ)) (by have := (Rat.cast_le (K := ℝ)).2 hf; push_cast at this; exact this)
  rw [← hornerQ_expExact] at hser
  have h1 : |rh expCoefs f - hornerQ expCoefs f| ≤ 13 * u32q := hrh.1
  have h2 : |hornerQ expCoefs f - hornerQ expExact f| ≤ (u32q + eta32q) * (25 / 12) := by
    have := hnear; norm_num at this ⊢; linarith
  have h3 : |((rh expCoefs f : ℚ) : ℝ) - ((hornerQ expExact f : ℚ) : ℝ)| ≤ 16 * (u32q : ℝ) := by
    have : |rh expCoefs f - hornerQ expExact f| ≤ 16 * u32q := by
      have := abs_sub_le (rh expCoefs f) (hornerQ expCoefs f) (hornerQ expExact f)
      linarith
    have h3' : |(((rh expCoefs f - hornerQ expExact f : ℚ)) : ℝ)| ≤ ((16 * u32q : ℚ) : ℝ) := by
      rw [← Rat.cast_abs]; exact_mod_cast this
    push_cast at h3' ⊢
    exact h3'
  have h6 : (3 : ℝ) * (1 / 2) ^ 23 = 6 * (u32q : ℝ) := by rw [u_real]; norm_num
  have := abs_sub_le (((rh expCoefs f : ℚ) : ℝ)) (((hornerQ expExact f : ℚ) : ℝ)) ((2 : ℝ) ^ (f : ℝ))
  linarith

end MtlxSpec.LightBsdf.Pow
