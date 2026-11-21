import MtlxSpec.SamplingGoodDomain
set_option maxHeartbeats 1000000

/-
# Monotonicity of the Smith-mask error bound

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

The good-set mask obligation is: a direction with `nl >= 1/16` has mask relative error at most
`1/10000`.  `SamplingGoodDomain.epsG_at_nl_cutoff` proves the bound at the cutoff error
`dotErr u 0 / (1/16)`; this module proves `epsG` monotone in its input error, so the cutoff
bound propagates to every error below it.  `epsG_small` packages the result at the clean
uniform cutoff `e <= 1/100000` (which dominates `dotErr u 0 / (1/16) = 5.72e-6`).

All proofs are kernel-checked rational arithmetic (`norm_num`, `nlinarith`, `gcongr`); no
`native_decide` and no compiler-trust axioms.  The heartbeat override is per theorem so a
failing tactic fails fast rather than burning the whole budget.
-/

namespace MtlxSpec.Certified
open Real

theorem epsQ_nonneg {u e : ℝ} (hu : 0 ≤ u) (he : 0 ≤ e) :
    0 ≤ MtlxSpec.LobeError.epsQ u e := by
  unfold MtlxSpec.LobeError.epsQ
  positivity

theorem epsQ_mono {u e₁ e₂ : ℝ} (hu : 0 ≤ u) (h0 : 0 ≤ e₁) (h12 : e₁ ≤ e₂) :
    MtlxSpec.LobeError.epsQ u e₁ ≤ MtlxSpec.LobeError.epsQ u e₂ := by
  unfold MtlxSpec.LobeError.epsQ
  have h12' : (1 + e₁) ≤ (1 + e₂) := by linarith
  have hsq : (1 + e₁) ^ 2 ≤ (1 + e₂) ^ 2 := by
    have h : (1 + e₁) ≤ (1 + e₂) := by linarith
    have h' : (0 : ℝ) ≤ 1 + e₁ := by linarith
    nlinarith
  have hesq : e₁ ^ 2 ≤ e₂ ^ 2 := by nlinarith
  have hu3 : (0 : ℝ) ≤ (1 + u) ^ 3 := by positivity
  have hc1 : (0 : ℝ) ≤ 2 * u + u ^ 2 := by positivity
  have hc2 : (0 : ℝ) ≤ 3 * u := by linarith
  have hc3 : (0 : ℝ) ≤ (1 + u) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hu3,
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hc1 hc3),
    mul_le_mul_of_nonneg_left hsq hc2,
    mul_le_mul_of_nonneg_left h12' (by linarith : (0:ℝ) ≤ u)]

theorem epsQ_le_small {u e : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000) (he : 0 ≤ e) (he1 : e ≤ 1 / 1000) :
    MtlxSpec.LobeError.epsQ u e ≤ 1 / 10 := by
  unfold MtlxSpec.LobeError.epsQ
  have h1e : (1 + e) ^ 2 ≤ 1003 / 1000 := by
    have h : (1 + e) ^ 2 ≤ (1 + 1 / 1000 : ℝ) ^ 2 := by gcongr
    nlinarith
  have h1u : (1 + u) ^ 3 ≤ 1004 / 1000 := by
    have h : (1 + u) ^ 3 ≤ (1 + 1 / 1000 : ℝ) ^ 3 := by gcongr
    nlinarith
  have h1u' : (1 + u) ≤ 1001 / 1000 := by linarith
  have h2u : 2 * u + u ^ 2 ≤ 2002 / 1000000 := by nlinarith
  have hp1 : u * ((1 + u) + (1 + u) ^ 3 * (1 + e) ^ 2) ≤ 1 / 1000 * 3 := by
    have hprod : (1 + u) ^ 3 * (1 + e) ^ 2 ≤ 6 / 5 := by nlinarith
    have hb : (1 + u) + (1 + u) ^ 3 * (1 + e) ^ 2 ≤ 3 := by linarith
    exact mul_le_mul hu1 hb (by positivity) (by norm_num)
  have hp2 : (2 * u + u ^ 2) * (1 + u) * (1 + e) ^ 2 ≤ 1 / 100 := by nlinarith
  have hp3 : 3 * u * (1 + e) ^ 2 ≤ 1 / 100 := by nlinarith
  have hp4 : 2 * e + e ^ 2 ≤ 1 / 100 := by nlinarith
  linarith

theorem epsG_mono {u e₁ e₂ : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000)
    (h0 : 0 ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 1 / 1000) :
    MtlxSpec.LobeError.epsG u e₁ ≤ MtlxSpec.LobeError.epsG u e₂ := by
  have he2 : 0 ≤ e₂ := le_trans h0 h12
  have hq : MtlxSpec.LobeError.epsQ u e₁ ≤ MtlxSpec.LobeError.epsQ u e₂ := epsQ_mono hu h0 h12
  have hq1n : 0 ≤ MtlxSpec.LobeError.epsQ u e₁ := epsQ_nonneg hu h0
  have hq2n : 0 ≤ MtlxSpec.LobeError.epsQ u e₂ := epsQ_nonneg hu he2
  have hq2le : MtlxSpec.LobeError.epsQ u e₂ ≤ 1 / 10 := epsQ_le_small hu hu1 he2 h2
  set q1 := MtlxSpec.LobeError.epsQ u e₁ with hq1
  set q2 := MtlxSpec.LobeError.epsQ u e₂ with hq2
  have hq' : q1 ≤ q2 := hq
  set s1 := q1 + u * (1 + q1) with hs1
  set s2 := q2 + u * (1 + q2) with hs2
  have hs : s1 ≤ s2 := by
    have : u * q1 ≤ u * q2 := mul_le_mul_of_nonneg_left hq' hu
    rw [hs1, hs2]; linarith
  have hs1n : 0 ≤ s1 := by rw [hs1]; nlinarith
  have hs2n : 0 ≤ s2 := by rw [hs2]; nlinarith
  have hs2le : s2 ≤ 1 / 8 := by rw [hs2]; nlinarith
  set r1 := (1 + e₁) * (1 + s1) * (1 + u) - 1 with hr1
  set r2 := (1 + e₂) * (1 + s2) * (1 + u) - 1 with hr2
  have hr : r1 ≤ r2 := by
    have h1 : (1 + e₁) ≤ (1 + e₂) := by linarith
    have h3 : (0 : ℝ) ≤ 1 + u := by linarith
    have h5 : (0 : ℝ) ≤ 1 + s1 := by linarith
    have hs' : (1 + s1) ≤ (1 + s2) := by linarith
    have hm : (1 + e₁) * (1 + s1) ≤ (1 + e₂) * (1 + s2) := mul_le_mul h1 hs' h5 (by linarith)
    rw [hr1, hr2]
    have := mul_le_mul_of_nonneg_left hm h3
    linarith
  have hr2le : r2 ≤ 1 / 7 := by
    have h6 : (1 + s2) ≤ 1 + 1 / 8 := by linarith
    have h7 : (1 + e₂) ≤ 1 + 1 / 1000 := by linarith
    have h8 : (1 + u) ≤ 1 + 1 / 1000 := by linarith
    have h10 : (0 : ℝ) ≤ 1 + s2 := by linarith
    have hm : (1 + e₂) * (1 + s2) ≤ (1 + 1 / 1000) * (1 + 1 / 8) := mul_le_mul h7 h6 h10 (by norm_num)
    have hm2 : (1 + e₂) * (1 + s2) * (1 + u) ≤ (1 + 1 / 1000) * (1 + 1 / 8) * (1 + 1 / 1000) :=
      mul_le_mul hm h8 (by linarith) (by norm_num)
    rw [hr2]; linarith
  set d1 := r1 + u * (1 + r1) with hd1
  set d2 := r2 + u * (1 + r2) with hd2
  have hd : d1 ≤ d2 := by
    have : u * r1 ≤ u * r2 := mul_le_mul_of_nonneg_left hr hu
    rw [hd1, hd2]; linarith
  have hd2le : d2 ≤ 1 / 6 := by rw [hd2]; nlinarith
  have hd1p : 0 < 1 - d1 := by linarith
  have hd2p : 0 < 1 - d2 := by linarith
  set n1 := (1 + ((1 + e₁) * (1 + e₁) * (1 + u) - 1)) * (1 + u) + d1 - 1 with hn1
  set n2 := (1 + ((1 + e₂) * (1 + e₂) * (1 + u) - 1)) * (1 + u) + d2 - 1 with hn2
  have hn : n1 ≤ n2 := by
    have he1 : (1 + e₁) * (1 + e₁) ≤ (1 + e₂) * (1 + e₂) := by
      have h1 : (1 + e₁) ≤ (1 + e₂) := by linarith
      have h2' : (0 : ℝ) ≤ 1 + e₁ := by linarith
      nlinarith
    have h3 : (0 : ℝ) ≤ 1 + u := by linarith
    have hm : (1 + e₁) * (1 + e₁) * (1 + u) ≤ (1 + e₂) * (1 + e₂) * (1 + u) :=
      mul_le_mul he1 le_rfl h3 (by nlinarith)
    have hm' : (1 + ((1 + e₁) * (1 + e₁) * (1 + u) - 1)) ≤
        (1 + ((1 + e₂) * (1 + e₂) * (1 + u) - 1)) := by linarith
    have hm2 : (1 + ((1 + e₁) * (1 + e₁) * (1 + u) - 1)) * (1 + u) ≤
        (1 + ((1 + e₂) * (1 + e₂) * (1 + u) - 1)) * (1 + u) :=
      mul_le_mul_of_nonneg_right hm' h3
    rw [hn1, hn2]; linarith
  have hr2n : 0 ≤ r2 := by
    rw [hr2]
    have h8 : (1:ℝ) ≤ 1 + s2 := by linarith
    have h9 : (0:ℝ) ≤ 1 + e₂ := by linarith
    have h10 : (0:ℝ) ≤ 1 + u := by linarith
    nlinarith [mul_nonneg h9 (by linarith : (0:ℝ) ≤ 1 + s2)]
  have hn2n : 0 ≤ n2 := by
    rw [hn2]
    have hA : (0:ℝ) ≤ (1 + e₂) * (1 + e₂) * (1 + u) - 1 := by nlinarith
    have hB : (0:ℝ) ≤ d2 := by rw [hd2]; nlinarith
    nlinarith
  change n1 / (1 - d1) ≤ n2 / (1 - d2)
  rw [div_le_iff₀ hd1p]
  rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ hd2p]
  have hm1 : n1 * (1 - d2) ≤ n2 * (1 - d2) := mul_le_mul_of_nonneg_right hn (by linarith)
  have hm2 : n2 * (1 - d2) ≤ n2 * (1 - d1) := mul_le_mul_of_nonneg_left (by linarith) hn2n
  linarith


/-- Uniform good-set mask bound: `epsG` at any error up to `1/100000` is at most `1/10000`.
    Combined with `epsG_at_nl_cutoff` this closes the leaf-level mask-error obligation. -/
theorem epsG_small {e : ℝ} (h0 : 0 ≤ e) (he : e ≤ 1 / 100000) :
    MtlxSpec.LobeError.epsG ((2 : ℝ)⁻¹ ^ 24) e ≤ 1 / 10000 := by
  have hm := epsG_mono (u := (2 : ℝ)⁻¹ ^ 24) (by positivity) (by norm_num) h0 he (by norm_num)
  have hnum : MtlxSpec.LobeError.epsG ((2 : ℝ)⁻¹ ^ 24) (1 / 100000) ≤ 1 / 10000 := by
    unfold MtlxSpec.LobeError.epsG MtlxSpec.LobeError.epsQ
    norm_num
  exact hm.trans hnum

end MtlxSpec.Certified
