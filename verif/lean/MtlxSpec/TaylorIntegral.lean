import MtlxSpec.JetMidpoint

/-
# Second-order certified interval integration (1D)

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

`integral_le_taylor_mid` turns the pointwise Taylor remainder of `RealSecondJet`
(`taylor_remainder_of_correct`) into an upper bound on a 1D interval integral:
the linear term integrates to zero at the midpoint and the quadratic remainder
contributes `M (b-a)^3 / 24`.  A uniform partition of size h then has total
error O(h^2) instead of the O(h) of first-order `RectangleRangeContains` boxes.
This is the ingredient needed for a feasible tight bound on the sampling-path
error integral.
-/
set_option maxHeartbeats 2000000
namespace MtlxSpec.Certified
open Real MeasureTheory Set intervalIntegral MtlxSpec.Transport

/-- Second-order midpoint upper bound for a 1D interval integral. -/
theorem integral_le_taylor_mid (j : RealSecondJet) (a b M : ℝ) (hab : a < b)
    (hc : ∀ x ∈ Icc a b, j.CorrectAt x)
    (hM : ∀ x ∈ Icc a b, |j.second x| ≤ M) :
    ∫ x in a..b, j.value x ≤ (b - a) * j.value ((a + b) / 2) + M * (b - a) ^ 3 / 24 := by
  let m := (a + b) / 2
  have hm : m ∈ Icc a b := by dsimp [m]; constructor <;> linarith
  have hupper : ∀ x ∈ Icc a b,
      j.value x ≤ j.value m + j.first m * (x - m) + M / 2 * (x - m) ^ 2 := by
    intro x hx
    have h := j.taylor_remainder_of_correct a b m M hm hc hM x hx
    nlinarith [(abs_le.mp h).2]
  have hfj : IntervalIntegrable (fun x => j.value x) volume a b := by
    have hc' : ContinuousOn j.value (uIcc a b) := by
      simpa [uIcc_of_le hab.le] using (j.contDiffOn_one_of_correct a b hab hc).continuousOn
    exact hc'.intervalIntegrable
  have hgj : IntervalIntegrable (fun x => j.value m + j.first m * (x - m) + M / 2 * (x - m) ^ 2)
      volume a b := by
    have hcont : Continuous (fun x : ℝ => j.value m + j.first m * (x - m) + M / 2 * (x - m) ^ 2) := by
      fun_prop
    exact hcont.intervalIntegrable a b
  have hint : (∫ x in a..b, j.value x) ≤
      ∫ x in a..b, (j.value m + j.first m * (x - m) + M / 2 * (x - m) ^ 2) := by
    exact intervalIntegral.integral_mono_on hab.le hfj hgj hupper
  have hlin : (∫ x in a..b, (x - m)) = 0 := by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y => (y - m) ^ 2 / 2) (x - m) x := by
      intro x hx
      have h := (((hasDerivAt_id x).sub (hasDerivAt_const x m)).pow 2).div_const 2
      convert h using 1
      · funext y; simp [id]
      · simp [id]
    rw [show (∫ x in a..b, (x - m)) = ((b - m) ^ 2 / 2 - (a - m) ^ 2 / 2) from by
      have hi : IntervalIntegrable (fun x : ℝ => x - m) volume a b :=
        (continuous_id.sub continuous_const).intervalIntegrable a b
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    dsimp [m]; ring
  have hquad : (∫ x in a..b, (x - m) ^ 2) = (b - a) ^ 3 / 12 := by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y => (y - m) ^ 3 / 3) ((x - m) ^ 2) x := by
      intro x hx
      have h := (((hasDerivAt_id x).sub (hasDerivAt_const x m)).pow 3).div_const 3
      convert h using 1
      · funext y; simp [id]
      · simp [id]
    rw [show (∫ x in a..b, (x - m) ^ 2) = ((b - m) ^ 3 / 3 - (a - m) ^ 3 / 3) from by
      have hi : IntervalIntegrable (fun x : ℝ => (x - m) ^ 2) volume a b := by
        have hc : Continuous (fun x : ℝ => (x - m) ^ 2) := by fun_prop
        exact hc.intervalIntegrable a b
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    dsimp [m]; ring
  have h1int : IntervalIntegrable (fun x : ℝ => j.first m * (x - m)) volume a b := by
    have hc : Continuous (fun x : ℝ => j.first m * (x - m)) := by fun_prop
    exact hc.intervalIntegrable a b
  have h2int : IntervalIntegrable (fun x : ℝ => M / 2 * (x - m) ^ 2) volume a b := by
    have hc : Continuous (fun x : ℝ => M / 2 * (x - m) ^ 2) := by fun_prop
    exact hc.intervalIntegrable a b
  have hcalc : (∫ x in a..b, (j.value m + j.first m * (x - m) + M / 2 * (x - m) ^ 2)) =
      (b - a) * j.value m + M * (b - a) ^ 3 / 24 := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add h1int) h2int]
    rw [intervalIntegral.integral_add intervalIntegrable_const h1int]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hlin, mul_zero, add_zero,
      intervalIntegral.integral_const_mul, hquad]
    ring
  exact hint.trans_eq hcalc

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Real MeasureTheory Set intervalIntegral MtlxSpec.Transport

/-- Partition certifier in 1D: sum second-order midpoint bounds over adjacent intervals. -/
theorem integral_le_partition_mid (f : ℝ → ℝ) (a : ℕ → ℝ) (j : ℕ → RealSecondJet)
    (n : ℕ) (M : ℝ)
    (hmono : ∀ k ∈ Finset.Ico 0 n, a k < a (k + 1))
    (hval : ∀ k ∈ Finset.Ico 0 n, ∀ x ∈ Icc (a k) (a (k + 1)), (j k).value x = f x)
    (hcorr : ∀ k ∈ Finset.Ico 0 n, ∀ x ∈ Icc (a k) (a (k + 1)), (j k).CorrectAt x)
    (hsec : ∀ k ∈ Finset.Ico 0 n, ∀ x ∈ Icc (a k) (a (k + 1)), |(j k).second x| ≤ M)
    (hint : ∀ k ∈ Set.Ico 0 n, IntervalIntegrable f volume (a k) (a (k + 1))) :
    ∫ x in a 0..a n, f x ≤
      ∑ k ∈ Finset.Ico 0 n, ((a (k + 1) - a k) * f ((a k + a (k + 1)) / 2) +
        M * (a (k + 1) - a k) ^ 3 / 24) := by
  have hsumint : (∑ k ∈ Finset.Ico 0 n, ∫ x in a k..a (k + 1), f x) = ∫ x in a 0..a n, f x :=
    sum_integral_adjacent_intervals_Ico (by omega : 0 ≤ n) hint
  rw [← hsumint]
  apply Finset.sum_le_sum
  intro k hk
  have h := integral_le_taylor_mid (j k) (a k) (a (k + 1)) M (hmono k hk)
    (hcorr k hk) (hsec k hk)
  rw [hval k hk ((a k + a (k + 1)) / 2) (by constructor <;> linarith [(hmono k hk).le])] at h
  have hcongr : (∫ x in a k..a (k + 1), (j k).value x) = ∫ x in a k..a (k + 1), f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hval k hk x (by simpa [uIcc_of_le (hmono k hk).le] using hx)
  rw [hcongr] at h
  simpa using h

end MtlxSpec.Certified
