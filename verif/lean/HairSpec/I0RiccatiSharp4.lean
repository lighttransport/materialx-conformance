import HairSpec.I0RiccatiLimit
import HairSpec.I0RiccatiInit

/-!
# Uniform three-term residual from the value at `z = 4`

`R = A₃ - log I₀` is nonpositive and monotone on `[4, ∞)` (`hairRicResid_nonpos`,
`hairRicResid_mono`), so `|R(z)| ≤ |R(4)|` for every `z ≥ 4`. A 16-term enclosure
of `I₀(4)` gives `R(4) ≥ -886·10⁻⁶` (true `-8.850e-4`), tightening the uniform
constant from `5/4096 ≈ 1.221e-3` (`5/(16z⁴)` at `z = 4`).
-/

namespace HairSpec

open Real

/-- `I₀(4) ≤ 11.30192196` from 16 series terms and a geometric tail
(true `11.3019219521…`). -/
theorem hairBesselI0_four_upper_sharp : hairBesselI0 4 ≤ 1130192196 / 100000000 := by
  rw [hairBesselI0_four_eq]
  refine (tsum_le_partial_add_tail fI0_nonneg summable_fI0 16 (by norm_num) (by norm_num)
    (fun n hn => fI0_ratio (by omega))).trans ?_
  simp [Finset.sum_range_succ, fI0, Nat.factorial]
  norm_num

/-- The residual at the branch point: `A₃(4) - log I₀(4) ≥ -886·10⁻⁶`. -/
theorem hairRicResid_four_ge : -(886 / 10 ^ 6 : ℝ) ≤ hairRicResid 4 := by
  have hI0 : 0 < hairBesselI0 4 := by
    have := hairBesselI0_four_enclosure.1; linarith
  have hU := hairBesselI0_four_upper_sharp
  set y : ℝ := 2 * (1 / 32 + 1 / 256 + 25 / 24576 + 886 / 10 ^ 6) with hy
  have hy0 : 0 ≤ y := by rw [hy]; norm_num
  -- `U² · 8π ≤ e⁸ · e^y`
  have he1 := Real.exp_one_gt_d9
  have hey := Real.sum_le_exp_of_nonneg hy0 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hey
  have hpi := Real.pi_lt_d6
  have hprod : hairBesselI0 4 ^ 2 * (8 * π) ≤ exp 1 ^ 8 * exp y := by
    have h1 : hairBesselI0 4 ^ 2 ≤ (1130192196 / 100000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hI0.le hU 2
    have h2 : (2.7182818283 : ℝ) ^ 8 ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he1.le 8
    have hpos : 0 < π := Real.pi_pos
    have hc : (1130192196 / 100000000 : ℝ) ^ 2 * (8 * 3.141593) ≤
        (2.7182818283 : ℝ) ^ 8 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
      rw [hy]; norm_num
    have hey' : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ exp y := by
      have : (0 : ℝ) + 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ exp y := by
        convert hey using 2; norm_num
      linarith
    calc hairBesselI0 4 ^ 2 * (8 * π)
        ≤ (1130192196 / 100000000 : ℝ) ^ 2 * (8 * 3.141593) := by
          apply mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ ≤ (2.7182818283 : ℝ) ^ 8 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := hc
      _ ≤ exp 1 ^ 8 * exp y :=
          mul_le_mul h2 hey' (by positivity) (by positivity)
  have hexp : exp 1 ^ 8 * exp y = exp (8 + y) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [hexp] at hprod
  have hlog := Real.log_le_log (by positivity) hprod
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  unfold hairRicResid hairAsym3
  have h8 : Real.log (2 * π * 4) = Real.log (8 * π) := by ring_nf
  rw [h8]
  rw [hy] at hlog
  push_cast at hlog
  nlinarith [hlog]

/-- **Uniform residual on `z ≥ 4`:** `-886·10⁻⁶ ≤ A₃(z) - log I₀(z) ≤ 0`. -/
theorem hairRicResid_ge_sharp {z : ℝ} (hz : 4 ≤ z) : -(886 / 10 ^ 6 : ℝ) ≤ hairRicResid z :=
  hairRicResid_four_ge.trans
    (hairRicResid_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz) hz)

/-- **Sharp uniform three-term bound:** `|A₃(z) - log I₀(z)| ≤ 886·10⁻⁶` for `z ≥ 4`
(true worst case `8.850e-4`, at `z = 4`). -/
theorem logI0_asymptotic_three_term_bound_sharp {z : ℝ} (hz : 4 ≤ z) :
    |(z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2) + 25 / (384 * z ^ 3)) -
        Real.log (hairBesselI0 z)| ≤ 886 / 10 ^ 6 := by
  have h1 := hairRicResid_nonpos hz
  have h2 := hairRicResid_ge_sharp hz
  rw [abs_le]
  unfold hairRicResid hairAsym3 at h1 h2
  constructor <;> linarith

end HairSpec
