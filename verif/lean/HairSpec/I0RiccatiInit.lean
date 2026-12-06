import HairSpec.I0SeriesI1
import HairSpec.I0RiccatiBarrier

/-!
# Initial data for the Riccati comparison at `z = 4`

Rigorous partial-sum-plus-geometric-tail bounds for `I₀(4)` and `I₁(4)` give
`0 ≤ ρ(4) ≤ K(4)`, i.e. `a(4) - K(4) ≤ I₁(4)/I₀(4) ≤ a(4)`.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Partial sum plus geometric tail. -/
theorem tsum_le_partial_add_tail {f : ℕ → ℝ} (_hf0 : ∀ n, 0 ≤ f n) (hs : Summable f) (N : ℕ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hr : ∀ n, N ≤ n → f (n + 1) ≤ c * f n) :
    ∑' n, f n ≤ ∑ n ∈ Finset.range N, f n + f N / (1 - c) := by
  have hk : ∀ k : ℕ, f (k + N) ≤ c ^ k * f N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc f (k + 1 + N) = f ((k + N) + 1) := by ring_nf
        _ ≤ c * f (k + N) := hr _ (by omega)
        _ ≤ c * (c ^ k * f N) := mul_le_mul_of_nonneg_left ih hc0
        _ = c ^ (k + 1) * f N := by ring
  have hsum := hs.sum_add_tsum_nat_add N
  have hgeo : Summable (fun k : ℕ => c ^ k * f N) :=
    (summable_geometric_of_lt_one hc0 hc1).mul_right _
  have htail : ∑' k, f (k + N) ≤ ∑' k : ℕ, c ^ k * f N :=
    ((summable_nat_add_iff N).2 hs).tsum_le_tsum hk hgeo
  have hg : ∑' k : ℕ, c ^ k * f N = f N / (1 - c) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hc0 hc1]
    field_simp
  linarith

/-- I₀ series terms at `z = 4`. -/
noncomputable def fI0 (n : ℕ) : ℝ := (4 : ℝ) ^ n / (n.factorial : ℝ) ^ 2

/-- I₁ series terms at `z = 4`. -/
noncomputable def fI1 (m : ℕ) : ℝ :=
  2 * (4 : ℝ) ^ m / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))

theorem fI0_nonneg (n : ℕ) : 0 ≤ fI0 n := by unfold fI0; positivity
theorem fI1_nonneg (n : ℕ) : 0 ≤ fI1 n := by unfold fI1; positivity

theorem hairBesselI0_four_eq : hairBesselI0 4 = ∑' n, fI0 n := by
  unfold hairBesselI0 besselI0Term fI0
  congr 1
  funext n
  norm_num

theorem summable_fI0 : Summable fI0 := by
  have h := besselI0Term_summable 4
  have : besselI0Term 4 = fI0 := by
    funext n
    unfold besselI0Term fI0
    norm_num
  rwa [this] at h

theorem besselI0TermDeriv_succ (m : ℕ) :
    besselI0TermDeriv 4 (m + 1) = fI1 m := by
  unfold besselI0TermDeriv fI1
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have h1 : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  field_simp
  norm_num

theorem hairBesselI1_four_eq : hairBesselI1 4 = ∑' m, fI1 m := by
  rw [hairBesselI1_eq_tsum, (summable_besselI0TermDeriv 4).tsum_eq_zero_add]
  have h0 : besselI0TermDeriv 4 0 = 0 := by simp [besselI0TermDeriv]
  rw [h0, zero_add]
  exact tsum_congr (fun m => besselI0TermDeriv_succ m)

theorem summable_fI1 : Summable fI1 := by
  have h := (summable_nat_add_iff 1).2 (summable_besselI0TermDeriv 4)
  have : (fun n => besselI0TermDeriv 4 (n + 1)) = fI1 := by
    funext m; exact besselI0TermDeriv_succ m
  rwa [this] at h

theorem fI0_ratio {n : ℕ} (hn : 8 ≤ n) : fI0 (n + 1) ≤ (1 / 20) * fI0 n := by
  unfold fI0
  rw [Nat.factorial_succ]
  push_cast
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have : (4 : ℝ) ^ (n + 1) = 4 * 4 ^ n := by ring
  rw [this]
  field_simp
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n, mul_pos hf hf]

theorem fI1_ratio {n : ℕ} (hn : 8 ≤ n) : fI1 (n + 1) ≤ (1 / 20) * fI1 n := by
  unfold fI1
  rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  push_cast
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have : (4 : ℝ) ^ (n + 1) = 4 * 4 ^ n := by ring
  rw [this]
  field_simp
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n, mul_pos hf hf]

/-- Bounds on `I₀(4)` from 8 terms plus a geometric tail. -/
theorem hairBesselI0_four_bounds :
    (∑ n ∈ Finset.range 8, fI0 n) ≤ hairBesselI0 4 ∧
      hairBesselI0 4 ≤ (∑ n ∈ Finset.range 8, fI0 n) + fI0 8 / (1 - 1 / 20) := by
  rw [hairBesselI0_four_eq]
  exact ⟨summable_fI0.sum_le_tsum _ (fun i _ => fI0_nonneg i),
    tsum_le_partial_add_tail fI0_nonneg summable_fI0 8 (by norm_num) (by norm_num)
      (fun n hn => fI0_ratio hn)⟩

/-- Bounds on `I₁(4)` from 8 terms plus a geometric tail. -/
theorem hairBesselI1_four_bounds :
    (∑ n ∈ Finset.range 8, fI1 n) ≤ hairBesselI1 4 ∧
      hairBesselI1 4 ≤ (∑ n ∈ Finset.range 8, fI1 n) + fI1 8 / (1 - 1 / 20) := by
  rw [hairBesselI1_four_eq]
  exact ⟨summable_fI1.sum_le_tsum _ (fun i _ => fI1_nonneg i),
    tsum_le_partial_add_tail fI1_nonneg summable_fI1 8 (by norm_num) (by norm_num)
      (fun n hn => fI1_ratio hn)⟩

/-- Rational enclosures of `I₀(4)` and `I₁(4)`. -/
theorem hairBesselI0_four_enclosure :
    (11301 : ℝ) / 1000 ≤ hairBesselI0 4 ∧ hairBesselI0 4 ≤ 11302 / 1000 := by
  obtain ⟨h1, h2⟩ := hairBesselI0_four_bounds
  constructor
  · refine le_trans ?_ h1
    simp [Finset.sum_range_succ, fI0, Nat.factorial]
    norm_num
  · refine le_trans h2 ?_
    simp [Finset.sum_range_succ, fI0, Nat.factorial]
    norm_num

theorem hairBesselI1_four_enclosure :
    (9759 : ℝ) / 1000 ≤ hairBesselI1 4 ∧ hairBesselI1 4 ≤ 9760 / 1000 := by
  obtain ⟨h1, h2⟩ := hairBesselI1_four_bounds
  constructor
  · refine le_trans ?_ h1
    simp [Finset.sum_range_succ, fI1, Nat.factorial]
    norm_num
  · refine le_trans h2 ?_
    simp [Finset.sum_range_succ, fI1, Nat.factorial]
    norm_num

/-- Initial data for the comparison: `0 ≤ ρ(4) ≤ K(4)`. -/
theorem hairRicRho_four_bounds : 0 ≤ hairRicRho 4 ∧ hairRicRho 4 ≤ hairRicK 4 := by
  obtain ⟨a0, a1⟩ := hairBesselI0_four_enclosure
  obtain ⟨b0, b1⟩ := hairBesselI1_four_enclosure
  have hr_hi : hairRicR 4 ≤ 9760 / 11301 := by
    unfold hairRicR
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hr_lo : 9759 / 11302 ≤ hairRicR 4 := by
    unfold hairRicR
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have ha : hairAsym3Deriv 4 = 28327 / 32768 := by
    unfold hairAsym3Deriv; norm_num
  have hK : hairRicK 4 = 5 / 4096 := by
    unfold hairRicK; norm_num
  unfold hairRicRho
  rw [hK, ha]
  constructor <;> norm_num at hr_hi hr_lo ⊢ <;> linarith

end HairSpec
