import Mathlib

/-!
# Shared lemma for exp(-x) LUT node certification

Uses `Real.exp_bound` (rigorous Taylor remainder) and `abs_pow_sub_pow_le`
to transfer a certified approximation of `exp(-r)` to `exp(-8·r)`.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real Finset

lemma exp_node_cert (r : ℝ) (hr0 : 0 ≤ r) (node eps delta S : ℝ)
    (hdelta : 0 ≤ delta) (hbound : |Real.exp (-r) - S| ≤ delta)
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hnode : |node - S ^ 8| ≤ eps) :
    |node - Real.exp (-8 * r)| ≤ eps + 8 * delta := by
  have hexp_le : Real.exp (-r) ≤ 1 := (Real.exp_le_one_iff).2 (by linarith)
  have hmax : max |Real.exp (-r)| |S| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg hS0]
    exact max_le hexp_le hS1
  have hp := abs_pow_sub_pow_le (Real.exp (-r)) S 8
  have hp' : |Real.exp (-r) ^ 8 - S ^ 8| ≤ 8 * delta := by
    calc |Real.exp (-r) ^ 8 - S ^ 8| ≤
          |Real.exp (-r) - S| * 8 * max |Real.exp (-r)| |S| ^ (8 - 1) := hp
      _ ≤ delta * 8 * 1 := by
        have hpow : max |Real.exp (-r)| |S| ^ (8 - 1) ≤ 1 :=
          pow_le_one₀ (by positivity) hmax
        gcongr
      _ = 8 * delta := by ring
  have htri : |node - Real.exp (-8 * r)| ≤
      |node - S ^ 8| + |S ^ 8 - Real.exp (-8 * r)| := by
    have := abs_add_le (node - S ^ 8) (S ^ 8 - Real.exp (-8 * r))
    convert this using 1; ring_nf
  have hexp8 : Real.exp (-8 * r) = Real.exp (-r) ^ 8 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp8] at htri ⊢
  rw [abs_sub_comm (S ^ 8) (Real.exp (-r) ^ 8)] at htri
  linarith

end HairSpec
