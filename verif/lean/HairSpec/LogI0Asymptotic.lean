import HairSpec.FastLogError
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds

open Stirling

/-!
# Rigorous large-argument bound for `log I₀`

The fast kernel approximates `log I₀(z)` by
`z - log(2πz)/2 + 1/(8z) + 1/(16z²)` for `z > 4`. This module proves the
rigorous (deliberately loose) bound

    |log I₀(z) − (z − log(2πz)/2 + 1/(8z) + 1/(16z²))| ≤ 10,   z ≥ 4.

The proof is elementary: the terms `(z/2)^n/n!` peak at `m = ⌊z/2⌋`
(`i0B_le_mode`), Stirling bounds sandwich `m!` (`factorial_bounds`), and the
`⌊√m/2⌋` terms near the mode recover the `√z` factor
(`hairBesselI0_ge_mode_sum`, `mode_K_ge_sqrt`). The constant is far from the
measured `1.9e-3`, but it closes the last analytic input of the fast kernel.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- The summand of `I₀(2x) = Σ (x^n/n!)²`. -/
noncomputable def i0B (z : ℝ) (n : ℕ) : ℝ := (z / 2) ^ n / (n.factorial : ℝ)

theorem i0B_nonneg {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ i0B z n := by
  unfold i0B
  positivity

theorem i0B_succ (z : ℝ) (n : ℕ) :
    i0B z (n + 1) = i0B z n * ((z / 2) / (n + 1)) := by
  unfold i0B
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- `b_m` with `m = floor(z/2)` is the maximum of the summands. -/
theorem i0B_le_mode {z : ℝ} (hz : 2 ≤ z) (n : ℕ) :
    i0B z n ≤ i0B z (Nat.floor (z / 2)) := by
  set m := Nat.floor (z / 2) with hm
  have hx0 : 0 ≤ z / 2 := by linarith
  have hm_le : (m : ℝ) ≤ z / 2 := Nat.floor_le hx0
  have hm_lt : z / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (z / 2)
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by
      push_cast
      linarith
    exact Nat.le_floor h1
  have hnonneg : ∀ k, 0 ≤ i0B z k := fun k => i0B_nonneg (by linarith) k
  -- head: n ≤ m
  have hhead : ∀ k ≤ m, i0B z k ≤ i0B z m := by
    intro k hk
    -- prove by induction on the distance m - k
    have : ∀ d, d ≤ m → i0B z (m - d) ≤ i0B z m := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
          intro hd
          have hd' : d ≤ m := by omega
          have hstep : i0B z (m - (d + 1)) ≤ i0B z (m - d) := by
            have hpos : 0 < m - d := by omega
            have hsucc : m - d = (m - (d + 1)) + 1 := by omega
            conv_rhs => rw [hsucc, i0B_succ]
            have hfac : (1 : ℝ) ≤ (z / 2) / ((m - (d + 1) : ℕ) + 1) := by
              rw [le_div_iff₀ (by positivity)]
              have hle : ((m - (d + 1) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast (by omega : m - (d + 1) + 1 ≤ m)
              push_cast at hle
              linarith
            have hb : 0 ≤ i0B z (m - (d + 1)) := hnonneg _
            nlinarith
          exact le_trans hstep (ih hd')
    have : i0B z (m - (m - k)) ≤ i0B z m := this (m - k) (Nat.sub_le m k)
    rwa [Nat.sub_sub_self hk] at this
  -- tail: n ≥ m
  have htail : ∀ k, i0B z (m + k) ≤ i0B z m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep : i0B z (m + (k + 1)) ≤ i0B z (m + k) := by
          have hsucc : m + (k + 1) = (m + k) + 1 := by omega
          rw [hsucc, i0B_succ]
          have hfac : (z / 2) / ((m + k : ℕ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : ((m + k : ℕ) + 1 : ℝ) ≥ (m : ℝ) + 1 := by
              have : ((m + k : ℕ) : ℝ) ≥ (m : ℝ) := by exact_mod_cast Nat.le_add_right m k
              push_cast
              linarith
            linarith
          have hb : 0 ≤ i0B z (m + k) := hnonneg _
          nlinarith
        exact le_trans hstep ih
  by_cases hnm : n ≤ m
  · exact hhead n hnm
  · have hge : m ≤ n := le_of_not_ge hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    exact htail k



theorem i0B_sq (z : ℝ) (n : ℕ) : (i0B z n) ^ 2 = besselI0Term z n := by
  unfold i0B besselI0Term
  have hpow : ((z / 2) ^ n) ^ 2 = (z ^ 2 / 4) ^ n := by
    rw [← pow_mul]
    rw [show n * 2 = 2 * n by omega]
    rw [pow_mul]
    congr 1
    ring
  rw [div_pow, hpow]

theorem hairBesselI0_eq_tsum_i0B_sq (z : ℝ) :
    hairBesselI0 z = ∑' n, (i0B z n) ^ 2 := by
  unfold hairBesselI0
  congr 1 with n
  exact (i0B_sq z n).symm

theorem i0B_tsum (z : ℝ) : exp (z / 2) = ∑' n, i0B z n := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [i0B] using congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (z / 2)

theorem i0B_summable (z : ℝ) : Summable (fun n => i0B z n) := by
  simpa [i0B] using Real.summable_pow_div_factorial (z / 2)

theorem hairBesselI0_le_mode_mul {z : ℝ} (hz : 2 ≤ z) :
    hairBesselI0 z ≤ i0B z (Nat.floor (z / 2)) * exp (z / 2) := by
  set m := Nat.floor (z / 2) with hm
  rw [hairBesselI0_eq_tsum_i0B_sq]
  have hb0 : ∀ n, 0 ≤ i0B z n := fun n => i0B_nonneg (by linarith) n
  have hble : ∀ n, i0B z n ≤ i0B z m := i0B_le_mode hz
  have hterm : ∀ n, (i0B z n) ^ 2 ≤ i0B z m * i0B z n := by
    intro n
    nlinarith [hb0 n, hble n]
  have hsum_sq : Summable (fun n => (i0B z n) ^ 2) := by
    have := besselI0Term_summable z
    convert this using 1
    ext n
    exact i0B_sq z n
  have hsum_mul : Summable (fun n => i0B z m * i0B z n) :=
    (i0B_summable z).mul_left _
  calc
    ∑' n, (i0B z n) ^ 2 ≤ ∑' n, i0B z m * i0B z n :=
      hsum_sq.tsum_le_tsum hterm hsum_mul
    _ = i0B z m * ∑' n, i0B z n := tsum_mul_left
    _ = i0B z m * exp (z / 2) := by rw [i0B_tsum]



/-- `exp(-t) ≤ 1/(1+t)` for `t ≥ 0`. -/
theorem exp_neg_le_inv_one_add {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1 / (1 + t) := by
  have h1 : 1 + t ≤ exp t := by
    simpa [add_comm] using Real.add_one_le_exp t
  have hpos : 0 < 1 + t := by positivity
  rw [Real.exp_neg, one_div]
  exact (inv_le_inv₀ (Real.exp_pos t) hpos).mpr h1

/-- Product lower bound near the mode. -/
theorem i0B_mode_tail_exp {z : ℝ} (hz : 2 ≤ z) :
    ∀ k ≤ Nat.floor (z / 2) / 2,
      i0B z (Nat.floor (z / 2) + k) ≥
        i0B z (Nat.floor (z / 2)) *
          exp (-((k : ℝ) * ((k : ℝ) + 1)) / (2 * (Nat.floor (z / 2) : ℝ))) := by
  set m := Nat.floor (z / 2) with hm
  have hx0 : 0 ≤ z / 2 := by linarith
  have hm_le : (m : ℝ) ≤ z / 2 := Nat.floor_le hx0
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h1
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  have hb0 : ∀ n, 0 ≤ i0B z n := fun n => i0B_nonneg (by linarith) n
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, neg_zero, zero_div, Real.exp_zero,
        Nat.add_zero, mul_one]
      exact le_refl _
  | succ k ih =>
      intro hk
      have hk' : k ≤ m / 2 := by omega
      have hstep : i0B z (m + (k + 1)) ≥
          i0B z (m + k) * ((m : ℝ) / ((m : ℝ) + (k : ℝ) + 1)) := by
        have hsucc : m + (k + 1) = (m + k) + 1 := by omega
        rw [hsucc, i0B_succ]
        have h2 : ((m + k : ℕ) + 1 : ℝ) = (m : ℝ) + (k : ℝ) + 1 := by push_cast; ring
        rw [h2]
        have h1 : (m : ℝ) ≤ z / 2 := hm_le
        have h3 : (0:ℝ) < (m : ℝ) + (k : ℝ) + 1 := by positivity
        have hfac : (m : ℝ) / ((m : ℝ) + (k : ℝ) + 1) ≤
            (z / 2) / ((m : ℝ) + (k : ℝ) + 1) :=
          div_le_div_of_nonneg_right h1 h3.le
        have hb : 0 ≤ i0B z (m + k) := hb0 _
        exact mul_le_mul_of_nonneg_left hfac hb
      have hratio : ((m : ℝ) / ((m : ℝ) + (k : ℝ) + 1)) ≥
          exp (-(((k : ℝ) + 1)) / (m : ℝ)) := by
        have ht0 : 0 ≤ ((k : ℝ) + 1) / (m : ℝ) := by positivity
        have h := exp_neg_le_inv_one_add ht0
        have heq2 : 1 / (1 + ((k : ℝ) + 1) / (m : ℝ)) =
            (m : ℝ) / ((m : ℝ) + (k : ℝ) + 1) := by
          field_simp
          ring
        rw [heq2] at h
        have hExp : exp (-(((k : ℝ) + 1)) / (m : ℝ)) =
            exp (-(((k : ℝ) + 1) / (m : ℝ))) := by
          congr 1
          ring
        rw [hExp]
        exact h
      have hexp : -((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ)) +
          (-(((k : ℝ) + 1)) / (m : ℝ)) =
          -(((k : ℝ) + 1) * (((k : ℝ) + 1) + 1)) / (2 * (m : ℝ)) := by
        field_simp
        ring
      calc
        i0B z (m + (k + 1)) ≥
            i0B z (m + k) * ((m : ℝ) / ((m : ℝ) + (k : ℝ) + 1)) := hstep
        _ ≥ (i0B z m * exp (-((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ)))) *
              ((m : ℝ) / ((m : ℝ) + (k : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_right (ih hk')
          exact div_nonneg (by positivity) (by positivity)
        _ ≥ (i0B z m * exp (-((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ)))) *
              exp (-(((k : ℝ) + 1)) / (m : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hratio
          exact mul_nonneg (hb0 m) (Real.exp_pos _).le
        _ = i0B z m * exp (-(((k : ℝ) + 1) * (((k : ℝ) + 1) + 1)) /
              (2 * (m : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add, hexp]
        _ = i0B z m * exp (-(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) /
              (2 * (m : ℝ))) := by
          congr 2
          push_cast
          ring


theorem hairBesselI0_ge_mode_sum {z : ℝ} (hz : 8 ≤ z) :
    hairBesselI0 z ≥
      ((Nat.sqrt (Nat.floor (z / 2)) / 2 : ℕ) : ℝ) *
        (i0B z (Nat.floor (z / 2))) ^ 2 * exp (-1) := by
  set m := Nat.floor (z / 2) with hm
  set K : ℕ := Nat.sqrt m / 2 with hK
  have hx0 : 0 ≤ z / 2 := by linarith
  have hm_le : (m : ℝ) ≤ z / 2 := Nat.floor_le hx0
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h1
  have hm4 : 4 ≤ m := by
    have h4 : ((4 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h4
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  have hKle : K ≤ m / 2 := by
    rw [hK]
    exact Nat.div_le_div_right (Nat.sqrt_le_self m)
  have hKsq : (K : ℝ) ^ 2 ≤ (m : ℝ) := by
    have h1 : K ≤ Nat.sqrt m := by
      rw [hK]
      exact Nat.div_le_self _ _
    have h2 : (K : ℝ) ≤ (Nat.sqrt m : ℝ) := by exact_mod_cast h1
    have h3 : (Nat.sqrt m : ℝ) ^ 2 ≤ (m : ℝ) := by
      exact_mod_cast Nat.sqrt_le' m
    nlinarith [sq_nonneg (K : ℝ), h2, h3]
  have hb0 : ∀ n, 0 ≤ (i0B z n) ^ 2 := fun n => sq_nonneg _
  have hsum_sq : Summable (fun n => (i0B z n) ^ 2) := by
    have := besselI0Term_summable z
    convert this using 1
    ext n
    exact i0B_sq z n
  have hfin : (∑ k ∈ Finset.range K, (i0B z (m + k)) ^ 2) ≤ hairBesselI0 z := by
    rw [hairBesselI0_eq_tsum_i0B_sq]
    let s : Finset ℕ := (Finset.range K).image (fun k => m + k)
    have hsum_eq : (∑ k ∈ Finset.range K, (i0B z (m + k)) ^ 2) =
        ∑ n ∈ s, (i0B z n) ^ 2 := by
      dsimp [s]
      rw [Finset.sum_image]
      intro k1 h1 k2 h2 heq
      exact Nat.add_left_cancel heq
    rw [hsum_eq]
    exact hsum_sq.sum_le_tsum s (fun n _ => sq_nonneg _)
  have hterm : ∀ k ∈ Finset.range K,
      (i0B z m) ^ 2 * exp (-1) ≤ (i0B z (m + k)) ^ 2 := by
    intro k hk
    have hklt : k < K := Finset.mem_range.mp hk
    have hk_le : k ≤ m / 2 := le_trans (Nat.le_of_lt hklt) hKle
    have h := i0B_mode_tail_exp (by linarith : 2 ≤ z) k hk_le
    have hkk : (k : ℝ) * ((k : ℝ) + 1) ≤ (m : ℝ) := by
      have hkK : (k : ℝ) < (K : ℝ) := by exact_mod_cast hklt
      have hk1 : (k : ℝ) + 1 ≤ (K : ℝ) := by
        have : k + 1 ≤ K := by omega
        exact_mod_cast this
      have hsq : (k : ℝ) * ((k : ℝ) + 1) ≤ (K : ℝ) ^ 2 := by
        nlinarith [hkK, hk1, sq_nonneg ((K : ℝ) - (k : ℝ))]
      linarith [hsq, hKsq]
    have hexp : exp (-(1 / 2 : ℝ)) ≤
        exp (-((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hle : ((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (m : ℝ))]
        nlinarith [hkk]
      have h1 : -((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ)) =
          -(((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ))) := by ring
      rw [h1]
      linarith
    have hE2 : exp (-1 : ℝ) ≤
        (exp (-((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ)))) ^ 2 := by
      have h1 : exp (-1 : ℝ) = exp (-(1 / 2 : ℝ)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [h1]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
    have hbm : 0 ≤ i0B z m := i0B_nonneg (by linarith) m
    have hEpos : 0 < exp (-((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ))) :=
      Real.exp_pos _
    have hpos : 0 ≤ i0B z m *
        exp (-((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ))) :=
      mul_nonneg hbm hEpos.le
    have hsq := pow_le_pow_left₀ hpos h 2
    calc
      (i0B z m) ^ 2 * exp (-1) ≤
          (i0B z m) ^ 2 *
            (exp (-((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ)))) ^ 2 :=
        mul_le_mul_of_nonneg_left hE2 (sq_nonneg _)
      _ = (i0B z m *
            exp (-((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ)))) ^ 2 := by ring
      _ ≤ (i0B z (m + k)) ^ 2 := hsq
  calc
    ((K : ℕ) : ℝ) * (i0B z m) ^ 2 * exp (-1) =
        ∑ k ∈ Finset.range K, (i0B z m) ^ 2 * exp (-1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ ∑ k ∈ Finset.range K, (i0B z (m + k)) ^ 2 := Finset.sum_le_sum hterm
    _ ≤ hairBesselI0 z := hfin



theorem stirlingSeq_le_one {n : ℕ} (hn : 1 ≤ n) : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm] using Stirling.stirlingSeq'_antitone (Nat.zero_le k)

/-- Two-sided factorial bounds from Stirling: `√(2πn)(n/e)^n ≤ n! ≤ e√n(n/e)^n`
for `n ≥ 1`. -/
theorem factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * π * n) * (n / exp 1) ^ n ≤ (n.factorial : ℝ) ∧
      (n.factorial : ℝ) ≤ exp 1 * Real.sqrt n * (n / exp 1) ^ n := by
  constructor
  · exact Stirling.le_factorial_stirling n
  · have h := stirlingSeq_le_one hn
    rw [Stirling.stirlingSeq_one] at h
    unfold Stirling.stirlingSeq at h
    have hpos : 0 < Real.sqrt (2 * (n : ℝ)) * (n / exp 1) ^ n := by
      apply mul_pos
      · positivity
      · have : (0:ℝ) < n := by exact_mod_cast hn
        positivity
    rw [div_le_iff₀ hpos] at h
    have hsqrt : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [hsqrt] at h
    calc
      (n.factorial : ℝ) ≤ exp 1 / Real.sqrt 2 *
          (Real.sqrt 2 * Real.sqrt n * (n / exp 1) ^ n) := h
      _ = exp 1 * Real.sqrt n * (n / exp 1) ^ n := by
        field_simp

/-- Upper bound on the mode term: `i0B z m ≤ exp(z/2)/√(2πm)`. -/
theorem i0B_mode_le_exp_div_sqrt {z : ℝ} (hz : 2 ≤ z) :
    i0B z (Nat.floor (z / 2)) ≤
      exp (z / 2) / Real.sqrt (2 * π * (Nat.floor (z / 2) : ℝ)) := by
  set m := Nat.floor (z / 2) with hm
  have hx0 : 0 ≤ z / 2 := by linarith
  have hm_le : (m : ℝ) ≤ z / 2 := Nat.floor_le hx0
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h1
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  have hfac : Real.sqrt (2 * π * m) * ((m : ℝ) / exp 1) ^ m ≤ (m.factorial : ℝ) :=
    Stirling.le_factorial_stirling m
  have hfacpos : 0 < Real.sqrt (2 * π * (m : ℝ)) * ((m : ℝ) / exp 1) ^ m := by
    apply mul_pos
    · positivity
    · positivity
  -- (e*(z/2)/m)^m ≤ exp(z/2)
  have hratio_pos : 0 < (z / 2) / (m : ℝ) := by positivity
  have hlog : (m : ℝ) * (1 + Real.log ((z / 2) / (m : ℝ))) ≤ z / 2 := by
    have h1 : Real.log ((z / 2) / (m : ℝ)) ≤ (z / 2) / (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hratio_pos
    have : (m : ℝ) * (1 + ((z / 2) / (m : ℝ) - 1)) = z / 2 := by
      field_simp
      ring
    nlinarith [hmpos]
  have hlogpow : ((z / 2) / (m : ℝ)) ^ m =
      exp ((m : ℝ) * Real.log ((z / 2) / (m : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hratio_pos]
  have hpow_le : (exp 1 * ((z / 2) / (m : ℝ))) ^ m ≤ exp (z / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    rw [hlogpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (m : ℝ) * 1 + (m : ℝ) * Real.log ((z / 2) / (m : ℝ)) =
        (m : ℝ) * (1 + Real.log ((z / 2) / (m : ℝ))) := by ring
    rw [this]
    exact hlog
  -- b_m ≤ (e x/m)^m / √(2πm)
  have hbm : i0B z m ≤
      ((z / 2) ^ m) / (Real.sqrt (2 * π * m) * ((m : ℝ) / exp 1) ^ m) := by
    rw [show i0B z m = (z / 2) ^ m / ((m.factorial : ℝ)) from rfl]
    have hxpow : (0:ℝ) ≤ (z / 2) ^ m := by positivity
    exact div_le_div_of_nonneg_left hxpow hfacpos hfac
  have hregroup : ((z / 2) ^ m) /
      (Real.sqrt (2 * π * m) * ((m : ℝ) / exp 1) ^ m) =
      (((z / 2) ^ m) / (((m : ℝ) / exp 1) ^ m)) / Real.sqrt (2 * π * m) := by
    ring_nf
  have hdiv : ((z / 2) ^ m) / (((m : ℝ) / exp 1) ^ m) =
      (exp 1 * ((z / 2) / (m : ℝ))) ^ m := by
    rw [← div_pow]
    congr 1
    field_simp [ne_of_gt hmpos, (Real.exp_pos 1).ne']
  have hbound : i0B z m ≤
      (exp 1 * ((z / 2) / (m : ℝ))) ^ m / Real.sqrt (2 * π * m) := by
    calc
      i0B z m ≤ ((z / 2) ^ m) /
          (Real.sqrt (2 * π * m) * ((m : ℝ) / exp 1) ^ m) := hbm
      _ = (((z / 2) ^ m) / (((m : ℝ) / exp 1) ^ m)) /
            Real.sqrt (2 * π * m) := hregroup
      _ = (exp 1 * ((z / 2) / (m : ℝ))) ^ m / Real.sqrt (2 * π * m) := by
        rw [hdiv]
  calc
    i0B z m ≤ (exp 1 * ((z / 2) / (m : ℝ))) ^ m / Real.sqrt (2 * π * m) := hbound
    _ ≤ exp (z / 2) / Real.sqrt (2 * π * m) := by
      gcongr



/-- `t/(1+t) ≤ log(1+t)` for `t ≥ 0`. -/
theorem log_ge_sub_div_self {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have hpos : 0 < 1 + t := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have h2 : (1 + t)⁻¹ - 1 = -t / (1 + t) := by
    field_simp
    ring
  rw [h2] at h
  have h3 : -t / (1 + t) = -(t / (1 + t)) := by ring
  rw [h3] at h
  linarith

/-- Lower bound on the mode term: `i0B z m ≥ exp(z/2 - 1/2)/(e√m)`. -/
theorem i0B_mode_ge_exp {z : ℝ} (hz : 8 ≤ z) :
    i0B z (Nat.floor (z / 2)) ≥
      exp (z / 2 - 1 / 2) / (exp 1 * Real.sqrt (Nat.floor (z / 2) : ℝ)) := by
  set m := Nat.floor (z / 2) with hm
  have hx0 : 0 ≤ z / 2 := by linarith
  have hm_le : (m : ℝ) ≤ z / 2 := Nat.floor_le hx0
  have hm_lt : z / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (z / 2)
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h1
  have hm4 : 4 ≤ m := by
    have h4 : ((4 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h4
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  have hratio_pos : 0 < (z / 2) / (m : ℝ) := by positivity
  -- factorial upper
  have hfac := (factorial_bounds hm1).2
  -- log lower bound
  have ht0 : 0 ≤ (z / 2) / (m : ℝ) - 1 := by
    have : (m : ℝ) ≤ z / 2 := hm_le
    have h2 : (0:ℝ) < (m : ℝ) := hmpos
    rw [sub_nonneg]
    exact (le_div_iff₀ h2).2 (by linarith)
  have hlog_ge : Real.log ((z / 2) / (m : ℝ)) ≥ 1 - (m : ℝ) / (z / 2) := by
    have h := log_ge_sub_div_self ht0
    have heq : 1 + ((z / 2) / (m : ℝ) - 1) = (z / 2) / (m : ℝ) := by ring
    rw [heq] at h
    have h2 : ((z / 2) / (m : ℝ) - 1) / ((z / 2) / (m : ℝ)) =
        1 - (m : ℝ) / (z / 2) := by
      field_simp
    linarith
  have hlog_lower : (m : ℝ) * (1 + Real.log ((z / 2) / (m : ℝ))) ≥ z / 2 - 1 / 2 := by
    have h1 : (m : ℝ) * (1 + Real.log ((z / 2) / (m : ℝ))) ≥
        (m : ℝ) * (1 + (1 - (m : ℝ) / (z / 2))) := by
      apply mul_le_mul_of_nonneg_left _ hmpos.le
      linarith
    have h2 : (m : ℝ) * (1 + (1 - (m : ℝ) / (z / 2))) ≥ z / 2 - 1 / 2 := by
      have hxpos : 0 < z / 2 := by linarith
      have hδ0 : 0 ≤ z / 2 - (m : ℝ) := by linarith
      have hδ1 : z / 2 - (m : ℝ) < 1 := by linarith
      have hm4' : (4:ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      rw [ge_iff_le, ← sub_nonneg]
      have hxne : (z / 2) ≠ 0 := ne_of_gt hxpos
      field_simp
      nlinarith [hδ0, hδ1, hm4', sq_nonneg (z / 2 - (m : ℝ))]
    linarith
  -- (ex/m)^m ≥ exp(x - 1/2)
  have hpow_ge : exp (z / 2 - 1 / 2) ≤ (exp 1 * ((z / 2) / (m : ℝ))) ^ m := by
    have hlogpow : ((z / 2) / (m : ℝ)) ^ m =
        exp ((m : ℝ) * Real.log ((z / 2) / (m : ℝ))) := by
      rw [Real.exp_nat_mul, Real.exp_log hratio_pos]
    rw [mul_pow, ← Real.exp_nat_mul, hlogpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (m : ℝ) * 1 + (m : ℝ) * Real.log ((z / 2) / (m : ℝ)) =
        (m : ℝ) * (1 + Real.log ((z / 2) / (m : ℝ))) := by ring
    rw [this]
    exact hlog_lower
  -- b_m lower
  have hbm : i0B z m ≥
      ((z / 2) ^ m) / (exp 1 * Real.sqrt m * ((m : ℝ) / exp 1) ^ m) := by
    rw [show i0B z m = (z / 2) ^ m / ((m.factorial : ℝ)) from rfl]
    have hxpow : (0:ℝ) ≤ (z / 2) ^ m := by positivity
    exact div_le_div_of_nonneg_left hxpow (by positivity) hfac
  have hregroup : ((z / 2) ^ m) /
      (exp 1 * Real.sqrt m * ((m : ℝ) / exp 1) ^ m) =
      (((z / 2) ^ m) / (((m : ℝ) / exp 1) ^ m)) / (exp 1 * Real.sqrt m) := by
    ring_nf
  have hdiv : ((z / 2) ^ m) / (((m : ℝ) / exp 1) ^ m) =
      (exp 1 * ((z / 2) / (m : ℝ))) ^ m := by
    rw [← div_pow]
    congr 1
    field_simp [ne_of_gt hmpos, (Real.exp_pos 1).ne']
  calc
    i0B z m ≥ ((z / 2) ^ m) /
        (exp 1 * Real.sqrt m * ((m : ℝ) / exp 1) ^ m) := hbm
    _ = (((z / 2) ^ m) / (((m : ℝ) / exp 1) ^ m)) /
          (exp 1 * Real.sqrt m) := hregroup
    _ = (exp 1 * ((z / 2) / (m : ℝ))) ^ m / (exp 1 * Real.sqrt m) := by rw [hdiv]
    _ ≥ exp (z / 2 - 1 / 2) / (exp 1 * Real.sqrt m) := by
      apply div_le_div_of_nonneg_right hpow_ge (by positivity)



/-- The window size `⌊√m/2⌋` is at least `√m/4` for `m ≥ 4`. -/
theorem mode_K_ge_sqrt {m : ℕ} (hm : 4 ≤ m) :
    ((Nat.sqrt m / 2 : ℕ) : ℝ) ≥ Real.sqrt m / 4 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsqrt_ge : 2 ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) hm0.le]
    exact_mod_cast hm
  rcases lt_or_ge m 16 with hm16 | hm16
  · -- m < 16: K ≥ 1 and √m < 4
    have hs_ge : 2 ≤ Nat.sqrt m := by
      rw [Nat.le_sqrt]
      omega
    have hK : (1:ℝ) ≤ (Nat.sqrt m / 2 : ℕ) := by
      have h1 : 1 ≤ Nat.sqrt m / 2 := by omega
      exact_mod_cast h1
    have hlt : Real.sqrt m < 4 := by
      rw [Real.sqrt_lt (by positivity) (by norm_num : (0:ℝ) ≤ 4)]
      exact_mod_cast hm16
    linarith
  · have hsqrt4 : 4 ≤ Real.sqrt m := by
      rw [Real.le_sqrt (by norm_num) hm0.le]
      exact_mod_cast hm16
    have hs : (Nat.sqrt m : ℝ) > Real.sqrt m - 1 := by
      have h1 : Real.sqrt m < (Nat.sqrt m : ℝ) + 1 := by
        rw [Real.sqrt_lt (by positivity)]
        · exact_mod_cast Nat.lt_succ_sqrt' m
        · positivity
      linarith
    -- floor division lower bound
    have hdiv : ((Nat.sqrt m : ℝ)) / 2 ≤ (Nat.sqrt m / 2 : ℕ) + 1 / 2 := by
      have hmod : Nat.sqrt m % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hdecomp : Nat.sqrt m = 2 * (Nat.sqrt m / 2) + Nat.sqrt m % 2 :=
        (Nat.div_add_mod (Nat.sqrt m) 2).symm
      have h2 : Nat.sqrt m ≤ 2 * (Nat.sqrt m / 2) + 1 := by omega
      have h3 : (Nat.sqrt m : ℝ) ≤ 2 * ((Nat.sqrt m / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast h2
      linarith
    linarith



theorem hairBesselI0_le_exp_div_sqrt {z : ℝ} (hz : 2 ≤ z) :
    hairBesselI0 z ≤ exp z / Real.sqrt (2 * π * (Nat.floor (z / 2) : ℝ)) := by
  have hx0 : 0 ≤ z / 2 := by linarith
  have hm1 : 1 ≤ Nat.floor (z / 2) := by
    have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h1
  have hmpos : (0:ℝ) < (Nat.floor (z / 2) : ℝ) := by exact_mod_cast hm1
  have h1 := hairBesselI0_le_mode_mul hz
  have h2 := i0B_mode_le_exp_div_sqrt hz
  have hden : 0 < Real.sqrt (2 * π * (Nat.floor (z / 2) : ℝ)) := by positivity
  calc
    hairBesselI0 z ≤ i0B z (Nat.floor (z / 2)) * exp (z / 2) := h1
    _ ≤ (exp (z / 2) / Real.sqrt (2 * π * (Nat.floor (z / 2) : ℝ))) * exp (z / 2) := by
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = exp z / Real.sqrt (2 * π * (Nat.floor (z / 2) : ℝ)) := by
      rw [show exp z = exp (z / 2) * exp (z / 2) by
        rw [← Real.exp_add]
        congr 1
        ring]
      field_simp

theorem hairBesselI0_ge_mode_exp {z : ℝ} (hz : 8 ≤ z) :
    hairBesselI0 z ≥
      ((Nat.sqrt (Nat.floor (z / 2)) / 2 : ℕ) : ℝ) * exp (z - 1) /
        ((exp 1) ^ 2 * (Nat.floor (z / 2) : ℝ)) / exp 1 := by
  set m := Nat.floor (z / 2) with hm
  have hx0 : 0 ≤ z / 2 := by linarith
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h1
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  have h1 := hairBesselI0_ge_mode_sum hz
  have h2 := i0B_mode_ge_exp hz
  have hbm2 : (i0B z m) ^ 2 ≥
      (exp (z / 2 - 1 / 2) / (exp 1 * Real.sqrt (m : ℝ))) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) h2 2
  have heq : (exp (z / 2 - 1 / 2) / (exp 1 * Real.sqrt (m : ℝ))) ^ 2 =
      exp (z - 1) / ((exp 1) ^ 2 * (m : ℝ)) := by
    rw [div_pow, mul_pow]
    have hsqrt : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := by
      rw [Real.sq_sqrt (le_of_lt hmpos)]
    have hexp : (exp (z / 2 - 1 / 2)) ^ 2 = exp (z - 1) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hsqrt, hexp]
  have hb2 : (i0B z m) ^ 2 ≥ exp (z - 1) / ((exp 1) ^ 2 * (m : ℝ)) := by
    rw [← heq]
    exact hbm2
  have hK0 : (0:ℝ) ≤ ((Nat.sqrt m / 2 : ℕ) : ℝ) := by positivity
  calc
    hairBesselI0 z ≥ ((Nat.sqrt m / 2 : ℕ) : ℝ) * (i0B z m) ^ 2 * exp (-1) := h1
    _ ≥ ((Nat.sqrt m / 2 : ℕ) : ℝ) *
        (exp (z - 1) / ((exp 1) ^ 2 * (m : ℝ))) * exp (-1) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left hb2 hK0
    _ = ((Nat.sqrt m / 2 : ℕ) : ℝ) * exp (z - 1) /
        ((exp 1) ^ 2 * (m : ℝ)) / exp 1 := by
      rw [Real.exp_neg]
      ring



theorem hairBesselI0_ge_exp_div_sqrt {z : ℝ} (hz : 8 ≤ z) :
    hairBesselI0 z ≥ exp (z - 4) / (4 * Real.sqrt (Nat.floor (z / 2) : ℝ)) := by
  set m := Nat.floor (z / 2) with hm
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h1
  have hm4 : 4 ≤ m := by
    have h4 : ((4 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
    exact Nat.le_floor h4
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  have hsqrtpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have h1 := hairBesselI0_ge_mode_exp hz
  have hK := mode_K_ge_sqrt (m := m) hm4
  have heq : ((Real.sqrt (m : ℝ) / 4) * exp (z - 1) /
      ((exp 1) ^ 2 * (m : ℝ)) / exp 1) =
      exp (z - 4) / (4 * Real.sqrt (m : ℝ)) := by
    have hz1 : exp (z - 1) = exp (z - 4) * exp 3 := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hz1]
    field_simp [hsqrtpos.ne', (Real.exp_pos 1).ne', (Real.exp_pos (z - 4)).ne']
    rw [Real.sq_sqrt hmpos.le]
    rw [show exp 3 = (exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
    ring
  have h2 : ((Nat.sqrt m / 2 : ℕ) : ℝ) * exp (z - 1) /
      ((exp 1) ^ 2 * (m : ℝ)) / exp 1 ≥
      exp (z - 4) / (4 * Real.sqrt (m : ℝ)) := by
    have hpos2 : (0:ℝ) ≤ exp (z - 1) / ((exp 1) ^ 2 * (m : ℝ)) / exp 1 := by positivity
    have hstep : (Real.sqrt (m : ℝ) / 4) * exp (z - 1) /
        ((exp 1) ^ 2 * (m : ℝ)) / exp 1 ≤
        ((Nat.sqrt m / 2 : ℕ) : ℝ) * exp (z - 1) /
          ((exp 1) ^ 2 * (m : ℝ)) / exp 1 := by
      have h := mul_le_mul_of_nonneg_right hK hpos2
      convert h using 2 <;> ring
    calc
      ((Nat.sqrt m / 2 : ℕ) : ℝ) * exp (z - 1) /
          ((exp 1) ^ 2 * (m : ℝ)) / exp 1 ≥
          (Real.sqrt (m : ℝ) / 4) * exp (z - 1) /
            ((exp 1) ^ 2 * (m : ℝ)) / exp 1 := hstep
      _ = exp (z - 4) / (4 * Real.sqrt (m : ℝ)) := heq
  linarith



theorem exp_four_ge_eight : (8:ℝ) ≤ exp 4 := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    (8:ℝ) = 2 ^ 3 := by norm_num
    _ ≤ (exp 1) ^ 3 := by gcongr
    _ ≤ (exp 1) ^ 4 := by
      have h1 : (1:ℝ) ≤ exp 1 := Real.one_le_exp (by norm_num)
      nlinarith [pow_pos (Real.exp_pos 1) 3]
    _ = exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num

theorem log_hairBesselI0_le {z : ℝ} (hz : 4 ≤ z) :
    Real.log (hairBesselI0 z) ≤ z - Real.log z / 2 + 2 := by
  have hzpos : 0 < z := by linarith
  have hI0pos : 0 < hairBesselI0 z := hairBesselI0_pos z
  by_cases hz8 : z ≤ 8
  · have h1 : hairBesselI0 z ≤ exp z := hairBesselI0_le_exp (by linarith)
    have h2 : Real.log (hairBesselI0 z) ≤ z := by
      calc Real.log (hairBesselI0 z) ≤ Real.log (exp z) := Real.log_le_log hI0pos h1
        _ = z := Real.log_exp z
    have hlogz : Real.log z ≤ 4 := by
      calc Real.log z ≤ Real.log 8 := Real.log_le_log hzpos hz8
        _ ≤ Real.log (exp 4) := Real.log_le_log (by norm_num) exp_four_ge_eight
        _ = 4 := Real.log_exp 4
    linarith
  · have hz8' : 8 ≤ z := le_of_not_ge hz8
    set m := Nat.floor (z / 2) with hm
    have hx0 : 0 ≤ z / 2 := by linarith
    have hm_le : (m : ℝ) ≤ z / 2 := Nat.floor_le hx0
    have hm1 : 1 ≤ m := by
      have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
      exact Nat.le_floor h1
    have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
    have h1 : hairBesselI0 z ≤ exp z / Real.sqrt (2 * π * (m : ℝ)) := by
      simpa [hm] using hairBesselI0_le_exp_div_sqrt (by linarith : 2 ≤ z)
    have h2 : Real.log (hairBesselI0 z) ≤
        Real.log (exp z / Real.sqrt (2 * π * (m : ℝ))) :=
      Real.log_le_log hI0pos h1
    rw [Real.log_div (Real.exp_pos z).ne' (by positivity), Real.log_exp,
      Real.log_sqrt (by positivity)] at h2
    have hmsqrt : (0:ℝ) < Real.sqrt (2 * π * (m : ℝ)) := by positivity
    -- m ≥ z/4
    have hm_gt : (m : ℝ) > z / 2 - 1 := by
      have := Nat.lt_floor_add_one (z / 2)
      linarith
    have hm_ge : z / 4 ≤ (m : ℝ) := by linarith
    have hlogm : Real.log (z / 4) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hm_ge
    have hlog4 : Real.log (4:ℝ) ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      linarith
    have hlog_div4 : Real.log (z / 4) = Real.log z - Real.log 4 :=
      Real.log_div hzpos.ne' (by norm_num)
    rw [hlog_div4] at hlogm
    have hlog2pi : Real.log (m : ℝ) ≤ Real.log (2 * π * (m : ℝ)) := by
      apply Real.log_le_log hmpos
      nlinarith [Real.pi_gt_three]
    linarith

theorem log_hairBesselI0_ge {z : ℝ} (hz : 4 ≤ z) :
    z - Real.log z / 2 - 8 ≤ Real.log (hairBesselI0 z) := by
  have hzpos : 0 < z := by linarith
  by_cases hz8 : z ≤ 8
  · have h1 : 1 ≤ hairBesselI0 z := hairBesselI0_ge_one z
    have h2 : 0 ≤ Real.log (hairBesselI0 z) := Real.log_nonneg h1
    have hlogz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
    linarith
  · have hz8' : 8 ≤ z := le_of_not_ge hz8
    set m := Nat.floor (z / 2) with hm
    have hx0 : 0 ≤ z / 2 := by linarith
    have hm_le : (m : ℝ) ≤ z / 2 := Nat.floor_le hx0
    have hm1 : 1 ≤ m := by
      have h1 : ((1 : ℕ) : ℝ) ≤ z / 2 := by push_cast; linarith
      exact Nat.le_floor h1
    have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
    have h1 : hairBesselI0 z ≥ exp (z - 4) / (4 * Real.sqrt (m : ℝ)) := by
      simpa [hm] using hairBesselI0_ge_exp_div_sqrt hz8'
    have hI0pos : 0 < hairBesselI0 z := hairBesselI0_pos z
    have h2 : Real.log (exp (z - 4) / (4 * Real.sqrt (m : ℝ))) ≤
        Real.log (hairBesselI0 z) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos (z - 4)).ne' (by positivity), Real.log_exp,
      Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity)] at h2
    have hlog4 : Real.log (4:ℝ) ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      linarith
    have hlogm : Real.log (m : ℝ) ≤ Real.log z :=
      Real.log_le_log hmpos (by linarith)
    linarith



theorem log_hairBesselI0_asymptotic_A0 {z : ℝ} (hz : 4 ≤ z) :
    |Real.log (hairBesselI0 z) - (z - Real.log z / 2)| ≤ 8 := by
  rw [abs_le]
  constructor
  · linarith [log_hairBesselI0_ge hz]
  · linarith [log_hairBesselI0_le hz]

/-- Rigorous (loose) large-argument asymptotic bound for the fast kernel's
`log I₀` approximation, for `z ≥ 4`. -/
theorem log_hairBesselI0_asymptotic {z : ℝ} (hz : 4 ≤ z) :
    |Real.log (hairBesselI0 z) -
      (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤ 10 := by
  have hA0 := log_hairBesselI0_asymptotic_A0 hz
  have hzpos : 0 < z := by linarith
  have hlog2piz : Real.log (2 * π * z) = Real.log (2 * π) + Real.log z := by
    rw [Real.log_mul (by positivity : (2:ℝ) * π ≠ 0) hzpos.ne']
  have hshift : |(z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
      (z - Real.log z / 2)| ≤ 2 := by
    rw [hlog2piz]
    have hrewrite :
        (z - (Real.log (2 * π) + Real.log z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)) -
          (z - Real.log z / 2) =
        -(Real.log (2 * π)) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2) := by ring
    rw [hrewrite]
    have hlog2 : Real.log (2:ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    have hlogpi : Real.log π ≤ 2.2 := by
      have h := Real.log_le_sub_one_of_pos Real.pi_pos
      linarith [Real.pi_lt_d2]
    have hlog2pi : Real.log (2 * π) = Real.log 2 + Real.log π := by
      rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
    have hlog2pi_le : Real.log (2 * π) ≤ 3.2 := by
      rw [hlog2pi]; linarith
    have hsmall : 1 / (8 * z) ≤ 1 / 32 := by
      have h : (32:ℝ) ≤ 8 * z := by linarith
      have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 32) h
      simpa [one_div] using this
    have hsmall2 : 1 / (16 * z ^ 2) ≤ 1 / 256 := by
      have hz2 : (16:ℝ) ≤ z ^ 2 := by nlinarith
      have h : (256:ℝ) ≤ 16 * z ^ 2 := by nlinarith
      have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 256) h
      simpa [one_div] using this
    have hlow : -(2:ℝ) ≤ -Real.log (2 * π) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2) := by
      have h1 : -(3.2:ℝ) / 2 ≤ -Real.log (2 * π) / 2 := by linarith [hlog2pi_le]
      have h2 : 0 ≤ 1 / (8 * z) := by positivity
      have h3 : 0 ≤ 1 / (16 * z ^ 2) := by positivity
      linarith
    have hhigh : -Real.log (2 * π) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2) ≤ 2 := by
      have h1 : -Real.log (2 * π) / 2 ≤ 0 := by
        have h0 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
        linarith
      linarith [hsmall, hsmall2]
    rw [abs_le]
    constructor <;> linarith
  calc
    |Real.log (hairBesselI0 z) -
        (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤
        |Real.log (hairBesselI0 z) - (z - Real.log z / 2)| +
          |(z - Real.log z / 2) -
            (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| := by
      have := abs_add_le (Real.log (hairBesselI0 z) - (z - Real.log z / 2))
        ((z - Real.log z / 2) -
          (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2)))
      convert this using 2
      ring
    _ ≤ 8 + 2 := by
      apply add_le_add hA0
      rw [abs_sub_comm]
      exact hshift
    _ = 10 := by norm_num

/-- Unconditional (but loose) log-error bound for the fast longitudinal kernel:
the proved `≤ 10` log-I0 bound and the proved `≤ 1/128` sinh bound combine via
`hairMp_log_error_sinh`. -/
theorem hairMp_log_error_unconditional {v si ci so co : ℝ} (hv : 0 < v)
    (hy : 4 ≤ 1 / v) (hz : 4 ≤ ci * co / v) :
    |exp (-(si * so) / v +
        (ci * co / v - Real.log (2 * π * (ci * co / v)) / 2 +
          1 / (8 * (ci * co / v)) + 1 / (16 * (ci * co / v) ^ 2)) -
        Real.log (2 * v) - (1 / v - Real.log 2)) - hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (10 + 1 / 128) - 1) := by
  apply hairMp_log_error_sinh hv hy
  rw [abs_sub_comm]
  exact log_hairBesselI0_asymptotic hz

end HairSpec
