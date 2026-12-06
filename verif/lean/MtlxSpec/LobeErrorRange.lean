import MtlxSpec.LobeErrorBridge

/-!
No underflow on the proved domain (P5).

`LobeErrorBridge.round_Fl` needs, for each rounded operation, that the exact result is zero or at least `2⁻¹²⁶` in
magnitude.  On the domain every exact intermediate of the transmission / reflection chain is a product or quotient of
quantities bounded below by a domain constant `ℓ` (`nv, nl ≥ 1/16`, `oh, |ih| ≥ 1/2`, `a² ≥ 1/2`, Fresnel margin,
`D ≥ a²/(π(1)²)`, ...); sampling the domain gives a smallest intermediate of `1.25e-3`
(`scripts/lobe-error`, `weighted.py`).  This file turns "all factors are at least `ℓ`" into the side condition: a partial
product of `k` factors is at least `ℓ^k`, and `ℓ^k ≥ 2⁻¹²⁶` for the values used.
-/

namespace MtlxSpec.LobeError
open MtlxSpec.Binary32

theorem pow2_126_le (ℓ : ℚ) (k : ℕ) (hℓ : (1 : ℚ) / 10 ^ 4 ≤ ℓ) (hk : k ≤ 8) : pow2 (-126) ≤ ℓ ^ k := by
  have h1 : pow2 (-126) ≤ ((1 : ℚ) / 10 ^ 4) ^ 8 := by norm_num [pow2]
  have h2 : ((1 : ℚ) / 10 ^ 4) ^ 8 ≤ ((1 : ℚ) / 10 ^ 4) ^ k := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h3 : ((1 : ℚ) / 10 ^ 4) ^ k ≤ ℓ ^ k := pow_le_pow_left₀ (by norm_num) hℓ k
  linarith

theorem prod_lower (ℓ : ℚ) (hℓ : 0 ≤ ℓ) :
    ∀ xs : List ℚ, (∀ x ∈ xs, ℓ ≤ |x|) → ℓ ^ xs.length ≤ |xs.prod| := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x rest ih =>
    intro h
    simp only [List.length_cons, List.prod_cons, abs_mul, pow_succ]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    calc ℓ ^ rest.length * ℓ ≤ |rest.prod| * |x| := mul_le_mul h2 h1 hℓ (abs_nonneg _)
      _ = |x| * |rest.prod| := mul_comm _ _

/-- A product of `k ≤ 8` exact factors, each at least `10⁻⁴` in magnitude, is normal: the side condition of `round_Fl`. -/
theorem product_normal (xs : List ℚ) (hk : xs.length ≤ 8)
    (hx : ∀ x ∈ xs, (1 : ℚ) / 10 ^ 4 ≤ |x|) : pow2 (-126) ≤ |xs.prod| :=
  (pow2_126_le _ xs.length (le_refl _) hk).trans (prod_lower _ (by norm_num) xs hx)

/-- The transmission chain has at most 12 rounded operations but each partial product involves at most 8 of the domain factors
`G2/g1`, `T`, `D g1`, `oh`, `1/nv`, `1/(η η h²)`, `ih`, `1/nl`; with the sampled minimum `1.25e-3 ≥ 10⁻⁴` the side
condition `pow2 (-126) ≤ |r|` of `round_Fl` holds for every one. -/
theorem chain_side_condition (xs : List ℚ) (hk : xs.length ≤ 8) (hx : ∀ x ∈ xs, (1 : ℚ) / 10 ^ 4 ≤ |x|)
    (hfin : |xs.prod| < magnitudeRat maxFinite + pow2 103) :
    exponent (roundRat xs.prod false).bits < 255 ∧
      Fl u24 ((xs.prod : ℚ) : ℝ) ((value (roundRat xs.prod false).bits : ℚ) : ℝ) :=
  round_Fl xs.prod false (Or.inr (product_normal xs hk hx)) hfin

end MtlxSpec.LobeError
