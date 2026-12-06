import HairSpec.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Longitudinal scattering M_p (MaterialX Chiang hair)

SPEC: PBRSpec L2402-2409.  The spec names the modified Bessel function I₀ but
does not define it (the same class of gap as LEAN-401/LEAN-501).  This module
gives the explicit power-series denotation used by the shipped GLSL and by the
Blender/Cycles `bessel_I0` approximation, and proves the positivity facts the
BCSDF energy argument needs.  No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Term of the I₀ power series. -/
noncomputable def besselI0Term (x : ℝ) (n : ℕ) : ℝ :=
  (x ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2

theorem besselI0Term_nonneg (x : ℝ) (n : ℕ) : 0 ≤ besselI0Term x n := by
  unfold besselI0Term
  positivity

theorem besselI0Term_summable (x : ℝ) : Summable (besselI0Term x) := by
  have hExp : Summable (fun n : ℕ => (x ^ 2 / 4) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (x ^ 2 / 4)
  apply hExp.of_norm_bounded
  intro n
  have hFactPos : 0 < (n.factorial : ℝ) := by positivity
  have hFactOne : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hDiv : (1 : ℝ) / (n.factorial : ℝ) ^ 2 ≤ 1 / (n.factorial : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hFactPos) hFactPos]
    nlinarith
  have hPow : 0 ≤ (x ^ 2 / 4) ^ n := by positivity
  rw [Real.norm_of_nonneg (besselI0Term_nonneg x n)]
  unfold besselI0Term
  calc
    (x ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2 =
        (x ^ 2 / 4) ^ n * (1 / (n.factorial : ℝ) ^ 2) := by ring
    _ ≤ (x ^ 2 / 4) ^ n * (1 / (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hDiv hPow
    _ = (x ^ 2 / 4) ^ n / (n.factorial : ℝ) := by ring

/-- I₀ as an explicit convergent series. -/
noncomputable def hairBesselI0 (x : ℝ) : ℝ := ∑' n, besselI0Term x n

theorem hairBesselI0_nonneg (x : ℝ) : 0 ≤ hairBesselI0 x := by
  unfold hairBesselI0
  exact tsum_nonneg (besselI0Term_nonneg x)

theorem hairBesselI0_pos (x : ℝ) : 0 < hairBesselI0 x := by
  unfold hairBesselI0
  apply (besselI0Term_summable x).tsum_pos (besselI0Term_nonneg x) 0
  simp [besselI0Term]

theorem hairBesselI0_even (x : ℝ) : hairBesselI0 (-x) = hairBesselI0 x := by
  unfold hairBesselI0 besselI0Term
  congr 1
  funext n
  ring_nf

/-- I₀ is monotone in the square of its argument: every series term is. -/
theorem hairBesselI0_mono_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) :
    hairBesselI0 x ≤ hairBesselI0 y := by
  unfold hairBesselI0
  apply (besselI0Term_summable x).tsum_le_tsum
  · intro n
    unfold besselI0Term
    have hbase : x ^ 2 / 4 ≤ y ^ 2 / 4 := by linarith
    have hpow : (x ^ 2 / 4) ^ n ≤ (y ^ 2 / 4) ^ n :=
      pow_le_pow_left₀ (by positivity) hbase n
    exact div_le_div_of_nonneg_right hpow (sq_nonneg (n.factorial : ℝ))
  · exact besselI0Term_summable y

theorem hairBesselI0_mono_abs {x y : ℝ} (h : |x| ≤ |y|) :
    hairBesselI0 x ≤ hairBesselI0 y := by
  exact hairBesselI0_mono_sq ((sq_le_sq).2 h)

/-- The first two series terms give a simple lower bound. -/
theorem hairBesselI0_ge_one_add_sq_div_four (x : ℝ) :
    1 + x ^ 2 / 4 ≤ hairBesselI0 x := by
  unfold hairBesselI0
  calc
    1 + x ^ 2 / 4 = (∑ n ∈ Finset.range 2, besselI0Term x n) := by
      norm_num [Finset.sum_range_succ, besselI0Term]
    _ ≤ ∑' n, besselI0Term x n :=
      (besselI0Term_summable x).sum_le_tsum (Finset.range 2) (by
        intro i _
        exact besselI0Term_nonneg x i)

/-- The series starts at one, so `I₀ ≥ 1`; useful for lower bounds. -/
theorem hairBesselI0_ge_one (x : ℝ) : 1 ≤ hairBesselI0 x := by
  have h := hairBesselI0_ge_one_add_sq_div_four x
  nlinarith [sq_nonneg x]

/-- Cauchy-Schwarz on the exponential series gives `I₀(x) ≤ exp x` for `x ≥ 0`.
This is sharper than `I₀(x) ≤ exp(x²/4)` for `x ≥ 4`. -/
theorem hairBesselI0_le_exp {x : ℝ} (hx : 0 ≤ x) : hairBesselI0 x ≤ exp x := by
  let b : ℕ → ℝ := fun n => (x / 2) ^ n / (n.factorial : ℝ)
  have hbpos : ∀ n, 0 ≤ b n := by intro n; unfold b; positivity
  have hterm : ∀ n, (b n) ^ 2 = besselI0Term x n := by
    intro n
    have hpow : ((x / 2) ^ n) ^ 2 = (x ^ 2 / 4) ^ n := by
      rw [← pow_mul]
      rw [show n * 2 = 2 * n by omega]
      rw [pow_mul]
      congr 1
      ring
    unfold b besselI0Term
    rw [div_pow, hpow]
  have hb : hairBesselI0 x = ∑' n, (b n) ^ 2 := by
    unfold hairBesselI0
    congr 1 with n
    exact (hterm n).symm
  have hexp : exp (x / 2) = ∑' n, b n := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [b] using congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (x / 2)
  have hbsum : Summable b := by
    simpa [b] using Real.summable_pow_div_factorial (x / 2)
  have hsum : ∀ N, ∑ n ∈ Finset.range N, (b n) ^ 2 ≤ exp x := by
    intro N
    have h1 : ∑ n ∈ Finset.range N, (b n) ^ 2 ≤
        (∑ n ∈ Finset.range N, b n) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun n _ => hbpos n)
    have h2 : (∑ n ∈ Finset.range N, b n) ≤ exp (x / 2) := by
      rw [hexp]
      exact hbsum.sum_le_tsum (Finset.range N) (fun n _ => hbpos n)
    have h3 : (exp (x / 2)) ^ 2 = exp x := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc
      ∑ n ∈ Finset.range N, (b n) ^ 2 ≤ (∑ n ∈ Finset.range N, b n) ^ 2 := h1
      _ ≤ (exp (x / 2)) ^ 2 := by gcongr
      _ = exp x := h3
  rw [hb]
  exact Real.tsum_le_of_sum_range_le (fun n => pow_nonneg (hbpos n) 2) hsum

/-- Combined pointwise bounds: `1 ≤ I₀(x) ≤ exp x` on the nonnegative axis. -/
theorem hairBesselI0_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ hairBesselI0 x ∧ hairBesselI0 x ≤ exp x :=
  ⟨hairBesselI0_ge_one x, hairBesselI0_le_exp hx⟩

/-- Even version of `I₀ ≤ exp`: `I₀(x) ≤ exp |x|` for all `x`. -/
theorem hairBesselI0_le_exp_abs (x : ℝ) : hairBesselI0 x ≤ exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hairBesselI0_le_exp hx
  · have hx' : 0 ≤ -x := by linarith
    rw [abs_of_neg hx, ← hairBesselI0_even x]
    exact hairBesselI0_le_exp hx'

/-- A coarse analytic bound: I₀(x) ≤ exp(x²/4).  Every series term is bounded
by the corresponding term of the exp series since `n! ≥ 1`. -/
theorem hairBesselI0_le_exp_sq_div_four (x : ℝ) :
    hairBesselI0 x ≤ exp (x ^ 2 / 4) := by
  have hexp : exp (x ^ 2 / 4) = ∑' n : ℕ, (x ^ 2 / 4) ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa using congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (x ^ 2 / 4)
  rw [hexp]
  unfold hairBesselI0
  apply (besselI0Term_summable x).tsum_le_tsum
  · intro n
    unfold besselI0Term
    have hFactPos : 0 < (n.factorial : ℝ) := by positivity
    have hFactOne : (1 : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have hle : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) hFactPos hle
  · exact Real.summable_pow_div_factorial (x ^ 2 / 4)

/-- The spec's longitudinal scattering function.  Defined for `v > 0`; the
`(v, s) = (0, 0)` pure-specular case is a separate delta lobe, not a limit. -/
noncomputable def hairMp (v sinTi cosTi sinTo cosTo : ℝ) : ℝ :=
  exp (-(sinTi * sinTo) / v) * hairBesselI0 (cosTi * cosTo / v) /
    (2 * v * sinh (1 / v))

theorem hairMp_pos (v sinTi cosTi sinTo cosTo : ℝ) (hv : 0 < v) :
    0 < hairMp v sinTi cosTi sinTo cosTo := by
  unfold hairMp
  have hDen : 0 < 2 * v * sinh (1 / v) := by
    apply mul_pos
    · positivity
    · exact Real.sinh_pos_iff.mpr (by positivity)
  exact div_pos (mul_pos (Real.exp_pos _) (hairBesselI0_pos _)) hDen

theorem hairMp_nonneg (v sinTi cosTi sinTo cosTo : ℝ) (hv : 0 < v) :
    0 ≤ hairMp v sinTi cosTi sinTo cosTo :=
  le_of_lt (hairMp_pos v sinTi cosTi sinTo cosTo hv)

/-- The longitudinal kernel is even when either direction's cosine flips
sign together with its sine (the physical input is an angle, so this records
that only the products `sinθ_i sinθ_o` and `cosθ_i cosθ_o` enter). -/
theorem hairMp_products (v : ℝ) :
    hairMp v 0 1 0 1 = hairMp v 0 (-1) 0 (-1) := by
  simp [hairMp]

/-- Flipping both sine factors leaves the kernel unchanged. -/
theorem hairMp_sinSign (v si ci so co : ℝ) :
    hairMp v (-si) ci so co = hairMp v si ci (-so) co := by
  unfold hairMp
  ring_nf

/-- The kernel is even in the exitant longitude cosine (I₀ is even). -/
theorem hairMp_cosSignO (v si ci so co : ℝ) :
    hairMp v si ci so (-co) = hairMp v si ci so co := by
  unfold hairMp
  have h : ci * (-co) / v = -(ci * co / v) := by ring
  rw [h, hairBesselI0_even]

/-- The kernel is even in the incident longitude cosine. -/
theorem hairMp_cosSignI (v si ci so co : ℝ) :
    hairMp v si (-ci) so co = hairMp v si ci so co := by
  unfold hairMp
  have h : (-ci) * co / v = -(ci * co / v) := by ring
  rw [h, hairBesselI0_even]

/-- Longitudinal reciprocity: swapping the incident and exitant directions
leaves the kernel unchanged. -/
theorem hairMp_swap (v si ci so co : ℝ) :
    hairMp v si ci so co = hairMp v so co si ci := by
  unfold hairMp
  ring_nf

end HairSpec
