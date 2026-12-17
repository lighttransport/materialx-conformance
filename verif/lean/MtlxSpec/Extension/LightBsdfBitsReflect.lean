import MtlxSpec.Extension.LightBsdfBitsFresnel
import MtlxSpec.Extension.LightBsdfRoundedReflection

/-! EXT-SUPPORT: EXT-003 — the bit-level `lb_reflect` is the one the error bound is about.

On finite inputs with components of magnitude at most one, `KernelBits.reflect` computes the rationals of
`reflect32`, so every component is within `64 u` of the exact reflection of the same words. Underflow needs no
assumption: `reflect32_error` already carries the subnormal reserve. -/

namespace MtlxSpec.LightBsdf.BitsReflect

open MtlxSpec.Binary32 MtlxSpec.LightBsdf.Underflow MtlxSpec.LightBsdf.KernelBits
open MtlxSpec.LightBsdf.BitsFresnel

/-- The components of a model vector. -/
def comp (a : V) (i : Fin 3) : ℚ := value (![a.x, a.y, a.z] i)

/-- **The replayed `lb_reflect` is within `64 u` of the exact reflection.** -/
theorem kernel_reflect_error (v h : V) (fv : ∀ i, exponent (![v.x, v.y, v.z] i) < 255)
    (fh : ∀ i, exponent (![h.x, h.y, h.z] i) < 255) (hv : ∀ i, |comp v i| ≤ 1) (hh : ∀ i, |comp h i| ≤ 1)
    (i : Fin 3) : |comp (KernelBits.reflect v h) i - reflectQ (comp v) (comp h) i| ≤ 64 * u32q := by
  have Rv : ∀ j, R (![v.x, v.y, v.z] j) (comp v j) := fun j => ⟨fv j, rfl⟩
  have Rh : ∀ j, R (![h.x, h.y, h.z] j) (comp h j) := fun j => ⟨fh j, rfl⟩
  have key : comp (KernelBits.reflect v h) i = reflect32 (comp v) (comp h) i := by
    set a := comp v with ha
    set b := comp h with hb
    have le100 : ∀ {x : ℚ}, |x| ≤ 64 → |x| ≤ (2 : ℚ) ^ (100 : ℤ) := fun h => h.trans (by norm_num)
    have rb : ∀ {x : ℚ} (k : ℤ), -126 ≤ k → k ≤ 6 → |x| ≤ (2 : ℚ) ^ k → |rnd x| ≤ (2 : ℚ) ^ k :=
      fun k h1 h2 h => rnd_le h1 (by omega) h
    have prod : ∀ j, |a j * b j| ≤ (2 : ℚ) ^ (0 : ℤ) := by
      intro j
      rw [abs_mul, zpow_zero]; exact mul_le_one₀ (hv j) (abs_nonneg _) (hh j)
    have p : ∀ j, |rnd (a j * b j)| ≤ 1 := fun j => by
      simpa using rb 0 (by norm_num) (by norm_num) (prod j)
    have P : ∀ j, R (mul' (![v.x, v.y, v.z] j) (![h.x, h.y, h.z] j)) (rnd (a j * b j)) := fun j =>
      R_mul (Rv j) (Rh j) (le100 ((prod j).trans (by norm_num)))
    have s1 : |rnd (a 0 * b 0) + rnd (a 1 * b 1)| ≤ (2 : ℚ) ^ (1 : ℤ) := by
      refine (abs_add_le _ _).trans ?_
      rw [zpow_one]; linarith [p 0, p 1]
    have S1 := R_add (P 0) (P 1) (le100 (s1.trans (by norm_num)))
    have s1r := rb 1 (by norm_num) (by norm_num) s1
    have s2 : |rnd (rnd (a 0 * b 0) + rnd (a 1 * b 1)) + rnd (a 2 * b 2)| ≤ (2 : ℚ) ^ (2 : ℤ) := by
      refine (abs_add_le _ _).trans ?_
      rw [zpow_one] at s1r
      rw [show (2 : ℚ) ^ (2 : ℤ) = 4 by norm_num]; linarith [p 2]
    have S2 := R_add S1 (P 2) (le100 (s2.trans (by norm_num)))
    have s2r := rb 2 (by norm_num) (by norm_num) s2
    have edot : dot32 a b = rnd (rnd (rnd (a 0 * b 0) + rnd (a 1 * b 1)) + rnd (a 2 * b 2)) := rfl
    have D : R (KernelBits.dot v h) (dot32 a b) := S2
    have dbound : |dot32 a b| ≤ 4 := by
      rw [edot]; exact s2r.trans (by norm_num)
    have two : |2 * dot32 a b| ≤ (2 : ℚ) ^ (3 : ℤ) := by
      rw [abs_mul, abs_two, show (2 : ℚ) ^ (3 : ℤ) = 8 by norm_num]; linarith
    have C := R_mul R_two D (le100 (two.trans (by norm_num)))
    have cb := rb 3 (by norm_num) (by norm_num) two
    have comp_i : ∀ j, R (sub' (mul' (mul' (KernelBits.q 2) (KernelBits.dot v h)) (![h.x, h.y, h.z] j))
        (![v.x, v.y, v.z] j)) (rnd (rnd (rnd (2 * dot32 a b) * b j) - a j)) := by
      intro j
      have m : |rnd (2 * dot32 a b) * b j| ≤ (2 : ℚ) ^ (3 : ℤ) := by
        rw [abs_mul]
        exact (mul_le_mul cb (hh j) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have M := R_mul C (Rh j) (le100 (m.trans (by norm_num)))
      have mr := rb 3 (by norm_num) (by norm_num) m
      refine R_sub M (Rv j) (le100 ?_)
      refine (abs_sub _ _).trans ?_
      rw [show (2 : ℚ) ^ (3 : ℤ) = 8 by norm_num] at mr
      linarith [hv j]
    have out : ∀ j, ![(KernelBits.reflect v h).x, (KernelBits.reflect v h).y, (KernelBits.reflect v h).z] j =
        sub' (mul' (mul' (KernelBits.q 2) (KernelBits.dot v h)) (![h.x, h.y, h.z] j)) (![v.x, v.y, v.z] j) := by
      intro j; fin_cases j <;> rfl
    have e2 : dot32 a b + dot32 a b = 2 * dot32 a b := by ring
    unfold comp
    rw [out i, (comp_i i).2]
    unfold reflect32
    rw [e2]
    rfl
  rw [key]
  exact reflect32_error (comp v) (comp h) hv hh i

end MtlxSpec.LightBsdf.BitsReflect
