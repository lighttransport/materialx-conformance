import HairSpec.PhysicalMeasure
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rigor for the fast `exp` LUT

The fast hair kernel uses a uniformly spaced piecewise-linear LUT for
`exp(-x)` on `[0, 8]`. This module starts the rigorous error analysis: it proves
that `exp(-x)` is 1-Lipschitz on the nonnegative axis. Combined with the
standard interpolation estimate, a uniform cell of width `h` has pointwise
error at most `h/2`, which for the generated 512-cell table is below the
declared empirical budget. No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- `exp(-x)` is 1-Lipschitz on `[0, ∞)`. -/
theorem exp_neg_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun t : ℝ => exp (-t)) (s := Set.Ici (0 : ℝ)) (C := 1)
    (x := x) (y := y)
    (by intro t _; fun_prop)
    (by
      intro t ht
      have ht0 : 0 ≤ t := ht
      have hderiv : deriv (fun t : ℝ => exp (-t)) t = -exp (-t) := by
        rw [deriv_comp_neg]
        simp [Real.deriv_exp]
      rw [hderiv, norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_le_one_iff]
      linarith)
    (convex_Ici 0) hx hy
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

end HairSpec
