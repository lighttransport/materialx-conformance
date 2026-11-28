import HairSpec.PhysicalMeasure
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rigor for the fast `exp` LUT

The fast hair kernel uses a uniformly spaced piecewise-linear LUT for
`exp(-x)` on `[0, 8]`. This module proves the rigorous error analysis: it shows
that `exp(-x)` is 1-Lipschitz on the nonnegative axis, that a uniform cell of
width `h` has pointwise interpolation error at most `h/2`, and that fitted node
values with error `δ` contribute only `δ` on top. For the generated 512-cell
table (`h = 1/64`) the interpolation part is at most `1/128`. No axioms, no
`sorry`.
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

/-- Piecewise-linear interpolation between two nodes. -/
noncomputable def linearInterp (a b fa fb x : ℝ) : ℝ :=
  ((b - x) / (b - a)) * fa + ((x - a) / (b - a)) * fb

/-- Uniform-grid interpolation error for a 1-Lipschitz function: the chord is
within half a cell of the function. -/
theorem linearInterp_error_le_half {f : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hlip : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |f u - f v| ≤ |u - v|) :
    |linearInterp a b (f a) (f b) x - f x| ≤ (b - a) / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
  have hw0 : 0 ≤ (b - x) / (b - a) := div_nonneg hbx hba.le
  have hw1 : 0 ≤ (x - a) / (b - a) := div_nonneg hxa hba.le
  have hax : |a - x| = x - a := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hbx' : |b - x| = b - x := abs_of_nonneg hbx
  have hxa_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hxb_mem : x ∈ Set.Icc a b := hx
  have hbb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  have h1 : |f a - f x| ≤ x - a := by
    simpa [hax] using hlip a hxa_mem x hxb_mem
  have h2 : |f b - f x| ≤ b - x := by
    simpa [hbx'] using hlip b hbb_mem x hxb_mem
  calc
    |linearInterp a b (f a) (f b) x - f x| =
        |((b - x) / (b - a)) * (f a - f x) +
          ((x - a) / (b - a)) * (f b - f x)| := by
      congr 1
      unfold linearInterp
      field_simp [ne_of_gt hba]
      ring
    _ ≤ |((b - x) / (b - a)) * (f a - f x)| +
        |((x - a) / (b - a)) * (f b - f x)| := abs_add_le _ _
    _ = (b - x) / (b - a) * |f a - f x| +
        (x - a) / (b - a) * |f b - f x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1]
    _ ≤ (b - x) / (b - a) * (x - a) +
        (x - a) / (b - a) * (b - x) := by
      gcongr
    _ = 2 * (x - a) * (b - x) / (b - a) := by
      field_simp [ne_of_gt hba]
      ring
    _ ≤ (b - a) / 2 := by
      rw [div_le_iff₀ hba]
      nlinarith [sq_nonneg (a + b - 2 * x)]

/-- Per-cell error of the uniform `exp(-x)` LUT.  With `h = 1/64` (the
generated 512-cell table), the bound is `1/128`. -/
theorem exp_lut_cell_error {a h x : ℝ} (hh : 0 < h) (ha : 0 ≤ a)
    (hx : x ∈ Set.Icc a (a + h)) :
    |linearInterp a (a + h) (exp (-a)) (exp (-(a + h))) x - exp (-x)| ≤ h / 2 := by
  have h := linearInterp_error_le_half (f := fun t : ℝ => exp (-t))
    (a := a) (b := a + h) (x := x) (by linarith) hx
    (by
      intro u hu v hv
      exact exp_neg_lipschitz (by linarith [hu.1, ha]) (by linarith [hv.1, ha]))
  simpa using h

/-- Specialization to the generated 512-cell table: step `1/64`, per-cell
error at most `1/128`. -/
theorem exp_lut_512_cell_error {a x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Set.Icc a (a + 1 / 64)) :
    |linearInterp a (a + 1 / 64) (exp (-a)) (exp (-(a + 1 / 64))) x - exp (-x)| ≤
      1 / 128 := by
  have h := exp_lut_cell_error (a := a) (h := 1 / 64) (x := x)
    (by norm_num) ha hx
  norm_num at h ⊢
  exact h

/-- The generated 512-cell, step-`1/64` linear LUT for `exp(-x)`, with the
cell index clamped to the last cell, mirroring `fast_exp_neg` on `[0, 8]`. -/
noncomputable def expLut512 (x : ℝ) : ℝ :=
  let k : ℕ := min (Nat.floor (x * 64)) 511
  let a : ℝ := (k : ℝ) / 64
  linearInterp a (a + 1 / 64) (exp (-a)) (exp (-(a + 1 / 64))) x

/-- Domain-wide error of the 512-cell LUT: on `[0, 8]` the interpolation is
within `1/128` of `exp(-x)`, independently of the fitted node data. -/
theorem expLut512_error_le {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    |expLut512 x - exp (-x)| ≤ 1 / 128 := by
  have hp0 : 0 ≤ x * 64 := by positivity
  set k : ℕ := min (Nat.floor (x * 64)) 511 with hk
  have hk_le : (k : ℝ) ≤ x * 64 := by
    have h1 : (k : ℝ) ≤ (Nat.floor (x * 64) : ℝ) := by
      exact_mod_cast min_le_left (Nat.floor (x * 64)) 511
    have h2 : (Nat.floor (x * 64) : ℝ) ≤ x * 64 := Nat.floor_le hp0
    linarith
  have hk_up : x * 64 ≤ (k : ℝ) + 1 := by
    by_cases hc : Nat.floor (x * 64) ≤ 511
    · have hk' : k = Nat.floor (x * 64) := by simp [hk, min_eq_left hc]
      rw [hk']
      have := Nat.lt_floor_add_one (x * 64)
      linarith
    · have hk' : k = 511 := by
        simp [hk, min_eq_right (le_of_lt (not_le.mp hc))]
      rw [hk']
      have : x * 64 ≤ 512 := by nlinarith [hx8]
      norm_num
      linarith
  have ha0 : 0 ≤ (k : ℝ) / 64 := by positivity
  have hxmem : x ∈ Set.Icc ((k : ℝ) / 64) ((k : ℝ) / 64 + 1 / 64) := by
    constructor <;> linarith
  have h := exp_lut_512_cell_error (a := (k : ℝ) / 64) (x := x) ha0 hxmem
  simpa [expLut512, hk] using h

/-- Linear interpolation is stable under node perturbations: if both nodes are
within `δ` of the true values, the interpolant is within `δ + h/2` of the true
function. This isolates the fitted-table rounding error from the interpolation
error. -/
theorem linearInterp_error_le_of_node_error {f : ℝ → ℝ} {a b fa fb x δ : ℝ}
    (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hfa : |fa - f a| ≤ δ) (hfb : |fb - f b| ≤ δ)
    (hlip : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |f u - f v| ≤ |u - v|) :
    |linearInterp a b fa fb x - f x| ≤ δ + (b - a) / 2 := by
  have htrue : |linearInterp a b (f a) (f b) x - f x| ≤ (b - a) / 2 :=
    linearInterp_error_le_half hab hx hlip
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw0 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have hw1 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hwsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp [ne_of_gt hba]
    ring
  have hnode : |linearInterp a b fa fb x - linearInterp a b (f a) (f b) x| ≤ δ := by
    have hsplit :
        linearInterp a b fa fb x - linearInterp a b (f a) (f b) x =
          (b - x) / (b - a) * (fa - f a) + (x - a) / (b - a) * (fb - f b) := by
      unfold linearInterp
      field_simp [ne_of_gt hba]
      ring
    rw [hsplit]
    calc
      |(b - x) / (b - a) * (fa - f a) + (x - a) / (b - a) * (fb - f b)| ≤
          |(b - x) / (b - a) * (fa - f a)| +
            |(x - a) / (b - a) * (fb - f b)| := abs_add_le _ _
      _ = (b - x) / (b - a) * |fa - f a| +
            (x - a) / (b - a) * |fb - f b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1]
      _ ≤ (b - x) / (b - a) * δ + (x - a) / (b - a) * δ := by gcongr
      _ = δ := by rw [← add_mul, hwsum, one_mul]
  calc
    |linearInterp a b fa fb x - f x| =
        |(linearInterp a b fa fb x - linearInterp a b (f a) (f b) x) +
          (linearInterp a b (f a) (f b) x - f x)| := by
      congr 1
      ring
    _ ≤ |linearInterp a b fa fb x - linearInterp a b (f a) (f b) x| +
          |linearInterp a b (f a) (f b) x - f x| := abs_add_le _ _
    _ ≤ δ + (b - a) / 2 := add_le_add hnode htrue

/-- Per-cell `exp(-x)` LUT error with perturbed node values: `δ` from the stored
table plus the proved interpolation bound `1/128`. -/
theorem exp_lut_512_cell_error_of_nodes {a fa fb x δ : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Set.Icc a (a + 1 / 64))
    (hfa : |fa - exp (-a)| ≤ δ) (hfb : |fb - exp (-(a + 1 / 64))| ≤ δ) :
    |linearInterp a (a + 1 / 64) fa fb x - exp (-x)| ≤ δ + 1 / 128 := by
  have h := linearInterp_error_le_of_node_error (f := fun t : ℝ => exp (-t))
    (a := a) (b := a + 1 / 64) (fa := fa) (fb := fb) (x := x) (δ := δ)
    (by linarith) hx hfa hfb
    (fun u hu v hv =>
      exp_neg_lipschitz (by linarith [hu.1, ha]) (by linarith [hv.1, ha]))
  have hhalf : (a + 1 / 64 - a) / 2 = 1 / 128 := by norm_num
  rw [hhalf] at h
  exact h

end HairSpec
