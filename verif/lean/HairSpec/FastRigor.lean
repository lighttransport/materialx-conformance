import HairSpec.PhysicalMeasure
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rigor for the fast `exp` LUT

The fast hair kernel uses a uniformly spaced piecewise-linear LUT for
`exp(-x)` on `[0, 8]`. This module proves the rigorous error analysis: it shows
that `exp(-x)` is 1-Lipschitz on the nonnegative axis, that a uniform cell of
width `h` has pointwise interpolation error at most `h/2`, and that fitted node
values with error `δ` contribute only `δ` on top. For the generated 512-cell
table (`h = 1/64`) the interpolation part is at most `1/128`. The same error
propagates through the trimmed logistic with a `1/s` Lipschitz factor. No
axioms, no `sorry`.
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

/-- A convex combination of two positive node values is positive. -/
theorem linearInterp_pos {a b fa fb x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hfa : 0 < fa) (hfb : 0 < fb) : 0 < linearInterp a b fa fb x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw0 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have hw1 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp [ne_of_gt hba]
    ring
  unfold linearInterp
  by_cases hw : 0 < (b - x) / (b - a)
  · nlinarith [mul_pos hw hfa, mul_nonneg hw1 hfb.le]
  · have hw0' : (b - x) / (b - a) = 0 := le_antisymm (le_of_not_gt hw) hw0
    have hw1pos : 0 < (x - a) / (b - a) := by linarith
    nlinarith [mul_pos hw1pos hfb, mul_nonneg hw0 hfa.le]

/-- The generated 512-cell, step-`1/64` linear LUT for `exp(-x)`, with the
cell index clamped to the last cell, mirroring `fast_exp_neg` on `[0, 8]`. -/
noncomputable def expLut512 (x : ℝ) : ℝ :=
  let k : ℕ := min (Nat.floor (x * 64)) 511
  let a : ℝ := (k : ℝ) / 64
  linearInterp a (a + 1 / 64) (exp (-a)) (exp (-(a + 1 / 64))) x

/-- The 512-cell lookup's cell always contains the argument on `[0, 8]`. -/
theorem expLut512_cell_mem {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    x ∈ Set.Icc (((min (Nat.floor (x * 64)) 511 : ℕ) : ℝ) / 64)
      (((min (Nat.floor (x * 64)) 511 : ℕ) : ℝ) / 64 + 1 / 64) := by
  have hp0 : 0 ≤ x * 64 := by positivity
  have hk_le : ((min (Nat.floor (x * 64)) 511 : ℕ) : ℝ) ≤ x * 64 := by
    have h1 : ((min (Nat.floor (x * 64)) 511 : ℕ) : ℝ) ≤
        (Nat.floor (x * 64) : ℝ) := by
      exact_mod_cast min_le_left (Nat.floor (x * 64)) 511
    have h2 : (Nat.floor (x * 64) : ℝ) ≤ x * 64 := Nat.floor_le hp0
    linarith
  have hk_up : x * 64 ≤ ((min (Nat.floor (x * 64)) 511 : ℕ) : ℝ) + 1 := by
    by_cases hc : Nat.floor (x * 64) ≤ 511
    · have hk' : min (Nat.floor (x * 64)) 511 = Nat.floor (x * 64) :=
        min_eq_left hc
      rw [hk']
      have := Nat.lt_floor_add_one (x * 64)
      linarith
    · have hk' : min (Nat.floor (x * 64)) 511 = 511 :=
        min_eq_right (le_of_lt (not_le.mp hc))
      rw [hk']
      have : x * 64 ≤ 512 := by nlinarith [hx8]
      norm_num
      linarith
  constructor <;> linarith

/-- Domain-wide error of the 512-cell LUT: on `[0, 8]` the interpolation is
within `1/128` of `exp(-x)`, independently of the fitted node data. -/
theorem expLut512_error_le {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    |expLut512 x - exp (-x)| ≤ 1 / 128 := by
  have hmem := expLut512_cell_mem hx0 hx8
  have ha0 : 0 ≤ ((min (Nat.floor (x * 64)) 511 : ℕ) : ℝ) / 64 := by positivity
  have h := exp_lut_512_cell_error
    (a := ((min (Nat.floor (x * 64)) 511 : ℕ) : ℝ) / 64) (x := x) ha0 hmem
  simpa [expLut512] using h

/-- The LUT value is positive on its domain. -/
theorem expLut512_pos {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) : 0 < expLut512 x := by
  have hmem := expLut512_cell_mem hx0 hx8
  have hab : ((min (Nat.floor (x * 64)) 511 : ℕ) : ℝ) / 64 <
      ((min (Nat.floor (x * 64)) 511 : ℕ) : ℝ) / 64 + 1 / 64 := by linarith
  unfold expLut512
  exact linearInterp_pos hab hmem (Real.exp_pos _) (Real.exp_pos _)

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

/-- The normalized logistic is 1-Lipschitz in the exponential variable. -/
theorem hairLogistic_exp_lipschitz {s e e' : ℝ} (hs : 0 < s) (he : 0 ≤ e) (he' : 0 ≤ e') :
    |e' / (s * (1 + e') ^ 2) - e / (s * (1 + e) ^ 2)| ≤ |e' - e| / s := by
  have hcore : |e' / (1 + e') ^ 2 - e / (1 + e) ^ 2| ≤ |e' - e| := by
    have hden : (0 : ℝ) < (1 + e) ^ 2 * (1 + e') ^ 2 := by positivity
    have hdiff : e' / (1 + e') ^ 2 - e / (1 + e) ^ 2 =
        (e' - e) * (1 - e * e') / ((1 + e) ^ 2 * (1 + e') ^ 2) := by
      field_simp
      ring
    have hb : |1 - e * e'| ≤ (1 + e) ^ 2 * (1 + e') ^ 2 := by
      have hden1 : (1 : ℝ) ≤ (1 + e) ^ 2 * (1 + e') ^ 2 := by
        nlinarith [sq_nonneg e, sq_nonneg e', sq_nonneg (e * e')]
      have hbase : e * e' ≤ (1 + e) * (1 + e') := by
        nlinarith [mul_nonneg he he']
      have hprod : (1 + e) * (1 + e') ≤ (1 + e) ^ 2 * (1 + e') ^ 2 := by
        apply mul_le_mul
        · nlinarith
        · nlinarith
        · positivity
        · positivity
      have hkey : e * e' ≤ (1 + e) ^ 2 * (1 + e') ^ 2 := hbase.trans hprod
      have hnn : 0 ≤ e * e' := mul_nonneg he he'
      rcases le_or_gt (e * e') 1 with hle | hgt
      · have hpos : 0 ≤ 1 - e * e' := by linarith
        rw [abs_of_nonneg hpos]
        linarith [hden1, hle, hnn]
      · have hneg : 1 - e * e' < 0 := by linarith
        rw [abs_of_neg hneg]
        have hmono : e * e' - 1 ≤ (1 + e) ^ 2 * (1 + e') ^ 2 := by
          linarith [hkey, hgt]
        linarith
    rw [hdiff, abs_div, abs_mul, abs_of_pos hden]
    rw [div_le_iff₀ hden]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have heq : e' / (s * (1 + e') ^ 2) - e / (s * (1 + e) ^ 2)
      = (e' / (1 + e') ^ 2 - e / (1 + e) ^ 2) / s := by
    field_simp
  rw [heq, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hcore hs.le

/-- The trimmed logistic inherits the exponential error: replacing
`exp(-x/s)` by an approximation within `ε` changes the logistic by at most
`ε/s`. -/
theorem hairLogistic_perturb {x s e ε : ℝ} (hs : 0 < s) (he : 0 ≤ e)
    (hε : |e - exp (-x / s)| ≤ ε) :
    |e / (s * (1 + e) ^ 2) - hairLogistic x s| ≤ ε / s := by
  calc
    |e / (s * (1 + e) ^ 2) - hairLogistic x s| =
        |e / (s * (1 + e) ^ 2) -
          exp (-x / s) / (s * (1 + exp (-x / s)) ^ 2)| := by rw [hairLogistic]
    _ ≤ |e - exp (-x / s)| / s :=
      hairLogistic_exp_lipschitz hs (Real.exp_pos _).le he
    _ ≤ ε / s := by gcongr

/-- LUT-induced error in the trimmed logistic on the table domain: the proved
`1/128` exponential error propagates with the `1/s` Lipschitz factor. -/
theorem hairLogistic_expLut512_error {x s : ℝ} (hs : 0 < s)
    (hx0 : 0 ≤ x / s) (hx8 : x / s ≤ 8) :
    |expLut512 (x / s) / (s * (1 + expLut512 (x / s)) ^ 2) - hairLogistic x s| ≤
      (1 / 128) / s :=
  hairLogistic_perturb hs (le_of_lt (expLut512_pos hx0 hx8))
    (by simpa [neg_div] using expLut512_error_le hx0 hx8)

/-- A concrete numeric bound: `exp(-8) ≤ 1/256`. -/
theorem exp_neg_eight_le_inv_256 : exp (-8 : ℝ) ≤ 1 / 256 := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have h8 : (256 : ℝ) ≤ exp 8 := by
    calc
      (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ (exp 1) ^ 8 := by gcongr
      _ = exp 8 := by
        rw [← Real.exp_nat_mul]
        norm_num
  rw [Real.exp_neg]
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 256) h8
  simpa [one_div] using h

/-- Rigorous error of the large-argument `sinh` log-asymptotic used by the fast
kernel: for `y ≥ 4` the difference between `y - log 2` and `log (sinh y)` is at
most `1/128`. -/
theorem log_sinh_asymptotic_error {y : ℝ} (hy : 4 ≤ y) :
    |y - log 2 - log (sinh y)| ≤ 1 / 128 := by
  have h8err : exp (-(2 * y)) ≤ exp (-8) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have htiny : exp (-(2 * y)) ≤ 1 / 256 :=
    h8err.trans exp_neg_eight_le_inv_256
  have ht0 : 0 ≤ exp (-(2 * y)) := (Real.exp_pos _).le
  have ht_half : exp (-(2 * y)) ≤ 1 / 2 := by linarith
  have ht1 : 1 - exp (-(2 * y)) > 0 := by linarith
  have hsinh : sinh y = exp y * (1 - exp (-(2 * y))) / 2 := by
    rw [Real.sinh_eq]
    have h : exp (-y) = exp y * exp (-(2 * y)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h]
    ring
  have hlog : log (sinh y) = y + log (1 - exp (-(2 * y))) - log 2 := by
    rw [hsinh]
    rw [Real.log_div (by positivity) (by norm_num)]
    rw [Real.log_mul (Real.exp_pos _).ne' ht1.ne']
    rw [Real.log_exp]
  rw [hlog]
  have hsimp : y - log 2 - (y + log (1 - exp (-(2 * y))) - log 2)
      = -log (1 - exp (-(2 * y))) := by ring
  rw [hsimp]
  have hlog_le : log (1 - exp (-(2 * y))) ≤ 0 := by
    apply Real.log_nonpos (by linarith)
    linarith
  have hlow : 0 ≤ -log (1 - exp (-(2 * y))) := by linarith
  have hup : -log (1 - exp (-(2 * y))) ≤ 2 * exp (-(2 * y)) := by
    have hinv : -log (1 - exp (-(2 * y))) = log ((1 - exp (-(2 * y)))⁻¹) := by
      rw [Real.log_inv]
    rw [hinv]
    have hbound := Real.log_le_sub_one_of_pos (inv_pos.mpr ht1)
    have heq : (1 - exp (-(2 * y)))⁻¹ - 1
        = exp (-(2 * y)) / (1 - exp (-(2 * y))) := by
      field_simp
      ring
    rw [heq] at hbound
    have hratio : exp (-(2 * y)) / (1 - exp (-(2 * y))) ≤ 2 * exp (-(2 * y)) := by
      rw [div_le_iff₀ ht1]
      nlinarith [ht_half, ht0]
    linarith
  have hconst : 2 * exp (-(2 * y)) ≤ 1 / 128 := by
    nlinarith [htiny, ht0]
  rw [abs_of_nonneg hlow]
  linarith

end HairSpec
