import HairSpec.LutCert

/-!
# Second-order error of the stored `exp(-x)` LUT

`expLutStored_error_le` uses only the 1-Lipschitz bound (`h/2 = 1/128`). Here the
convexity / second-order argument gives `0 ≤ chord - exp(-x) ≤ h²/8 · (1 + 4h/9)`
on each cell of width `h = 1/64`, i.e. `≤ 145/4718592 ≈ 3.073·10⁻⁵`, so the stored
table is within `31·10⁻⁶` of `exp(-x)` on `[0, 8]`
(dense-grid empirical worst case `3.026·10⁻⁵`).
-/

namespace HairSpec

open Real

/-- Third-order Taylor upper bound `e^y ≤ 1 + y + y²/2 + 2|y|³/9` for `|y| ≤ 1`. -/
lemma exp_le_taylor3 {y : ℝ} (hy : |y| ≤ 1) :
    exp y ≤ 1 + y + y ^ 2 / 2 + 2 * |y| ^ 3 / 9 := by
  have h := Real.exp_bound hy (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have := (abs_le.1 h).2
  linarith

/-- **Exact-node chord error on one cell of width `1/64`.** -/
theorem exp_chord_cell_sharp {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Icc a (a + 1 / 64)) :
    0 ≤ linearInterp a (a + 1 / 64) (exp (-a)) (exp (-(a + 1 / 64))) x - exp (-x) ∧
      linearInterp a (a + 1 / 64) (exp (-a)) (exp (-(a + 1 / 64))) x - exp (-x) ≤
        145 / 4718592 := by
  set t := x - a with ht
  set u := a + 1 / 64 - x with hu
  have ht0 : 0 ≤ t := by rw [ht]; linarith [hx.1]
  have hu0 : 0 ≤ u := by rw [hu]; linarith [hx.2]
  have htu : t + u = 1 / 64 := by rw [ht, hu]; ring
  set E := exp (-x) with hE
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := by rw [hE, exp_le_one_iff]; linarith [hx.1]
  have hA : exp (-a) = E * exp t := by rw [hE, ← exp_add, ht]; ring_nf
  have hB : exp (-(a + 1 / 64)) = E * exp (-u) := by rw [hE, ← exp_add, hu]; ring_nf
  have hL : linearInterp a (a + 1 / 64) (exp (-a)) (exp (-(a + 1 / 64))) x - E =
      E * (64 * (u * (exp t - 1) + t * (exp (-u) - 1))) := by
    unfold linearInterp
    rw [hA, hB]
    have : a + 1 / 64 - a = 1 / 64 := by ring
    rw [this]
    have h1 : a + 1 / 64 - x = u := rfl
    have h2 : x - a = t := rfl
    rw [h1, h2]
    linear_combination (64 * E) * htu
  rw [hL]
  have hlt : t + 1 ≤ exp t := add_one_le_exp t
  have hlu : -u + 1 ≤ exp (-u) := add_one_le_exp (-u)
  have hut : t ≤ 1 / 64 := by linarith
  have huu : u ≤ 1 / 64 := by linarith
  have het := exp_le_taylor3 (y := t) (by rw [abs_of_nonneg ht0]; linarith)
  have heu := exp_le_taylor3 (y := -u) (by rw [abs_neg, abs_of_nonneg hu0]; linarith)
  rw [abs_of_nonneg ht0] at het
  rw [abs_neg, abs_of_nonneg hu0] at heu
  have hN0 : 0 ≤ u * (exp t - 1) + t * (exp (-u) - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left (show t ≤ exp t - 1 by linarith) hu0,
      mul_le_mul_of_nonneg_left (show -u ≤ exp (-u) - 1 by linarith) ht0]
  constructor
  · positivity
  · -- `N ≤ t u ((t+u)/2 + 2(t²+u²)/9)`
    have hN : u * (exp t - 1) + t * (exp (-u) - 1) ≤
        t * u * ((t + u) / 2 + 2 * (t ^ 2 + u ^ 2) / 9) := by
      nlinarith [mul_le_mul_of_nonneg_left
          (show exp t - 1 ≤ t + t ^ 2 / 2 + 2 * t ^ 3 / 9 by linarith) hu0,
        mul_le_mul_of_nonneg_left
          (show exp (-u) - 1 ≤ -u + (-u) ^ 2 / 2 + 2 * u ^ 3 / 9 by linarith) ht0]
    have htu4 : t * u ≤ 1 / 16384 := by nlinarith [sq_nonneg (t - u)]
    have hsq : t ^ 2 + u ^ 2 ≤ 1 / 4096 := by nlinarith
    have hN' : 64 * (u * (exp t - 1) + t * (exp (-u) - 1)) ≤ 145 / 4718592 := by
      have hinner : (t + u) / 2 + 2 * (t ^ 2 + u ^ 2) / 9 ≤ 145 / 18432 := by
        rw [htu]; linarith
      have hin0 : 0 ≤ (t + u) / 2 + 2 * (t ^ 2 + u ^ 2) / 9 := by positivity
      have := mul_le_mul htu4 hinner hin0 (by norm_num)
      nlinarith [mul_nonneg ht0 hu0]
    calc E * (64 * (u * (exp t - 1) + t * (exp (-u) - 1)))
        ≤ 1 * (64 * (u * (exp t - 1) + t * (exp (-u) - 1))) :=
          mul_le_mul_of_nonneg_right hE1 (by positivity)
      _ ≤ 145 / 4718592 := by linarith

/-- Interpolating perturbed nodes moves the chord by at most the node error. -/
lemma linearInterp_node_perturb {a x fa fb ga gb δ : ℝ} (hx : x ∈ Set.Icc a (a + 1 / 64))
    (hfa : |fa - ga| ≤ δ) (hfb : |fb - gb| ≤ δ) :
    |linearInterp a (a + 1 / 64) fa fb x - linearInterp a (a + 1 / 64) ga gb x| ≤ δ := by
  unfold linearInterp
  have hw : a + 1 / 64 - a = 1 / 64 := by ring
  rw [hw]
  have h0 : 0 ≤ a + 1 / 64 - x := by linarith [hx.2]
  have h1 : 0 ≤ x - a := by linarith [hx.1]
  have hsplit : (a + 1 / 64 - x) / (1 / 64) * fa + (x - a) / (1 / 64) * fb -
      ((a + 1 / 64 - x) / (1 / 64) * ga + (x - a) / (1 / 64) * gb) =
      (64 * (a + 1 / 64 - x)) * (fa - ga) + (64 * (x - a)) * (fb - gb) := by ring
  rw [hsplit]
  calc |(64 * (a + 1 / 64 - x)) * (fa - ga) + (64 * (x - a)) * (fb - gb)|
      ≤ (64 * (a + 1 / 64 - x)) * |fa - ga| + (64 * (x - a)) * |fb - gb| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (64 * (a + 1 / 64 - x)), abs_mul (64 * (x - a)), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 * (a + 1 / 64 - x)),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 * (x - a))]
    _ ≤ (64 * (a + 1 / 64 - x)) * δ + (64 * (x - a)) * δ := by
        gcongr
    _ = δ := by ring

/-- **Certified stored-table error on `[0, 8]`: `|expLutStored x - e^{-x}| ≤ 31·10⁻⁶`.** -/
theorem expLutStored_error_sharp {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    |expLutStored x - exp (-x)| ≤ 31 / 10 ^ 6 := by
  have hmem := expLut512_cell_mem hx0 hx8
  set k : ℕ := min (Nat.floor (x * 64)) 511 with hkdef
  have hk : k ≤ 511 := min_le_right _ _
  have ha : 0 ≤ (k : ℝ) / 64 := by positivity
  have hfa := lut_node_cert (k := k) (by omega)
  have hfb := lut_node_cert (k := k + 1) (by omega)
  have hb : exp (-((k + 1 : ℕ) : ℝ) / 64) = exp (-((k : ℝ) / 64 + 1 / 64)) := by
    congr 1; push_cast; ring
  have ha' : exp (-(k : ℝ) / 64) = exp (-((k : ℝ) / 64)) := by congr 1; ring
  rw [hb] at hfb
  rw [ha'] at hfa
  have hp := linearInterp_node_perturb hmem hfa hfb
  have hc := exp_chord_cell_sharp ha hmem
  have : expLutStored x = linearInterp ((k : ℝ) / 64) ((k : ℝ) / 64 + 1 / 64)
      (lutNode k) (lutNode (k + 1)) x := rfl
  rw [this]
  rw [abs_le] at hp ⊢
  constructor <;> nlinarith [hc.1, hc.2, hp.1, hp.2]

/-- **Logistic error with the stored table, sharp:** `31·10⁻⁶ / s` on the table domain. -/
theorem hairLogistic_expLutStored_error_sharp {x s : ℝ} (hs : 0 < s)
    (hx0 : 0 ≤ x / s) (hx8 : x / s ≤ 8) :
    |expLutStored (x / s) / (s * (1 + expLutStored (x / s)) ^ 2) - hairLogistic x s| ≤
      (31 / 10 ^ 6) / s :=
  hairLogistic_perturb hs (expLutStored_pos hx0 hx8).le
    (by simpa [neg_div] using expLutStored_error_sharp hx0 hx8)

end HairSpec
