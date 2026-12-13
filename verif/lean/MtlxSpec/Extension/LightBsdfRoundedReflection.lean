import MtlxSpec.Extension.LightBsdfBinary32Bound

/-! EXT-SUPPORT: EXT-003 — binary32 error of the reflection step `2 (v·h) h − v`.

The bound starts from given view and microfacet-normal words. It does not cover the error of
the sampled normal itself, which depends on the renderer's sine and cosine. -/
namespace MtlxSpec.LightBsdf
open Binary32

/-- `v·h`, summed left to right with every operation rounded. -/
def dot32 (v h : Fin 3 → ℚ) : ℚ :=
  round32 (round32 (round32 (v 0 * h 0) + round32 (v 1 * h 1)) + round32 (v 2 * h 2))

/-- SPEC: MaterialX.PBRSpec.md L572-590 -/
def reflect32 (v h : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  round32 (round32 (round32 (dot32 v h + dot32 v h) * h i) - v i)

/-- The same reflection with exact arithmetic. -/
def reflectQ (v h : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  2 * (v 0 * h 0 + v 1 * h 1 + v 2 * h 2) * h i - v i

private theorem step {x X e M : ℚ} (hx : |x - X| ≤ e) (hm : |x| ≤ M) (h1 : M ≤ 1000) :
    |round32 x - X| ≤ u32q * M + eta32q + e := by
  have r := round32_error x (lt_maxMag (hm.trans h1))
  have u := mul_le_mul_of_nonneg_left hm u32q_nonneg
  calc |round32 x - X| ≤ |round32 x - x| + |x - X| := abs_sub_le _ _ _
    _ ≤ u32q * M + eta32q + e := by linarith

private theorem size {x X e M : ℚ} (h : |x - X| ≤ e) (hX : |X| ≤ M) : |x| ≤ M + e := by
  have := abs_sub_abs_le_abs_sub x X
  linarith

/-- Each component is within 64 unit roundoffs of the exact reflection of the same words. -/
theorem reflect32_error (v h : Fin 3 → ℚ) (hv : ∀ i, |v i| ≤ 1) (hh : ∀ i, |h i| ≤ 1)
    (i : Fin 3) : |reflect32 v h i - reflectQ v h i| ≤ 64 * u32q := by
  have uq : u32q = 1/16777216 := by unfold u32q pow2; norm_num
  have eta : eta32q ≤ u32q / 1000 := by
    rw [uq]; unfold eta32q pow2; norm_num
  have eta0 : (0:ℚ) ≤ eta32q := by unfold eta32q pow2; positivity
  have prod : ∀ a b : ℚ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := by
    intro a b ha hb
    rw [abs_mul]
    exact mul_le_one₀ ha (abs_nonneg _) hb
  have p : ∀ j, |round32 (v j * h j) - v j * h j| ≤ u32q * 1 + eta32q + 0 := fun j =>
    step (by simp) (prod _ _ (hv j) (hh j)) (by norm_num)
  have pm : ∀ j, |round32 (v j * h j)| ≤ 1 + (u32q * 1 + eta32q + 0) := fun j =>
    size (p j) (prod _ _ (hv j) (hh j))
  have sumErr : ∀ a b A B ea eb : ℚ, |a - A| ≤ ea → |b - B| ≤ eb →
      |(a + b) - (A + B)| ≤ ea + eb := by
    intro a b A B ea eb x y
    rw [show a + b - (A + B) = (a - A) + (b - B) by ring]
    exact (abs_add_le _ _).trans (add_le_add x y)
  have s := step (sumErr _ _ _ _ _ _ (p 0) (p 1))
    (M := 3) ((abs_add_le _ _).trans ((add_le_add (pm 0) (pm 1)).trans (by
      rw [uq]; rw [uq] at eta; linarith))) (by norm_num)
  have sX : |v 0 * h 0 + v 1 * h 1| ≤ 2 := (abs_add_le _ _).trans
    ((add_le_add (prod _ _ (hv 0) (hh 0)) (prod _ _ (hv 1) (hh 1))).trans_eq (by norm_num))
  have sm := size s sX
  have d := step (sumErr _ _ _ _ _ _ s (p 2)) (M := 4) ((abs_add_le _ _).trans
    ((add_le_add sm (pm 2)).trans (by rw [uq]; rw [uq] at eta; linarith))) (by norm_num)
  have dX : |v 0 * h 0 + v 1 * h 1 + v 2 * h 2| ≤ 3 := (abs_add_le _ _).trans
    ((add_le_add sX (prod _ _ (hv 2) (hh 2))).trans_eq (by norm_num))
  change |dot32 v h - _| ≤ _ at d
  have d9 : |dot32 v h - (v 0 * h 0 + v 1 * h 1 + v 2 * h 2)| ≤ 11 * u32q :=
    d.trans (by rw [uq]; rw [uq] at eta; linarith)
  set D := v 0 * h 0 + v 1 * h 1 + v 2 * h 2 with hD
  have dm := size d9 dX
  have c := step (sumErr _ _ _ _ _ _ d9 d9) (M := 7) ((abs_add_le _ _).trans
    ((add_le_add dm dm).trans (by rw [uq]; norm_num))) (by norm_num)
  have c30 : |round32 (dot32 v h + dot32 v h) - (D + D)| ≤ 30 * u32q :=
    c.trans (by rw [uq]; rw [uq] at eta; linarith)
  have cX : |D + D| ≤ 6 := (abs_add_le _ _).trans ((add_le_add dX dX).trans_eq (by norm_num))
  have cm := size c30 cX
  set C := round32 (dot32 v h + dot32 v h) with hC
  have qe : |C * h i - (D + D) * h i| ≤ 30 * u32q := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul c30 (hh i) (abs_nonneg _) (by rw [uq]; norm_num)).trans_eq (mul_one _)
  have qm : |C * h i| ≤ 7 := by
    rw [abs_mul]
    refine (mul_le_mul cm (hh i) (abs_nonneg _) (by rw [uq]; norm_num)).trans ?_
    rw [uq]; norm_num
  have q := step qe qm (by norm_num)
  have qX : |(D + D) * h i| ≤ 6 := by
    rw [abs_mul]
    exact (mul_le_mul cX (hh i) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have qm' := size q qX
  have fe : |(round32 (C * h i) - v i) - ((D + D) * h i - v i)| ≤
      u32q * 7 + eta32q + 30 * u32q := by
    rw [sub_sub_sub_cancel_right]; exact q
  have f := step fe (M := 8) ((abs_sub _ _).trans ((add_le_add qm' (hv i)).trans (by
    rw [uq]; rw [uq] at eta; linarith))) (by norm_num)
  have ex : reflectQ v h i = (D + D) * h i - v i := by
    unfold reflectQ; rw [hD]; ring
  rw [ex]
  unfold reflect32
  rw [← hC]
  exact f.trans (by rw [uq]; rw [uq] at eta; linarith)

end MtlxSpec.LightBsdf
