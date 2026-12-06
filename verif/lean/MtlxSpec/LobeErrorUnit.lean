import MtlxSpec.LobeErrorHalfNum

/-!
Unit-length hypotheses for the half-vector error `half_E`.

`half_E` needs `m² ≤ |hraw|²` for `hraw = wo + wi/η`.  For exact unit vectors
`|hraw| ≥ |1 - 1/η|`; float "unit" vectors have `|P - 1| ≤ δ` for `P` their squared norm.
`hraw_sq_lower` gives the bound from the norms alone (reverse triangle inequality through
Cauchy–Schwarz), and `m_entering`, `m_exiting` instantiate it for the table's two IOR directions.
-/

namespace MtlxSpec.LobeError

theorem hraw_sq_lower {x1 x2 x3 y1 y2 y3 η px qx py qy m : ℝ} (hη : 0 < η)
    (hpx : 0 ≤ px) (hpy : 0 ≤ py) (hqx : 0 ≤ qx) (hqy : 0 ≤ qy) (hm0 : 0 ≤ m)
    (hx : px ^ 2 ≤ x1 ^ 2 + x2 ^ 2 + x3 ^ 2) (hx' : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ qx ^ 2)
    (hy : py ^ 2 ≤ y1 ^ 2 + y2 ^ 2 + y3 ^ 2) (hy' : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ qy ^ 2)
    (hm : m ≤ py / η - qx ∨ m ≤ px - qy / η) :
    m ^ 2 ≤ (x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2 := by
  obtain ⟨a, ha0, haa⟩ : ∃ a : ℝ, 0 ≤ a ∧ a * a = x1 ^ 2 + x2 ^ 2 + x3 ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.mul_self_sqrt (by positivity)⟩
  obtain ⟨b, hb0, hbb⟩ : ∃ b : ℝ, 0 ≤ b ∧ b * b = y1 ^ 2 + y2 ^ 2 + y3 ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.mul_self_sqrt (by positivity)⟩
  have hapx : px ≤ a := by nlinarith
  have haqx : a ≤ qx := by nlinarith
  have hbpy : py ≤ b := by nlinarith
  have hbqy : b ≤ qy := by nlinarith
  -- Cauchy–Schwarz: x·y ≥ -ab
  have hcs : (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤ (a * b) ^ 2 := by
    have : (a * b) ^ 2 = (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
      rw [mul_pow, sq, sq, haa, hbb]
    rw [this]
    nlinarith [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x1 * y3 - x3 * y1), sq_nonneg (x2 * y3 - x3 * y2)]
  have hdot := (abs_le_of_sq_le_sq' hcs (mul_nonneg ha0 hb0)).1
  have hsum : (x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2 =
      (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) + 2 / η * (x1 * y1 + x2 * y2 + x3 * y3) +
        (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) / η ^ 2 := by
    field_simp; ring
  have hge : (a - b / η) ^ 2 ≤ (x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2 := by
    rw [hsum, ← haa, ← hbb]
    have h2 : -(2 / η * (a * b)) ≤ 2 / η * (x1 * y1 + x2 * y2 + x3 * y3) := by
      have := mul_le_mul_of_nonneg_left hdot (by positivity : (0:ℝ) ≤ 2 / η)
      linarith
    have : (a - b / η) ^ 2 = a * a - 2 / η * (a * b) + b * b / η ^ 2 := by field_simp; ring
    rw [this]; linarith
  have habs : m ≤ |a - b / η| := by
    rcases hm with h | h
    · have : py / η ≤ b / η := div_le_div_of_nonneg_right hbpy hη.le
      have : m ≤ b / η - a := by linarith
      rw [abs_sub_comm]; exact this.trans (le_abs_self _)
    · have : b / η ≤ qy / η := div_le_div_of_nonneg_right hbqy hη.le
      have : m ≤ a - b / η := by linarith
      exact this.trans (le_abs_self _)
  calc m ^ 2 ≤ |a - b / η| ^ 2 := pow_le_pow_left₀ hm0 habs 2
    _ = (a - b / η) ^ 2 := sq_abs _
    _ ≤ _ := hge

/-- A squared norm within `δ ≤ 1` of one lies between `(1-δ)²` and `(1+δ)²`. -/
theorem norm_sq_bounds {P δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hP : |P - 1| ≤ δ) :
    (1 - δ) ^ 2 ≤ P ∧ P ≤ (1 + δ) ^ 2 := by
  have := abs_le.mp hP
  constructor <;> nlinarith

/-- Entering side (`η = 2/3`): float unit vectors with squared norms within `10⁻⁶` of one give
`|hraw|² ≥ (499/1000)²`. -/
theorem m_entering {x1 x2 x3 y1 y2 y3 : ℝ}
    (hx : |x1 ^ 2 + x2 ^ 2 + x3 ^ 2 - 1| ≤ 1 / 1000000)
    (hy : |y1 ^ 2 + y2 ^ 2 + y3 ^ 2 - 1| ≤ 1 / 1000000) :
    (499 / 1000 : ℝ) ^ 2 ≤ (x1 + y1 / (2 / 3)) ^ 2 + (x2 + y2 / (2 / 3)) ^ 2 + (x3 + y3 / (2 / 3)) ^ 2 := by
  have hx' := norm_sq_bounds (by norm_num) (by norm_num) hx
  have hy' := norm_sq_bounds (by norm_num) (by norm_num) hy
  exact hraw_sq_lower (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hx'.1 hx'.2 hy'.1 hy'.2 (Or.inl (by norm_num))

/-- Exiting side (`η = 3/2`): `|hraw|² ≥ (33/100)²`. -/
theorem m_exiting {x1 x2 x3 y1 y2 y3 : ℝ}
    (hx : |x1 ^ 2 + x2 ^ 2 + x3 ^ 2 - 1| ≤ 1 / 1000000)
    (hy : |y1 ^ 2 + y2 ^ 2 + y3 ^ 2 - 1| ≤ 1 / 1000000) :
    (33 / 100 : ℝ) ^ 2 ≤ (x1 + y1 / (3 / 2)) ^ 2 + (x2 + y2 / (3 / 2)) ^ 2 + (x3 + y3 / (3 / 2)) ^ 2 := by
  have hx' := norm_sq_bounds (by norm_num) (by norm_num) hx
  have hy' := norm_sq_bounds (by norm_num) (by norm_num) hy
  exact hraw_sq_lower (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hx'.1 hx'.2 hy'.1 hy'.2 (Or.inr (by norm_num))

end MtlxSpec.LobeError
