import MtlxSpec.Extension.LightBsdfBinary32
import MtlxSpec.Binary32Error

/-! EXT-SUPPORT: EXT-003 — rounding-error propagation for the LightBSDF bounds. -/
namespace MtlxSpec.LightBsdf
open MtlxSpec.Binary32
set_option maxHeartbeats 4000000

/-- Binary32 unit roundoff. -/
def u32q : ℚ := pow2 (-24)

/-- Subnormal absolute rounding reserve. -/
def eta32q : ℚ := pow2 (-150)

theorem u32q_nonneg : 0 ≤ u32q := by unfold u32q pow2; positivity

theorem eta32q_nonneg : 0 ≤ eta32q := by unfold eta32q pow2; positivity

theorem u32q_le : u32q ≤ 1/1000 := by unfold u32q pow2; norm_num

theorem eta32q_le : eta32q ≤ 1/1000 := by unfold eta32q pow2; norm_num

theorem eta32q_le_u32q : eta32q ≤ u32q := by unfold eta32q u32q pow2; norm_num

/-- Any value bounded by `1000` is far below the overflow threshold. -/
theorem lt_maxMag {x : ℚ} (hx : |x| ≤ 1000) : |x| < magnitudeRat maxFinite + pow2 103 := by
  have h : (1000 : ℚ) < magnitudeRat maxFinite + pow2 103 := by
    rw [maxFinite_value]; norm_num [pow2]
  linarith


/-- One nearest-even rounding of a finite rational. -/
theorem round32_error (q : ℚ) (hq : |q| < magnitudeRat maxFinite + pow2 103) :
    |round32 q - q| ≤ u32q * |q| + eta32q :=
  roundRat_global_error q hq

/-- A rounded value is bounded by its exact value up to unit roundoff. -/
theorem round32_abs_le (q : ℚ) (hq : |q| < magnitudeRat maxFinite + pow2 103) :
    |round32 q| ≤ (1 + u32q) * |q| + eta32q := by
  have h := round32_error q hq
  have h2 := abs_sub_abs_le_abs_sub (round32 q) q
  linarith

/-- Rounding a nonnegative value keeps it nonnegative. -/
theorem round32_nonneg {q : ℚ} (hq : 0 ≤ q) (hq' : q ≤ 1000) : 0 ≤ round32 q := by
  rcases hq.eq_or_lt with h | h
  · subst h
    rw [round32, roundRat_value_zero]
  · have hqfin : q < magnitudeRat maxFinite + pow2 103 := by
      rw [← abs_of_nonneg hq]
      exact lt_maxMag (by rwa [abs_of_nonneg hq])
    rw [round32, roundRat_value_positive q h hqfin]
    exact magnitudeRat_nonneg _

/-- Error of a rounded product from approximate operands. -/
theorem round32_mul_error (x x' y y' ex ey Mx My : ℚ)
    (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey)
    (hx' : |x'| ≤ Mx) (hy' : |y'| ≤ My)
    (hfin : |x' * y'| < magnitudeRat maxFinite + pow2 103) :
    |round32 (x' * y') - x * y| ≤
      u32q * (Mx * My) + eta32q + (My * ex + (Mx + ex) * ey) := by
  have hMx : 0 ≤ Mx := le_trans (abs_nonneg _) hx'
  have hMy : 0 ≤ My := le_trans (abs_nonneg _) hy'
  have hex : 0 ≤ ex := le_trans (abs_nonneg _) hx
  have hey : 0 ≤ ey := le_trans (abs_nonneg _) hy
  have h1 := round32_error (x' * y') hfin
  have hxy : |x' * y' - x * y| ≤ My * ex + (Mx + ex) * ey := by
    have hxabs : |x| ≤ Mx + ex := by
      have h := abs_sub_abs_le_abs_sub x x'
      rw [abs_sub_comm x x'] at h
      linarith
    have hsplit : x' * y' - x * y = (x' - x) * y' + x * (y' - y) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1' : |(x' - x) * y'| ≤ ex * My := by
      rw [abs_mul]
      exact mul_le_mul hx hy' (abs_nonneg _) hex
    have h2' : |x * (y' - y)| ≤ (Mx + ex) * ey := by
      rw [abs_mul]
      exact mul_le_mul hxabs hy (abs_nonneg _) (by linarith)
    linarith
  have hprod : |x' * y'| ≤ Mx * My := by
    rw [abs_mul]
    exact mul_le_mul hx' hy' (abs_nonneg _) hMx
  have hu := mul_le_mul_of_nonneg_left hprod u32q_nonneg
  calc |round32 (x' * y') - x * y|
      = |(round32 (x' * y') - x' * y') + (x' * y' - x * y)| := by ring_nf
    _ ≤ |round32 (x' * y') - x' * y'| + |x' * y' - x * y| := abs_add_le _ _
    _ ≤ u32q * |x' * y'| + eta32q + (My * ex + (Mx + ex) * ey) := by linarith
    _ ≤ u32q * (Mx * My) + eta32q + (My * ex + (Mx + ex) * ey) := by linarith

/-- Error of a rounded quotient from approximate operands. -/
theorem round32_div_error (x x' y y' ex ey Mx my : ℚ)
    (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey)
    (hx' : |x'| ≤ Mx) (hy' : my ≤ |y'|) (hy0 : my ≤ |y|) (hmy : 0 < my)
    (hfin : |x' / y'| < magnitudeRat maxFinite + pow2 103) :
    |round32 (x' / y') - x / y| ≤
      u32q * (Mx / my) + eta32q + (ex / my + (Mx + ex) * ey / (my * my)) := by
  have hMx : 0 ≤ Mx := le_trans (abs_nonneg _) hx'
  have hex : 0 ≤ ex := le_trans (abs_nonneg _) hx
  have hey : 0 ≤ ey := le_trans (abs_nonneg _) hy
  have h1 := round32_error (x' / y') hfin
  have hxabs : |x| ≤ Mx + ex := by
    have h := abs_sub_abs_le_abs_sub x x'
    rw [abs_sub_comm x x'] at h
    linarith
  have hy'0 : y' ≠ 0 := by
    intro h; rw [h, abs_zero] at hy'; linarith
  have hyne : y ≠ 0 := by
    intro h; rw [h, abs_zero] at hy0; linarith
  have hxy : |x' / y' - x / y| ≤ ex / my + (Mx + ex) * ey / (my * my) := by
    have hsplit : x' / y' - x / y = (x' - x) / y' + x * (1 / y' - 1 / y) := by
      field_simp; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1' : |(x' - x) / y'| ≤ ex / my := by
      rw [abs_div]
      exact div_le_div₀ hex hx hmy hy'
    have h2' : |x * (1 / y' - 1 / y)| ≤ (Mx + ex) * ey / (my * my) := by
      have hinv : |1 / y' - 1 / y| ≤ ey / (my * my) := by
        have e : 1 / y' - 1 / y = (y - y') / (y' * y) := by field_simp
        rw [e, abs_div, abs_mul]
        have hden : my * my ≤ |y'| * |y| := mul_le_mul hy' hy0 hmy.le (abs_nonneg _)
        have hden0 : 0 < |y'| * |y| := lt_of_lt_of_le (mul_pos hmy hmy) hden
        have herr : |y - y'| ≤ ey := by rwa [abs_sub_comm] at hy
        exact div_le_div₀ hey herr (mul_pos hmy hmy) hden
      rw [abs_mul, mul_div_assoc]
      exact mul_le_mul hxabs hinv (abs_nonneg _) (by linarith)
    linarith
  have hquot : |x' / y'| ≤ Mx / my := by
    rw [abs_div]
    exact div_le_div₀ hMx hx' hmy hy'
  have hu := mul_le_mul_of_nonneg_left hquot u32q_nonneg
  calc |round32 (x' / y') - x / y|
      = |(round32 (x' / y') - x' / y') + (x' / y' - x / y)| := by ring_nf
    _ ≤ |round32 (x' / y') - x' / y'| + |x' / y' - x / y| := abs_add_le _ _
    _ ≤ u32q * |x' / y'| + eta32q + (ex / my + (Mx + ex) * ey / (my * my)) := by linarith
    _ ≤ u32q * (Mx / my) + eta32q + (ex / my + (Mx + ex) * ey / (my * my)) := by linarith

/-- Error of a rounded sum from approximate operands. -/
theorem round32_add_error (x x' y y' ex ey : ℚ)
    (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey)
    (hfin : |x' + y'| < magnitudeRat maxFinite + pow2 103) :
    |round32 (x' + y') - (x + y)| ≤ u32q * (|x'| + |y'|) + eta32q + (ex + ey) := by
  have h1 := round32_error (x' + y') hfin
  have h2 : |x' + y' - (x + y)| ≤ ex + ey := by
    have hsplit : x' + y' - (x + y) = (x' - x) + (y' - y) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have h3 : |x' + y'| ≤ |x'| + |y'| := abs_add_le _ _
  have hu := mul_le_mul_of_nonneg_left h3 u32q_nonneg
  calc |round32 (x' + y') - (x + y)|
      = |(round32 (x' + y') - (x' + y')) + (x' + y' - (x + y))| := by ring_nf
    _ ≤ |round32 (x' + y') - (x' + y')| + |x' + y' - (x + y)| := abs_add_le _ _
    _ ≤ u32q * |x' + y'| + eta32q + (ex + ey) := by linarith
    _ ≤ u32q * (|x'| + |y'|) + eta32q + (ex + ey) := by linarith

/-- Error of a rounded difference from approximate operands. -/
theorem round32_sub_error (x x' y y' ex ey : ℚ)
    (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey)
    (hfin : |x' - y'| < magnitudeRat maxFinite + pow2 103) :
    |round32 (x' - y') - (x - y)| ≤ u32q * (|x'| + |y'|) + eta32q + (ex + ey) := by
  have h1 := round32_error (x' - y') hfin
  have h2 : |x' - y' - (x - y)| ≤ ex + ey := by
    have hsplit : x' - y' - (x - y) = (x' - x) - (y' - y) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  have h3 : |x' - y'| ≤ |x'| + |y'| := by
    simpa [sub_eq_add_neg] using abs_add_le x' (-y')
  have hu := mul_le_mul_of_nonneg_left h3 u32q_nonneg
  calc |round32 (x' - y') - (x - y)|
      = |(round32 (x' - y') - (x' - y')) + (x' - y' - (x - y))| := by ring_nf
    _ ≤ |round32 (x' - y') - (x' - y')| + |x' - y' - (x - y)| := abs_add_le _ _
    _ ≤ u32q * |x' - y'| + eta32q + (ex + ey) := by linarith
    _ ≤ u32q * (|x'| + |y'|) + eta32q + (ex + ey) := by linarith

/-- `max 0` is 1-Lipschitz. -/
theorem max0_lipschitz (a b : ℚ) : |max 0 a - max 0 b| ≤ |a - b| := by
  simpa only [max_comm] using abs_max_sub_max_le_abs a b (0 : ℚ)

/-- The map `t ↦ t²/(t+c)` is 1-Lipschitz on `t ≥ 0`. -/
theorem sq_div_lipschitz {t t' c : ℚ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hc : 0 < c) :
    |t' ^ 2 / (t' + c) - t ^ 2 / (t + c)| ≤ |t' - t| := by
  have hd' : 0 < t' + c := by linarith
  have hd : 0 < t + c := by linarith
  have hkey : t' ^ 2 / (t' + c) - t ^ 2 / (t + c) =
      (t' - t) * (t' * t + c * (t' + t)) / ((t' + c) * (t + c)) := by
    field_simp; ring
  rw [hkey, abs_div, abs_mul]
  have hnum : |t' * t + c * (t' + t)| ≤ |(t' + c) * (t + c)| := by
    have h0 : 0 ≤ t' * t + c * (t' + t) := by
      nlinarith [mul_nonneg ht' ht, mul_nonneg hc.le (add_nonneg ht' ht)]
    have h1 : 0 ≤ (t' + c) * (t + c) := by positivity
    rw [abs_of_nonneg h0, abs_of_nonneg h1]
    nlinarith [mul_nonneg ht' ht, mul_nonneg hc.le ht', mul_nonneg hc.le ht, sq_nonneg c]
  have hden : 0 < |(t' + c) * (t + c)| := by positivity
  calc |t' - t| * |t' * t + c * (t' + t)| / |(t' + c) * (t + c)|
      ≤ |t' - t| * |(t' + c) * (t + c)| / |(t' + c) * (t + c)| := by
        gcongr
    _ = |t' - t| := by field_simp

/-- The map `μ ↦ μ/(μ+a)` is `1/a`-Lipschitz on `μ ≥ 0`. -/
theorem div_add_lipschitz {μ μ' a : ℚ} (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ') (ha : 0 < a) :
    |μ' / (μ' + a) - μ / (μ + a)| ≤ |μ' - μ| / a := by
  have hd' : 0 < μ' + a := by linarith
  have hd : 0 < μ + a := by linarith
  have hkey : μ' / (μ' + a) - μ / (μ + a) = (μ' - μ) * a / ((μ' + a) * (μ + a)) := by
    field_simp; ring
  rw [hkey, abs_div, abs_mul, abs_of_pos ha]
  have hden : 0 < |(μ' + a) * (μ + a)| := by positivity
  rw [abs_of_pos (by positivity : (0:ℚ) < (μ' + a) * (μ + a))]
  rw [div_le_iff₀ (by positivity : (0:ℚ) < (μ' + a) * (μ + a))]
  have hD : a * a ≤ (μ' + a) * (μ + a) := by
    nlinarith [mul_nonneg hμ' hμ, mul_nonneg ha.le hμ', mul_nonneg ha.le hμ]
  have h1 : |μ' - μ| * a ≤ |μ' - μ| / a * ((μ' + a) * (μ + a)) := by
    have h2 : |μ' - μ| / a * (a * a) ≤ |μ' - μ| / a * ((μ' + a) * (μ + a)) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    rwa [show |μ' - μ| / a * (a * a) = |μ' - μ| * a by field_simp] at h2
  exact h1

/-- `t = max 0 (α - 0.28)` from rounded operands. -/
theorem aRaw32_t_error (α : ℚ) (hα0 : 1/64 ≤ α) (hα1 : α ≤ 1) :
    |max 0 (round32 (α - round32 (7/25))) - max 0 (α - 7/25)| ≤
      (2 + 7/25) * u32q + 2 * eta32q := by
  have hα0' : 0 ≤ α := by linarith
  have hαabs : |α| ≤ 1 := by rw [abs_of_nonneg hα0']; exact hα1
  have h7 : |round32 (7/25) - 7/25| ≤ 7/25 * u32q + eta32q := by
    have h := round32_error (7/25) (lt_maxMag (x := (7/25 : ℚ)) (by norm_num))
    rw [abs_of_pos (by norm_num : (0:ℚ) < 7/25)] at h
    linarith [u32q_nonneg]
  have h7abs : |round32 (7/25)| ≤ 1 := by
    have h := abs_add_le (round32 (7/25) - 7/25) (7/25)
    have h' : |round32 (7/25)| ≤ |round32 (7/25) - 7/25| + 7/25 := by
      have h2 : round32 (7/25) - 7/25 + 7/25 = round32 (7/25) := by ring
      rw [h2, show |(7/25:ℚ)| = 7/25 from abs_of_pos (by norm_num)] at h
      exact h
    linarith [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
  have htri : |α - round32 (7/25)| ≤ |α| + |round32 (7/25)| := by
    simpa [sub_eq_add_neg] using abs_add_le α (-round32 (7/25))
  have hfin : |α - round32 (7/25)| < magnitudeRat maxFinite + pow2 103 :=
    lt_maxMag (by linarith [abs_le.mp hαabs, abs_le.mp h7abs, htri])
  have hd := round32_sub_error α α (7/25) (round32 (7/25)) 0 (7/25 * u32q + eta32q)
    (by simp) h7 hfin
  have habs : |α| + |round32 (7/25)| ≤ 2 := by linarith [abs_le.mp hαabs, abs_le.mp h7abs]
  have hd' : |round32 (α - round32 (7/25)) - (α - 7/25)| ≤
      (2 + 7/25) * u32q + 2 * eta32q := by
    have h := hd
    rw [zero_add] at h
    nlinarith [h, habs, u32q_nonneg, eta32q_nonneg]
  have := max0_lipschitz (round32 (α - round32 (7/25))) (α - 7/25)
  linarith

/-- `view = μ/(μ + 0.62)` from rounded operands. -/
theorem aRaw32_view_error (μ : ℚ) (hμ0 : 1/64 ≤ μ) (hμ1 : μ ≤ 1) :
    |round32 (μ / round32 (μ + round32 (31/50))) - μ / (μ + 31/50)| ≤
      (5/3) * u32q + eta32q + (25/9) * ((2 + 31/50) * u32q + 2 * eta32q) := by
  have hμ0' : 0 ≤ μ := by linarith
  have hμabs : |μ| ≤ 1 := by rw [abs_of_nonneg hμ0']; exact hμ1
  have h31 : |round32 (31/50) - 31/50| ≤ 31/50 * u32q + eta32q := by
    have h := round32_error (31/50) (lt_maxMag (x := (31/50 : ℚ)) (by norm_num))
    rw [abs_of_pos (by norm_num : (0:ℚ) < 31/50)] at h
    linarith [u32q_nonneg]
  have h31abs : |round32 (31/50)| ≤ 1 := by
    have h := abs_add_le (round32 (31/50) - 31/50) (31/50)
    have h' : |round32 (31/50)| ≤ |round32 (31/50) - 31/50| + 31/50 := by
      have h2 : round32 (31/50) - 31/50 + 31/50 = round32 (31/50) := by ring
      rw [h2, show |(31/50:ℚ)| = 31/50 from abs_of_pos (by norm_num)] at h
      exact h
    linarith [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
  have htri : |μ + round32 (31/50)| ≤ |μ| + |round32 (31/50)| := abs_add_le _ _
  have hfin1 : |μ + round32 (31/50)| < magnitudeRat maxFinite + pow2 103 :=
    lt_maxMag (by linarith [abs_le.mp hμabs, abs_le.mp h31abs, htri])
  have hs := round32_add_error μ μ (31/50) (round32 (31/50)) 0 (31/50 * u32q + eta32q)
    (by simp) h31 hfin1
  have habs1 : |μ| + |round32 (31/50)| ≤ 2 := by linarith [abs_le.mp hμabs, abs_le.mp h31abs]
  have hs' : |round32 (μ + round32 (31/50)) - (μ + 31/50)| ≤
      (2 + 31/50) * u32q + 2 * eta32q := by
    have h := hs
    rw [zero_add] at h
    nlinarith [h, habs1, u32q_nonneg, eta32q_nonneg]
  have hes : (2 + 31/50) * u32q + 2 * eta32q ≤ 1/100 := by
    nlinarith [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
  have hs_ge : (3/5 : ℚ) ≤ round32 (μ + round32 (31/50)) := by
    have := abs_le.mp hs'
    linarith
  have hspos : (0:ℚ) < round32 (μ + round32 (31/50)) := by linarith
  have hs3 : (3/5 : ℚ) ≤ |round32 (μ + round32 (31/50))| := by
    rw [abs_of_pos hspos]; exact hs_ge
  have hsE3 : (3/5 : ℚ) ≤ |μ + 31/50| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hfin2 : |μ / round32 (μ + round32 (31/50))| < magnitudeRat maxFinite + pow2 103 := by
    apply lt_maxMag
    rw [abs_div, abs_of_pos hspos, div_le_iff₀ hspos]
    nlinarith [abs_le.mp hμabs, hs_ge]
  have hv := round32_div_error μ μ (μ + 31/50) (round32 (μ + round32 (31/50))) 0
    ((2 + 31/50) * u32q + 2 * eta32q) 1 (3/5) (by simp) hs' hμabs hs3 hsE3 (by norm_num) hfin2
  calc |round32 (μ / round32 (μ + round32 (31/50))) - μ / (μ + 31/50)|
      ≤ u32q * (1 / (3/5)) + eta32q +
          (0 / (3/5) + (1 + 0) * ((2 + 31/50) * u32q + 2 * eta32q) / ((3/5) * (3/5))) := hv
    _ = (5/3) * u32q + eta32q + (25/9) * ((2 + 31/50) * u32q + 2 * eta32q) := by ring

/-- `rough = t²/(t + 0.075)` from rounded operands, decomposed so that the
denominator error is not amplified by the generic quotient bound. -/
theorem aRaw32_rough_error (t t' et : ℚ) (ht : 0 ≤ t) (ht' : 0 ≤ t') (ht1 : t ≤ 1)
    (ht'1 : t' ≤ 1) (het : |t' - t| ≤ et) :
    |round32 (round32 (t' * t') / round32 (t' + round32 (3/40))) - t ^ 2 / (t + 3/40)| ≤
      (u32q + eta32q) +
        (16 * (u32q * t' ^ 2 + eta32q) + ((2 + 3/40) * u32q + 2 * eta32q)) + et := by
  have htabs : |t'| ≤ 1 := by rw [abs_of_nonneg ht']; exact ht'1
  have h3 : |round32 (3/40) - 3/40| ≤ 3/40 * u32q + eta32q := by
    have h := round32_error (3/40) (lt_maxMag (x := (3/40 : ℚ)) (by norm_num))
    rw [abs_of_pos (by norm_num : (0:ℚ) < 3/40)] at h
    linarith [u32q_nonneg]
  have h3abs : |round32 (3/40)| ≤ 1 := by
    have h := abs_add_le (round32 (3/40) - 3/40) (3/40)
    have h' : |round32 (3/40)| ≤ |round32 (3/40) - 3/40| + 3/40 := by
      have h2 : round32 (3/40) - 3/40 + 3/40 = round32 (3/40) := by ring
      rw [h2, show |(3/40:ℚ)| = 3/40 from abs_of_pos (by norm_num)] at h
      exact h
    linarith [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
  -- squared numerator
  have hfinp : |t' * t'| < magnitudeRat maxFinite + pow2 103 :=
    lt_maxMag (by rw [abs_mul]; nlinarith only [htabs, abs_nonneg t'])
  have hp := round32_mul_error t' t' t' t' 0 0 t' t'
    (by simp) (by simp) (by rw [abs_of_nonneg ht']) (by rw [abs_of_nonneg ht']) hfinp
  have hp' : |round32 (t' * t') - t' ^ 2| ≤ u32q * t' ^ 2 + eta32q := by
    have h := hp
    have h' : u32q * (t' * t') + eta32q + (t' * 0 + (t' + 0) * 0) =
        u32q * t' ^ 2 + eta32q := by ring
    rw [h'] at h
    calc |round32 (t' * t') - t' ^ 2| = |round32 (t' * t') - t' * t'| := by rw [pow_two]
      _ ≤ u32q * t' ^ 2 + eta32q := h
  -- denominator
  have hfinq : |t' + round32 (3/40)| < magnitudeRat maxFinite + pow2 103 :=
    lt_maxMag (by linarith [abs_le.mp htabs, abs_le.mp h3abs, abs_add_le t' (round32 (3/40))])
  have hq := round32_add_error t' t' (3/40) (round32 (3/40)) 0 (3/40 * u32q + eta32q)
    (by simp) h3 hfinq
  have hq' : |round32 (t' + round32 (3/40)) - (t' + 3/40)| ≤ (2 + 3/40) * u32q + 2 * eta32q := by
    have h := hq
    rw [zero_add] at h
    have h3b : |round32 (3/40)| ≤ 1 := h3abs
    nlinarith only [h, htabs, h3b, u32q_nonneg, eta32q_nonneg]
  have hes : (2 + 3/40) * u32q + 2 * eta32q ≤ 1/100 := by
    linarith only [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
  set q' := round32 (t' + round32 (3/40)) with hq'def
  set qa := t' + 3/40 with hqadef
  have hqraw : |q' - qa| ≤ (2 + 3/40) * u32q + 2 * eta32q := by
    rw [hq'def, hqadef]; exact hq'
  have hq'ge : (1/16 : ℚ) ≤ q' := by
    have := abs_le.mp hqraw
    linarith
  have hqpos : (0:ℚ) < q' := by linarith
  have hqapos : (0:ℚ) < qa := by rw [hqadef]; linarith
  have htq : t' ≤ q' := by
    have := abs_le.mp hqraw
    linarith
  have htqa : t' ≤ qa := by rw [hqadef]; linarith
  have hq2 : t' ^ 2 ≤ q' * qa := by
    have h := mul_le_mul htq htqa ht' hqpos.le
    rwa [pow_two]
  -- the exact quotient of approximate values
  have hfrac : |round32 (t' * t') / q' - t' ^ 2 / qa| ≤
      16 * (u32q * t' ^ 2 + eta32q) + ((2 + 3/40) * u32q + 2 * eta32q) := by
    have hkey : round32 (t' * t') / q' - t' ^ 2 / qa =
        ((round32 (t' * t') - t' ^ 2) * qa + t' ^ 2 * (qa - q')) / (q' * qa) := by
      field_simp
      ring
    rw [hkey, abs_div, abs_of_pos (mul_pos hqpos hqapos)]
    rw [div_le_iff₀ (mul_pos hqpos hqapos)]
    have hnum : |(round32 (t' * t') - t' ^ 2) * qa + t' ^ 2 * (qa - q')| ≤
        (u32q * t' ^ 2 + eta32q) * qa + t' ^ 2 * ((2 + 3/40) * u32q + 2 * eta32q) := by
      have h1 : |(round32 (t' * t') - t' ^ 2) * qa| ≤ (u32q * t' ^ 2 + eta32q) * qa := by
        rw [abs_mul, abs_of_pos hqapos]
        exact mul_le_mul_of_nonneg_right hp' hqapos.le
      have h2 : |t' ^ 2 * (qa - q')| ≤ t' ^ 2 * ((2 + 3/40) * u32q + 2 * eta32q) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg t')]
        exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hqraw) (sq_nonneg t')
      linarith [abs_add_le ((round32 (t' * t') - t' ^ 2) * qa) (t' ^ 2 * (qa - q'))]
    have hmain : (u32q * t' ^ 2 + eta32q) * qa + t' ^ 2 * ((2 + 3/40) * u32q + 2 * eta32q) ≤
        (16 * (u32q * t' ^ 2 + eta32q) + ((2 + 3/40) * u32q + 2 * eta32q)) * (q' * qa) := by
      have hqa : 0 ≤ qa := hqapos.le
      have hq0 : 0 ≤ q' := hqpos.le
      have hu0 : 0 ≤ u32q * t' ^ 2 + eta32q := by
        have := mul_nonneg u32q_nonneg (sq_nonneg t'); linarith [eta32q_nonneg]
      have he0 : 0 ≤ (2 + 3/40) * u32q + 2 * eta32q := by
        linarith only [u32q_nonneg, eta32q_nonneg]
      have h1 : (u32q * t' ^ 2 + eta32q) * qa ≤ (u32q * t' ^ 2 + eta32q) * (16 * (q' * qa)) := by
        apply mul_le_mul_of_nonneg_left _ hu0
        nlinarith only [hq'ge, hqa]
      have h2 : t' ^ 2 * ((2 + 3/40) * u32q + 2 * eta32q) ≤
          ((2 + 3/40) * u32q + 2 * eta32q) * (q' * qa) := by
        rw [mul_comm (t' ^ 2)]
        exact mul_le_mul_of_nonneg_left hq2 he0
      linarith only [h1, h2]
    linarith [hnum, hmain]
  -- rounding of the quotient stays below one
  set p' := round32 (t' * t') with hp'def
  set r' := round32 (p' / q') with hr'def
  have hp'le : p' ≤ t' ^ 2 + (u32q * t' ^ 2 + eta32q) := by
    have := abs_le.mp hp'
    linarith
  have hep1 : u32q * t' ^ 2 + eta32q ≤ 1/100 := by
    nlinarith [u32q_le, eta32q_le, sq_nonneg t', ht'.trans ht'1, u32q_nonneg, eta32q_nonneg,
      mul_nonneg u32q_nonneg (sq_nonneg t')]
  have ht2 : t' ^ 2 ≤ t' := by nlinarith
  have hqlo : t' + 3/40 - ((2 + 3/40) * u32q + 2 * eta32q) ≤ q' := by
    have := (abs_le.mp hqraw).1
    linarith [hqadef]
  have hratio : p' / q' ≤ 1 := by
    rw [div_le_one hqpos]
    nlinarith [hp'le, ht2, hep1, hqlo]
  have hp2 : |p'| ≤ 2 := by
    have h := abs_sub_abs_le_abs_sub p' (t' ^ 2)
    have h2 : |t' ^ 2| = t' ^ 2 := abs_of_nonneg (sq_nonneg _)
    linarith [hp', h2, ht'1, hep1, sq_nonneg t']
  have hround : |r' - p' / q'| ≤ u32q + eta32q := by
    have hfin : |p' / q'| < magnitudeRat maxFinite + pow2 103 := by
      apply lt_maxMag (x := p' / q')
      rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
      nlinarith [hp2, hq'ge]
    have h := round32_error (p' / q') hfin
    rw [← hr'def] at h
    have h1 : |p' / q'| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (round32_nonneg (by positivity) (by nlinarith [ht'1])) hqpos.le)]
      exact hratio
    nlinarith [h, h1, u32q_nonneg]
  -- Lipschitz between exact quotients
  have hlip : |t' ^ 2 / qa - t ^ 2 / (t + 3/40)| ≤ et := by
    have h := sq_div_lipschitz ht ht' (by norm_num : (0:ℚ) < 3/40)
    rw [← hqadef] at h
    exact h.trans het
  calc |r' - t ^ 2 / (t + 3/40)|
      = |(r' - p' / q') + (p' / q' - t' ^ 2 / qa) + (t' ^ 2 / qa - t ^ 2 / (t + 3/40))| := by ring_nf
    _ ≤ |r' - p' / q'| + |p' / q' - t' ^ 2 / qa| + |t' ^ 2 / qa - t ^ 2 / (t + 3/40)| := by
        have h1 := abs_add_le (r' - p' / q') (p' / q' - t' ^ 2 / qa)
        have h2 := abs_add_le ((r' - p' / q') + (p' / q' - t' ^ 2 / qa))
          (t' ^ 2 / qa - t ^ 2 / (t + 3/40))
        linarith
    _ ≤ (u32q + eta32q) + (16 * (u32q * t' ^ 2 + eta32q) + ((2 + 3/40) * u32q + 2 * eta32q)) + et := by
        linarith [hround, hfrac, hlip]

/-- The binary32 evaluation of `A_up` is within `2⁻¹⁵` of the exact formula on the
supported domain `α, μ ∈ [1/64, 1]`. -/
theorem aRaw32_error (α μ : ℚ) (hα0 : 1/64 ≤ α) (hα1 : α ≤ 1)
    (hμ0 : 1/64 ≤ μ) (hμ1 : μ ≤ 1) :
    |aRaw32 α μ - aUpperQ μ α| ≤ 1/32768 := by
  unfold aRaw32 aUpperQ
  dsimp only
  set t' := max 0 (round32 (α - round32 (7/25))) with ht'def
  set tE := max 0 (α - 7/25) with htEdef
  set v' := round32 (μ / round32 (μ + round32 (31/50))) with hv'def
  set vE := μ / (μ + 31/50) with hvEdef
  set r' := round32 (round32 (t' * t') / round32 (t' + round32 (3/40))) with hr'def
  set rE := tE ^ 2 / (tE + 3/40) with hrEdef
  set m2 := round32 (round32 (113/100) * v') with hm2def
  set m3 := round32 (m2 * r') with hm3def
  -- the three stage bounds
  have ht : |t' - tE| ≤ (2 + 7/25) * u32q + 2 * eta32q := by
    rw [ht'def, htEdef]
    exact aRaw32_t_error α hα0 hα1
  have hv : |v' - vE| ≤ (5/3) * u32q + eta32q + (25/9) * ((2 + 31/50) * u32q + 2 * eta32q) := by
    rw [hv'def, hvEdef]
    exact aRaw32_view_error μ hμ0 hμ1
  have het : |t' - tE| ≤ (2 + 7/25) * u32q + 2 * eta32q := ht
  have het1 : (2 + 7/25) * u32q + 2 * eta32q ≤ 1/100 := by
    linarith only [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
  have ht0 : 0 ≤ t' := by rw [ht'def]; exact le_max_left _ _
  have htE0 : 0 ≤ tE := by rw [htEdef]; exact le_max_left _ _
  have htE1 : tE ≤ 18/25 := by
    rw [htEdef]
    apply max_le (by norm_num)
    linarith
  have ht1 : t' ≤ 1 := by
    have := abs_le.mp ht
    linarith [htE1, het1]
  have ht'1 : t' ≤ 1 := ht1
  -- rough
  have hr0 := aRaw32_rough_error tE t' ((2 + 7/25) * u32q + 2 * eta32q)
    htE0 ht0 (le_trans htE1 (by norm_num)) ht'1 het
  have ht'2 : t' ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
  have hr : |r' - rE| ≤ 20 * u32q + 20 * eta32q + ((2 + 7/25) * u32q + 2 * eta32q) := by
    rw [hr'def, hrEdef]
    refine hr0.trans ?_
    linarith only [u32q_nonneg, eta32q_nonneg, mul_nonneg u32q_nonneg (sub_nonneg.mpr ht'2)]
  -- 113/100 literal
  have h113 : |round32 (113/100) - 113/100| ≤ 113/100 * u32q + eta32q := by
    have h := round32_error (113/100) (lt_maxMag (x := (113/100 : ℚ)) (by norm_num))
    rw [abs_of_pos (by norm_num : (0:ℚ) < 113/100)] at h
    linarith [u32q_nonneg]
  have h113abs : |round32 (113/100)| ≤ 2 := by
    have h := abs_add_le (round32 (113/100) - 113/100) (113/100)
    have h' : |round32 (113/100)| ≤ |round32 (113/100) - 113/100| + 113/100 := by
      have h2 : round32 (113/100) - 113/100 + 113/100 = round32 (113/100) := by ring
      rw [h2, show |(113/100:ℚ)| = 113/100 from abs_of_pos (by norm_num)] at h
      exact h
    linarith [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
  have hv2 : |v'| ≤ 2 := by
    have h1 : |vE| ≤ 1 := by
      rw [hvEdef, abs_of_nonneg (by positivity), div_le_one (by linarith)]
      linarith
    have h2 : (5/3) * u32q + eta32q + (25/9) * ((2 + 31/50) * u32q + 2 * eta32q) ≤ 1 := by
      linarith only [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
    linarith [abs_sub_abs_le_abs_sub v' vE, hv, h1, h2]
  -- m2
  have hfin2 : |round32 (113/100) * v'| < magnitudeRat maxFinite + pow2 103 :=
    lt_maxMag (by
      rw [abs_mul]
      calc |round32 (113/100)| * |v'| ≤ 2 * 2 := mul_le_mul h113abs hv2 (abs_nonneg _) (by norm_num)
        _ ≤ 1000 := by norm_num)
  have hm2 := round32_mul_error (113/100) (round32 (113/100)) vE v'
    (113/100 * u32q + eta32q) ((5/3) * u32q + eta32q + (25/9) * ((2 + 31/50) * u32q + 2 * eta32q))
    2 2 h113 hv h113abs hv2 hfin2
  have hm2' : |m2 - 113/100 * vE| ≤ 30 * u32q + 20 * eta32q := by
    rw [hm2def]
    refine hm2.trans ?_
    nlinarith only [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
  have hm2abs : |m2| ≤ 3 := by
    have h1 : |113/100 * vE| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℚ) < 113/100), hvEdef]
      have h2 : |μ / (μ + 31/50)| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
        linarith
      linarith only [h2]
    have h2 : 30 * u32q + 20 * eta32q ≤ 1 := by
      linarith only [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
    linarith [abs_sub_abs_le_abs_sub m2 (113/100 * vE), hm2', h1, h2]
  -- r' bounds
  have hrE1 : |rE| ≤ 1 := by
    rw [hrEdef, abs_of_nonneg (by positivity), div_le_one (by linarith)]
    nlinarith only [htE0, htE1]
  have hr2 : |r'| ≤ 2 := by
    have h2 : 20 * u32q + 20 * eta32q + ((2 + 7/25) * u32q + 2 * eta32q) ≤ 1 := by
      linarith only [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
    linarith [abs_sub_abs_le_abs_sub r' rE, hr, hrE1, h2]
  -- m3
  have hfin3 : |m2 * r'| < magnitudeRat maxFinite + pow2 103 :=
    lt_maxMag (by
      rw [abs_mul]
      calc |m2| * |r'| ≤ 3 * 2 := mul_le_mul hm2abs hr2 (abs_nonneg _) (by norm_num)
        _ ≤ 1000 := by norm_num)
  have hm3 := round32_mul_error (113/100 * vE) m2 rE r'
    (30 * u32q + 20 * eta32q)
    (20 * u32q + 20 * eta32q + ((2 + 7/25) * u32q + 2 * eta32q)) 3 2
    hm2' hr hm2abs hr2 hfin3
  have hm3' : |m3 - 113/100 * vE * rE| ≤
      140 * u32q + 120 * eta32q + 4 * ((2 + 7/25) * u32q + 2 * eta32q) := by
    rw [hm3def]
    refine hm3.trans ?_
    nlinarith [u32q_nonneg, eta32q_nonneg]
  -- final rounding
  have hvE1 : |vE| ≤ 1 := by
    rw [hvEdef, abs_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith
  have hm3abs : |m3| ≤ 3 := by
    have h1 : |113/100 * vE * rE| ≤ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℚ) < 113/100)]
      nlinarith only [hrE1, hvE1, abs_nonneg vE, abs_nonneg rE]
    have h2 : 140 * u32q + 120 * eta32q + 4 * ((2 + 7/25) * u32q + 2 * eta32q) ≤ 1 := by
      linarith only [u32q_le, eta32q_le, u32q_nonneg, eta32q_nonneg]
    linarith [abs_sub_abs_le_abs_sub m3 (113/100 * vE * rE), hm3', h1, h2]
  have htri4 : |1 - m3| ≤ 1 + |m3| := by
    have := abs_add_le (1:ℚ) (-m3)
    simpa [abs_neg, sub_eq_add_neg] using this
  have hfin4 : |1 - m3| < magnitudeRat maxFinite + pow2 103 :=
    lt_maxMag (by linarith [htri4, hm3abs])
  have hfin := round32_sub_error 1 1 (113/100 * vE * rE) m3 0
    (140 * u32q + 120 * eta32q + 4 * ((2 + 7/25) * u32q + 2 * eta32q))
    (by simp) hm3' hfin4
  have hfinal : |round32 (1 - m3) - (1 - 113/100 * vE * rE)| ≤
      150 * u32q + 130 * eta32q + 5 * ((2 + 7/25) * u32q + 2 * eta32q) := by
    have h := hfin
    rw [zero_add] at h
    simp only [abs_one] at h
    have hm3le : |m3| ≤ 3 := hm3abs
    have hmul : u32q * (1 + |m3|) ≤ 4 * u32q := by
      linarith only [hm3le, u32q_nonneg,
        mul_nonneg u32q_nonneg (by linarith : (0:ℚ) ≤ 3 - |m3|)]
    linarith [h, hmul, eta32q_nonneg, u32q_nonneg]
  refine hfinal.trans ?_
  have hu : u32q = 1/16777216 := by unfold u32q pow2; norm_num
  nlinarith [hu, eta32q_le_u32q, eta32q_nonneg]

/-- `clamp01` on rationals is 1-Lipschitz. -/
theorem clamp01Q_le_one (x : ℚ) : clamp01Q x ≤ 1 := by
  unfold clamp01Q
  exact max_le (by norm_num) (min_le_left (1:ℚ) x)

theorem clamp01Q_lipschitz (a b : ℚ) : |clamp01Q a - clamp01Q b| ≤ |a - b| := by
  have hmin : ∀ x : ℚ, min 1 x = 1 - max 0 (1 - x) := by
    intro x
    rcases le_total x 1 with h | h
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  unfold clamp01Q
  have h1 := max0_lipschitz (min 1 a) (min 1 b)
  have h2 : |min 1 a - min 1 b| ≤ |a - b| := by
    rw [hmin a, hmin b]
    have h3 := max0_lipschitz (1 - a) (1 - b)
    have e : 1 - max 0 (1 - a) - (1 - max 0 (1 - b)) = -(max 0 (1 - a) - max 0 (1 - b)) := by ring
    rw [e, abs_neg]
    have e2 : (1:ℚ) - a - (1 - b) = -(a - b) := by ring
    rw [e2, abs_neg] at h3
    exact h3
  linarith

/-- The rounded grazing ramp is within `131·2⁻²⁴ + 2·2⁻¹⁵⁰` of the exact one. -/
theorem ramp32_error (μ : ℚ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |clamp01Q (round32 (2 - round32 (64 * μ))) - clamp01Q (2 - 64 * μ)| ≤
      131 * u32q + 2 * eta32q := by
  have h64 : |round32 (64 * μ) - 64 * μ| ≤ 64 * u32q + eta32q := by
    have h := round32_error (64 * μ)
      (lt_maxMag (x := 64 * μ) (by rw [abs_of_nonneg (by linarith)]; linarith))
    rw [show |64 * μ| = 64 * μ from abs_of_nonneg (by linarith)] at h
    nlinarith [h, u32q_nonneg, hμ0, hμ1]
  have h64abs : |round32 (64 * μ)| ≤ 65 := by
    have h := abs_add_le (round32 (64 * μ) - 64 * μ) (64 * μ)
    have h' : |round32 (64 * μ)| ≤ |round32 (64 * μ) - 64 * μ| + 64 * μ := by
      have h2 : |round32 (64 * μ) - 64 * μ| + |64 * μ| =
          |round32 (64 * μ) - 64 * μ| + 64 * μ := by
        rw [show |64 * μ| = 64 * μ from abs_of_nonneg (by linarith)]
      have h4 : round32 (64 * μ) - 64 * μ + 64 * μ = round32 (64 * μ) := by ring
      rwa [h4, h2] at h
    nlinarith [u32q_nonneg, eta32q_nonneg, u32q_le, eta32q_le, h64, hμ1, hμ0, h']
  have hfin : |2 - round32 (64 * μ)| < magnitudeRat maxFinite + pow2 103 :=
    lt_maxMag (by
      have h1 := (abs_le.mp h64abs).1
      have h2 := (abs_le.mp h64abs).2
      rw [abs_le]
      constructor <;> linarith)
  have h := round32_sub_error 2 2 (64 * μ) (round32 (64 * μ)) 0 (64 * u32q + eta32q)
    (by simp) h64 hfin
  have h' : |round32 (2 - round32 (64 * μ)) - (2 - 64 * μ)| ≤ 131 * u32q + 2 * eta32q := by
    have h2 := h
    rw [zero_add, show |(2:ℚ)| = 2 from abs_of_nonneg (by norm_num)] at h2
    nlinarith [h2, u32q_nonneg, eta32q_nonneg, abs_le.mp h64abs]
  exact (clamp01Q_lipschitz _ _).trans h'

/-- The exact white bound is dominated by the binary32 evaluation plus `2⁻¹⁵`. -/
theorem whiteUpperQ_le_whiteUpper32 (α μ : ℚ) (hα0 : 1/64 ≤ α) (hα1 : α ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    whiteUpperQ α μ ≤ whiteUpper32 α μ + 1/32768 := by
  have hδ : 131 * u32q + 2 * eta32q ≤ 1/32768 := by
    have hu : u32q = 1/16777216 := by unfold u32q pow2; norm_num
    nlinarith [hu, eta32q_le_u32q, eta32q_nonneg]
  by_cases hμ : 1/64 ≤ μ
  · have ha := aRaw32_error α μ hα0 hα1 hμ hμ1
    have hr := ramp32_error μ hμ0 hμ1
    have habs_a : aUpperQ μ α ≤ aRaw32 α μ + 1/32768 := by
      have := abs_le.mp ha; linarith
    have habs_r : clamp01Q (2 - 64 * μ) ≤ clamp01Q (round32 (2 - round32 (64 * μ))) + 1/32768 := by
      have := abs_le.mp hr; linarith [hδ]
    unfold whiteUpperQ whiteUpper32 cap32 rampQ
    rw [if_pos ⟨hα0, hα1⟩]
    have hmax : max (clamp01Q (2 - 64 * μ)) (aUpperQ μ α) ≤
        max (clamp01Q (round32 (2 - round32 (64 * μ)))) (aRaw32 α μ) + 1/32768 := by
      have h1 := le_max_left (clamp01Q (round32 (2 - round32 (64 * μ)))) (aRaw32 α μ)
      have h2 := le_max_right (clamp01Q (round32 (2 - round32 (64 * μ)))) (aRaw32 α μ)
      exact max_le (by linarith) (by linarith)
    have hmin1 : min 1 (max (clamp01Q (2 - 64 * μ)) (aUpperQ μ α)) ≤
        min 1 (max (clamp01Q (round32 (2 - round32 (64 * μ)))) (aRaw32 α μ) + 1/32768) :=
      min_le_min le_rfl hmax
    have hmin2 : min 1 (max (clamp01Q (round32 (2 - round32 (64 * μ)))) (aRaw32 α μ) + 1/32768) ≤
        min 1 (max (clamp01Q (round32 (2 - round32 (64 * μ)))) (aRaw32 α μ)) + 1/32768 := by
      rcases le_total (max (clamp01Q (round32 (2 - round32 (64 * μ)))) (aRaw32 α μ)) 1 with h | h
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (by linarith)
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by linarith)
    linarith
  · have hrampQ : clamp01Q (2 - 64 * μ) = 1 := by
      rw [clamp01Q]
      have : 1 ≤ 2 - 64 * μ := by linarith
      rw [min_eq_left this, max_eq_right (by norm_num)]
    have hr := ramp32_error μ hμ0 hμ1
    have hμ' : μ ≤ 1/64 := le_of_not_ge hμ
    have hr' : 1 - 1/32768 ≤ clamp01Q (round32 (2 - round32 (64 * μ))) := by
      have h : |clamp01Q (round32 (2 - round32 (64 * μ))) - 1| ≤ 1/32768 := by
        have h2 : |clamp01Q (round32 (2 - round32 (64 * μ))) - clamp01Q (2 - 64 * μ)| ≤
            131 * u32q + 2 * eta32q := hr
        rw [hrampQ] at h2
        exact h2.trans hδ
      linarith [abs_le.mp h]
    have hcap : 1 - 1/32768 ≤ whiteUpper32 α μ := by
      unfold whiteUpper32 cap32
      refine le_trans hr' ?_
      exact le_min (clamp01Q_le_one _) (le_max_left _ _)
    have hw : whiteUpperQ α μ = 1 := by
      unfold whiteUpperQ rampQ
      rw [if_pos ⟨hα0, hα1⟩]
      rw [hrampQ]
      exact min_eq_left (le_max_left _ _)
    linarith

/-- SPEC: MaterialX.PBRSpec.md L375-389
Convert a corrected bound upward, with the unit-energy fallback. -/
def outwardUnit32 (q : ℚ) : ℚ :=
  let bits := (Binary32.roundRat q).bits
  if q ≤ Binary32.value bits then min 1 (Binary32.value bits)
  else match Binary32.around bits with
    | some enclosure => min 1 (Binary32.value enclosure.upper)
    | none => 1

theorem min_le_outwardUnit32 (q : ℚ) : min 1 q ≤ outwardUnit32 q := by
  unfold outwardUnit32
  dsimp only
  split
  · exact min_le_min le_rfl (by assumption)
  · split
    · rename_i e he
      have h := (Binary32.around_roundRat_sound q false e he).2.2
      exact min_le_min le_rfl (by exact_mod_cast h)
    · exact min_le_left _ _

/-- SPEC: MaterialX.PBRSpec.md L375-389
White reflection bound with a binary32 rounding allowance. -/
def correctedWhiteUpper32 (α μ : ℚ) : ℚ :=
  if 1/64 ≤ α ∧ α ≤ 1 ∧ 1/64 ≤ μ ∧ μ ≤ 1 then
    outwardUnit32 (whiteUpper32 α μ + 1/32768)
  else 1

theorem whiteUpperQ_le_correctedWhiteUpper32 (α μ : ℚ) :
    whiteUpperQ α μ ≤ correctedWhiteUpper32 α μ := by
  have hunit : whiteUpperQ α μ ≤ 1 := by
    unfold whiteUpperQ
    split
    · exact min_le_left _ _
    · exact le_rfl
  unfold correctedWhiteUpper32
  split
  · rename_i h
    exact (le_min hunit (whiteUpperQ_le_whiteUpper32 α μ h.1 h.2.1 (by linarith [h.2.2.1]) h.2.2.2)).trans
      (min_le_outwardUnit32 _)
  · exact hunit

end MtlxSpec.LightBsdf
