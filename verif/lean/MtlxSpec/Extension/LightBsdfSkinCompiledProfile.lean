import MtlxSpec.Extension.LightBsdfSkinCompiled
import MtlxSpec.Extension.LightBsdfSkin

/-!
EXT-SUPPORT: EXT-004 — rounding error of the compiled skin profile regression in binary32.

`lbs_skin_profile` forms the angular coefficients `b, c, g` from the skin state before it anchors
them: the dermal ratio `D = clamp01(derm / ρ)` with `derm = te² R0 (1 - v) / (1 + K1 v + K2 v²)`, the
epidermal share `h = τ / (1 + τ)`, the roughness interpolation weight `t`, the regression knots
`c0 - c1 D ± c2 v - c3 h` and `clamp(lo + t (hi - lo), 0.01, 3.5)`. The evaluators below transcribe
that code with `round32` as `LightBsdfSkinCompiled` does, and the theorems bound each against the
exact rational model; `profile32_error` combines them with `anchored32_error` and the Lipschitz
bound of the anchoring in its coefficients.

`D` divides by `ρ`, so it is bounded in a mixed form `|x' - x| ≤ e x + a`: a relative error `e` and
an absolute floor `a` from the subnormal reserve, which `ρ ≥ 2⁻⁶⁰` keeps negligible.
No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.LightBsdfSkinCompiled

open MtlxSpec.LightBsdf MtlxSpec.Binary32 MtlxSpec.LightBsdfSkinResponse MtlxSpec.LightBsdfSkin

set_option maxHeartbeats 4000000

/-! ### Mixed relative/absolute step lemmas -/

theorem lt_maxMag_big {x : ℚ} (hx : |x| ≤ 2 ^ 100) : |x| < magnitudeRat maxFinite + pow2 103 := by
  have h : (2 ^ 100 : ℚ) < magnitudeRat maxFinite + pow2 103 := by
    rw [maxFinite_value]; norm_num [pow2]
  linarith

theorem rm_round {x' X e a : ℚ} (hx : |x' - X| ≤ e * X + a) (hX : 0 ≤ X) (he : 0 ≤ e)
    (hb : (1 + e) * X + a ≤ 2 ^ 100) :
    |round32 x' - X| ≤ (e + u32q * (1 + e)) * X + (a * (1 + u32q) + eta32q) := by
  have hxa : |x'| ≤ (1 + e) * X + a := by
    have := abs_sub_abs_le_abs_sub x' X
    rw [abs_of_nonneg hX] at this; linarith
  have h1 := round32_error x' (lt_maxMag_big (hxa.trans hb))
  have hu := mul_le_mul_of_nonneg_left hxa u32q_nonneg
  calc |round32 x' - X| = |(round32 x' - x') + (x' - X)| := by ring_nf
    _ ≤ |round32 x' - x'| + |x' - X| := abs_add_le _ _
    _ ≤ (e + u32q * (1 + e)) * X + (a * (1 + u32q) + eta32q) := by nlinarith

theorem rm_mono {x' X e a e' a' : ℚ} (h : |x' - X| ≤ e * X + a) (hX : 0 ≤ X) (he : e ≤ e')
    (ha : a ≤ a') : |x' - X| ≤ e' * X + a' := by nlinarith

theorem rm_mul {x' X y' Y e1 a1 e2 a2 MX MY : ℚ} (hx : |x' - X| ≤ e1 * X + a1)
    (hy : |y' - Y| ≤ e2 * Y + a2) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXb : X ≤ MX) (hYb : Y ≤ MY)
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) :
    |x' * y' - X * Y| ≤ (e1 + e2 + e1 * e2) * (X * Y) +
      ((1 + e1) * MX * a2 + a1 * ((1 + e2) * MY + a2)) := by
  have hyb : |y'| ≤ (1 + e2) * Y + a2 := by
    have := abs_sub_abs_le_abs_sub y' Y
    rw [abs_of_nonneg hY] at this; linarith
  have h1 : |(x' - X) * y'| ≤ (e1 * X + a1) * ((1 + e2) * Y + a2) := by
    rw [abs_mul]; exact mul_le_mul hx hyb (abs_nonneg _) (by positivity)
  have h2 : |X * (y' - Y)| ≤ X * (e2 * Y + a2) := by
    rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left hy hX
  have hs : x' * y' - X * Y = (x' - X) * y' + X * (y' - Y) := by ring
  rw [hs]
  refine (abs_add_le _ _).trans ?_
  have k1 : e1 * X * a2 ≤ e1 * MX * a2 := by
    have := mul_le_mul_of_nonneg_left hXb he1
    nlinarith
  have k2 : a1 * (1 + e2) * Y ≤ a1 * (1 + e2) * MY := by
    have : 0 ≤ a1 * (1 + e2) := by positivity
    nlinarith
  have k3 : X * a2 ≤ MX * a2 := mul_le_mul_of_nonneg_right hXb ha2
  nlinarith

theorem rm_add {x' X y' Y e a1 a2 : ℚ} (hx : |x' - X| ≤ e * X + a1) (hy : |y' - Y| ≤ e * Y + a2) :
    |x' + y' - (X + Y)| ≤ e * (X + Y) + (a1 + a2) := by
  have hs : x' + y' - (X + Y) = (x' - X) + (y' - Y) := by ring
  rw [hs]; exact (abs_add_le _ _).trans (by linarith)

/-- Division by a computed value at least one: its floor folds into its relative error. -/
theorem rm_div_ge1 {x' X y' Y e1 a1 b : ℚ} (hx : |x' - X| ≤ e1 * X + a1) (hy : |y' - Y| ≤ b * Y)
    (hX : 0 ≤ X) (hY : 1 ≤ Y) (hb0 : 0 ≤ b) (hb : b < 1) (ha1 : 0 ≤ a1) (he1 : 0 ≤ e1) :
    |x' / y' - X / Y| ≤ (e1 + b) / (1 - b) * (X / Y) + a1 / (1 - b) := by
  have hY0 : 0 < Y := by linarith
  have hy' : (1 - b) * Y ≤ y' := by
    have := neg_abs_le (y' - Y); nlinarith
  have hy0 : 0 < y' := lt_of_lt_of_le (by nlinarith) hy'
  have hs : x' / y' - X / Y = ((x' - X) * Y - X * (y' - Y)) / (y' * Y) := by
    field_simp; ring
  rw [hs, abs_div, abs_of_pos (mul_pos hy0 hY0), div_le_iff₀ (mul_pos hy0 hY0)]
  have hn : |(x' - X) * Y - X * (y' - Y)| ≤ (e1 * X + a1) * Y + X * (b * Y) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hY0]; exact mul_le_mul_of_nonneg_right hx hY0.le
    · rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left hy hX
  have h1b : 0 < 1 - b := by linarith
  have key : (e1 * X + a1) * Y + X * (b * Y) ≤
      ((e1 + b) / (1 - b) * (X / Y) + a1 / (1 - b)) * (y' * Y) := by
    have e : ((e1 + b) / (1 - b) * (X / Y) + a1 / (1 - b)) * ((1 - b) * Y * Y) =
        (e1 * X + a1) * Y + X * (b * Y) + a1 * Y * (Y - 1) := by
      field_simp; ring
    have hm : ((e1 + b) / (1 - b) * (X / Y) + a1 / (1 - b)) * ((1 - b) * Y * Y) ≤
        ((e1 + b) / (1 - b) * (X / Y) + a1 / (1 - b)) * (y' * Y) := by
      apply mul_le_mul_of_nonneg_left (by nlinarith)
        (add_nonneg (mul_nonneg (div_nonneg (by linarith) h1b.le) (div_nonneg hX hY0.le))
          (div_nonneg ha1 h1b.le))
    nlinarith [mul_nonneg (mul_nonneg ha1 hY0.le) (by linarith : (0:ℚ) ≤ Y - 1)]
  linarith

/-- Division by an exact positive value at least `m`. -/
theorem rm_div_exact {x' X ρ e a m : ℚ} (hx : |x' - X| ≤ e * X + a) (hρ : m ≤ ρ) (hm : 0 < m)
    (ha : 0 ≤ a) : |x' / ρ - X / ρ| ≤ e * (X / ρ) + a / m := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le hm hρ
  rw [show x' / ρ - X / ρ = (x' - X) / ρ by ring, abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]
  have : a / m * ρ ≥ a := by
    rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hm]; exact mul_le_mul_of_nonneg_left hρ ha
  have e2 : e * (X / ρ) * ρ = e * X := by field_simp
  nlinarith

/-- `clamp01` of a value with a mixed error: the error of the clamp is at most `e + a`. -/
theorem clamp01Q_rm {x' X e a : ℚ} (hx : |x' - X| ≤ e * X + a) (hX : 0 ≤ X) (he : 0 ≤ e)
    (he1 : e < 1) (ha : 0 ≤ a) : |clamp01Q x' - clamp01Q X| ≤ e + a := by
  rcases le_total X 1 with h | h
  · refine (clamp01Q_lipschitz x' X).trans ?_
    nlinarith
  · have hc : clamp01Q X = 1 := by unfold clamp01Q; rw [min_eq_left h, max_eq_right zero_le_one]
    rw [hc]
    have hx' : (1 - e) * X - a ≤ x' := by have := neg_abs_le (x' - X); nlinarith
    unfold clamp01Q
    rw [abs_le]
    constructor
    · rcases le_total 1 x' with h1 | h1
      · rw [min_eq_left h1, max_eq_right zero_le_one]; linarith
      · rw [min_eq_right h1]
        have : (1 - e) - a ≤ x' := by nlinarith
        have := le_max_right 0 x'
        linarith
    · have := max_le (zero_le_one : (0:ℚ) ≤ 1) (min_le_left 1 x')
      linarith

theorem rm_fold {y' Y e a : ℚ} (hy : |y' - Y| ≤ e * Y + a) (hY : 1 ≤ Y) (ha : 0 ≤ a) (b : ℚ)
    (hb : e + a ≤ b) : |y' - Y| ≤ b * Y := by nlinarith

theorem round32_zero : round32 0 = 0 := by rw [round32, roundRat_value_zero]

/-! ### Dermal ratio `D` -/

/-- SPEC: EXT-004 skin, skin.h lbs_skin_profile:
`te = 1.0f / (1.0f + tau + 0.5f * tau * tau + tau * tau * tau * (1.0f/6.0f))`. -/
def te32 (τ : ℚ) : ℚ :=
  round32 (1 / round32 (round32 (round32 (1 + τ) + round32 (round32 (1/2 * τ) * τ)) +
    round32 (round32 (round32 (τ * τ) * τ) * round32 (1/6))))

/-- SPEC: EXT-004 skin, skin.h lbs_skin_profile:
`derm = te * te * C[1] * (1.0f - v) / (1.0f + C[2] * v + C[3] * v * v)` with the shipped
`LBS_SKIN_COEF` (`C[3] = 0`). -/
def derm32 (τ v : ℚ) : ℚ :=
  round32 (round32 (round32 (round32 (te32 τ * te32 τ) * round32 (8074573/10000000)) *
    round32 (1 - v)) / round32 (round32 (1 + round32 (round32 (2668522/1000000) * v)) +
    round32 (round32 (round32 0 * v) * v)))

/-- SPEC: EXT-004 skin, skin.h lbs_skin_profile: `D = rho > 0 ? lbs_skin_c01(derm / rho) : 0`. -/
def dermD32 (τ v ρ : ℚ) : ℚ := if 0 < ρ then clamp01Q (round32 (derm32 τ v / ρ)) else 0

/-- SPEC: EXT-004 skin, the exact dermal ratio: the dermal return of the closed form over the albedo. -/
def dermDQ (τ v ρ : ℚ) : ℚ := if 0 < ρ then clamp01Q (te τ ^ 2 * rd fittedCoef v / ρ) else 0


theorem te_c (τ : ℚ) : te τ = 1 / (1 + τ + 1/2 * τ * τ + τ * τ * τ * (1/6)) := by
  unfold te den; congr 1; ring

theorem rd_c (v : ℚ) :
    rd fittedCoef v = 8074573/10000000 * (1 - v) / (1 + 2668522/1000000 * v) := by
  unfold rd fittedCoef; dsimp only; congr 1; ring


/-- The compiled `D` is within `(1507355/1099511627776 : ℚ) + (1/604462909807314587353088 : ℚ)` (23 u plus a floor of 2⁻⁷⁹) of the exact ratio, for
`τ ∈ [0, 1000]`, `v ∈ [0, 1]` and `ρ ≥ 2⁻⁶⁰`. -/
theorem dermD32_error (τ v ρ : ℚ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1000) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hρ : (1 / 2 ^ 60 : ℚ) ≤ ρ) :
    |dermD32 τ v ρ - dermDQ τ v ρ| ≤ (1507355/1099511627776 : ℚ) + (1/604462909807314587353088 : ℚ) := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ
  have hX : te τ ^ 2 * rd fittedCoef v / ρ = (((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))) / ρ := by
    rw [te_c, rd_c]; ring
  unfold dermD32 dermDQ
  rw [if_pos hρ0, if_pos hρ0, hX]
  unfold derm32 te32
  simp only [round32_zero, zero_mul, add_zero]
  have r1 : |τ - (τ)| ≤ (0 : ℚ) * (τ) + 0 := by simp
  have z1 : (0 : ℚ) ≤ τ := hτ0
  have b1 : τ ≤ (1000 : ℚ) := hτ1
  have r2 : |(1 : ℚ) - ((1 : ℚ))| ≤ (0 : ℚ) * ((1 : ℚ)) + 0 := by simp
  have z2 : (0 : ℚ) ≤ (1 : ℚ) := by norm_num
  have b2 : (1 : ℚ) ≤ (1 : ℚ) := by norm_num
  have z3 : (0 : ℚ) ≤ ((1 : ℚ)) + (τ) := add_nonneg z2 z1
  have b3 : ((1 : ℚ)) + (τ) ≤ (1001 : ℚ) := le_trans (add_le_add b2 b1) (by norm_num)
  have r3 : |(1 : ℚ) + τ - (((1 : ℚ)) + (τ))| ≤ (0 : ℚ) * (((1 : ℚ)) + (τ)) + (0 : ℚ) :=
    rm_mono (rm_add (rm_mono r2 z2 (by norm_num) le_rfl) (rm_mono r1 z1 (by norm_num) le_rfl)) z3 le_rfl (by norm_num)
  obtain ⟨w4, hw4⟩ : ∃ w : ℚ, w = round32 ((1 : ℚ) + τ) := ⟨_, rfl⟩
  have r4 : |w4 - (((1 : ℚ)) + (τ))| ≤ (1/16777216 : ℚ) * (((1 : ℚ)) + (τ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [hw4]; exact rm_mono (rm_round r3 z3 (by norm_num) (by linarith [b3])) z3 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have r5 : |(1/2 : ℚ) - ((1/2 : ℚ))| ≤ (0 : ℚ) * ((1/2 : ℚ)) + 0 := by simp
  have z5 : (0 : ℚ) ≤ (1/2 : ℚ) := by norm_num
  have b5 : (1/2 : ℚ) ≤ (1/2 : ℚ) := by norm_num
  have z6 : (0 : ℚ) ≤ ((1/2 : ℚ)) * (τ) := mul_nonneg z5 z1
  have b6 : ((1/2 : ℚ)) * (τ) ≤ (500 : ℚ) := le_trans (mul_le_mul b5 b1 z1 (by norm_num)) (by norm_num)
  have r6 : |(1/2 : ℚ) * τ - (((1/2 : ℚ)) * (τ))| ≤ (0 : ℚ) * (((1/2 : ℚ)) * (τ)) + (0 : ℚ) :=
    rm_mono (rm_mul r5 r1 z5 z1 b5 b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z6 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w7, hw7⟩ : ∃ w : ℚ, w = round32 ((1/2 : ℚ) * τ) := ⟨_, rfl⟩
  have r7 : |w7 - (((1/2 : ℚ)) * (τ))| ≤ (1/16777216 : ℚ) * (((1/2 : ℚ)) * (τ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [hw7]; exact rm_mono (rm_round r6 z6 (by norm_num) (by linarith [b6])) z6 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z8 : (0 : ℚ) ≤ (((1/2 : ℚ)) * (τ)) * (τ) := mul_nonneg z6 z1
  have b8 : (((1/2 : ℚ)) * (τ)) * (τ) ≤ (500000 : ℚ) := le_trans (mul_le_mul b6 b1 z1 (by norm_num)) (by norm_num)
  have r8 : |w7 * τ - ((((1/2 : ℚ)) * (τ)) * (τ))| ≤ (1/16777216 : ℚ) * ((((1/2 : ℚ)) * (τ)) * (τ)) + (1/696898287454081973172991196020261297061888 : ℚ) :=
    rm_mono (rm_mul r7 r1 z6 z1 b6 b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z8 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w9, hw9⟩ : ∃ w : ℚ, w = round32 (w7 * τ) := ⟨_, rfl⟩
  have r9 : |w9 - ((((1/2 : ℚ)) * (τ)) * (τ))| ≤ (131073/1099511627776 : ℚ) * ((((1/2 : ℚ)) * (τ)) * (τ)) + (1/348449143727040986586495598010130648530944 : ℚ) := by
    rw [hw9]; exact rm_mono (rm_round r8 z8 (by norm_num) (by linarith [b8])) z8 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z10 : (0 : ℚ) ≤ (((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ)) := add_nonneg z3 z8
  have b10 : (((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ)) ≤ (501001 : ℚ) := le_trans (add_le_add b3 b8) (by norm_num)
  have r10 : |w4 + w9 - ((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ)))| ≤ (131073/1099511627776 : ℚ) * ((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + (1/174224571863520493293247799005065324265472 : ℚ) :=
    rm_mono (rm_add (rm_mono r4 z3 (by norm_num) le_rfl) (rm_mono r9 z8 (by norm_num) le_rfl)) z10 le_rfl (by norm_num)
  obtain ⟨w11, hw11⟩ : ∃ w : ℚ, w = round32 (w4 + w9) := ⟨_, rfl⟩
  have r11 : |w11 - ((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ)))| ≤ (98305/549755813888 : ℚ) * ((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + (1/87112285931760246646623899502532662132736 : ℚ) := by
    rw [hw11]; exact rm_mono (rm_round r10 z10 (by norm_num) (by linarith [b10])) z10 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z12 : (0 : ℚ) ≤ (τ) * (τ) := mul_nonneg z1 z1
  have b12 : (τ) * (τ) ≤ (1000000 : ℚ) := le_trans (mul_le_mul b1 b1 z1 (by norm_num)) (by norm_num)
  have r12 : |τ * τ - ((τ) * (τ))| ≤ (0 : ℚ) * ((τ) * (τ)) + (0 : ℚ) :=
    rm_mono (rm_mul r1 r1 z1 z1 b1 b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z12 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w13, hw13⟩ : ∃ w : ℚ, w = round32 (τ * τ) := ⟨_, rfl⟩
  have r13 : |w13 - ((τ) * (τ))| ≤ (1/16777216 : ℚ) * ((τ) * (τ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [hw13]; exact rm_mono (rm_round r12 z12 (by norm_num) (by linarith [b12])) z12 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z14 : (0 : ℚ) ≤ ((τ) * (τ)) * (τ) := mul_nonneg z12 z1
  have b14 : ((τ) * (τ)) * (τ) ≤ (1000000000 : ℚ) := le_trans (mul_le_mul b12 b1 z1 (by norm_num)) (by norm_num)
  have r14 : |w13 * τ - (((τ) * (τ)) * (τ))| ≤ (1/16777216 : ℚ) * (((τ) * (τ)) * (τ)) + (1/696898287454081973172991196020261297061888 : ℚ) :=
    rm_mono (rm_mul r13 r1 z12 z1 b12 b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z14 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w15, hw15⟩ : ∃ w : ℚ, w = round32 (w13 * τ) := ⟨_, rfl⟩
  have r15 : |w15 - (((τ) * (τ)) * (τ))| ≤ (131073/1099511627776 : ℚ) * (((τ) * (τ)) * (τ)) + (1/348449143727040986586495598010130648530944 : ℚ) := by
    rw [hw15]; exact rm_mono (rm_round r14 z14 (by norm_num) (by linarith [b14])) z14 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have r16 : |(1/6 : ℚ) - ((1/6 : ℚ))| ≤ (0 : ℚ) * ((1/6 : ℚ)) + 0 := by simp
  have z16 : (0 : ℚ) ≤ (1/6 : ℚ) := by norm_num
  have b16 : (1/6 : ℚ) ≤ (1/6 : ℚ) := by norm_num
  obtain ⟨w17, hw17⟩ : ∃ w : ℚ, w = round32 ((1/6 : ℚ)) := ⟨_, rfl⟩
  have r17 : |w17 - ((1/6 : ℚ))| ≤ (1/16777216 : ℚ) * ((1/6 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [hw17]; exact rm_mono (rm_round r16 z16 (by norm_num) (by linarith [b16])) z16 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z18 : (0 : ℚ) ≤ (((τ) * (τ)) * (τ)) * ((1/6 : ℚ)) := mul_nonneg z14 z16
  have b18 : (((τ) * (τ)) * (τ)) * ((1/6 : ℚ)) ≤ (500000000/3 : ℚ) := le_trans (mul_le_mul b14 b16 z16 (by norm_num)) (by norm_num)
  have r18 : |w15 * w17 - ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))| ≤ (98305/549755813888 : ℚ) * ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))) + (1/664613997892457936451903530140172288 : ℚ) :=
    rm_mono (rm_mul r15 r17 z14 z16 b14 b16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z18 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w19, hw19⟩ : ∃ w : ℚ, w = round32 (w15 * w17) := ⟨_, rfl⟩
  have r19 : |w19 - ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))| ≤ (262147/1099511627776 : ℚ) * ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))) + (1/332306998946228968225951765070086144 : ℚ) := by
    rw [hw19]; exact rm_mono (rm_round r18 z18 (by norm_num) (by linarith [b18])) z18 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z20 : (0 : ℚ) ≤ ((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))) := add_nonneg z10 z18
  have b20 : ((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))) ≤ (501503003/3 : ℚ) := le_trans (add_le_add b10 b18) (by norm_num)
  have r20 : |w11 + w19 - (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))| ≤ (262147/1099511627776 : ℚ) * (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))) + (1/166153499473114484112975882535043072 : ℚ) :=
    rm_mono (rm_add (rm_mono r11 z10 (by norm_num) le_rfl) (rm_mono r19 z18 (by norm_num) le_rfl)) z20 le_rfl (by norm_num)
  obtain ⟨w21, hw21⟩ : ∃ w : ℚ, w = round32 (w11 + w19) := ⟨_, rfl⟩
  have r21 : |w21 - (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))| ≤ (81921/274877906944 : ℚ) * (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))) + (1/83076749736557242056487941267521536 : ℚ) := by
    rw [hw21]; exact rm_mono (rm_round r20 z20 (by norm_num) (by linarith [b20])) z20 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have den1 : (1 : ℚ) ≤ ((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))) := by linarith [z8, z18]
  have z22 : (0 : ℚ) ≤ ((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))) := div_nonneg z2 (by linarith [den1])
  have b22 : ((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))) ≤ (1 : ℚ) := (div_le_self z2 den1).trans b2
  have r22 : |(1 : ℚ) / w21 - (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))| ≤ (163843/549755813888 : ℚ) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) + (0 : ℚ) :=
    rm_mono (rm_div_ge1 r2 (rm_fold r21 den1 (by norm_num) (327685/1099511627776 : ℚ) (by norm_num)) z2 den1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z22 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w23, hw23⟩ : ∃ w : ℚ, w = round32 ((1 : ℚ) / w21) := ⟨_, rfl⟩
  have r23 : |w23 - (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))| ≤ (393223/1099511627776 : ℚ) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [hw23]; exact rm_mono (rm_round r22 z22 (by norm_num) (by linarith [b22])) z22 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z24 : (0 : ℚ) ≤ (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) := mul_nonneg z22 z22
  have b24 : (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) ≤ (1 : ℚ) := le_trans (mul_le_mul b22 b22 z22 (by norm_num)) (by norm_num)
  have r24 : |w23 * w23 - ((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))))| ≤ (786447/1099511627776 : ℚ) * ((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) + (1/178405961588244985132285746181186892047843328 : ℚ) :=
    rm_mono (rm_mul r23 r23 z22 z22 b22 b22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z24 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w25, hw25⟩ : ∃ w : ℚ, w = round32 (w23 * w23) := ⟨_, rfl⟩
  have r25 : |w25 - ((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))))| ≤ (53249/68719476736 : ℚ) * ((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) + (1/89202980794122492566142873090593446023921664 : ℚ) := by
    rw [hw25]; exact rm_mono (rm_round r24 z24 (by norm_num) (by linarith [b24])) z24 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have r26 : |(8074573/10000000 : ℚ) - ((8074573/10000000 : ℚ))| ≤ (0 : ℚ) * ((8074573/10000000 : ℚ)) + 0 := by simp
  have z26 : (0 : ℚ) ≤ (8074573/10000000 : ℚ) := by norm_num
  have b26 : (8074573/10000000 : ℚ) ≤ (8074573/10000000 : ℚ) := by norm_num
  obtain ⟨w27, hw27⟩ : ∃ w : ℚ, w = round32 ((8074573/10000000 : ℚ)) := ⟨_, rfl⟩
  have r27 : |w27 - ((8074573/10000000 : ℚ))| ≤ (1/16777216 : ℚ) * ((8074573/10000000 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [hw27]; exact rm_mono (rm_round r26 z26 (by norm_num) (by linarith [b26])) z26 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z28 : (0 : ℚ) ≤ ((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ)) := mul_nonneg z24 z26
  have b28 : ((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ)) ≤ (8074573/10000000 : ℚ) := le_trans (mul_le_mul b24 b26 z26 (by norm_num)) (by norm_num)
  have r28 : |w25 * w27 - (((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ)))| ≤ (917521/1099511627776 : ℚ) * (((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) + (1/89202980794122492566142873090593446023921664 : ℚ) :=
    rm_mono (rm_mul r25 r27 z24 z26 b24 b26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z28 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w29, hw29⟩ : ∃ w : ℚ, w = round32 (w25 * w27) := ⟨_, rfl⟩
  have r29 : |w29 - (((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ)))| ≤ (491529/549755813888 : ℚ) * (((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) + (1/44601490397061246283071436545296723011960832 : ℚ) := by
    rw [hw29]; exact rm_mono (rm_round r28 z28 (by norm_num) (by linarith [b28])) z28 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have r30 : |(1 : ℚ) - ((1 : ℚ))| ≤ (0 : ℚ) * ((1 : ℚ)) + 0 := by simp
  have z30 : (0 : ℚ) ≤ (1 : ℚ) := by norm_num
  have b30 : (1 : ℚ) ≤ (1 : ℚ) := by norm_num
  have r31 : |v - (v)| ≤ (0 : ℚ) * (v) + 0 := by simp
  have z31 : (0 : ℚ) ≤ v := hv0
  have b31 : v ≤ (1 : ℚ) := hv1
  have r32 : |(1 : ℚ) - v - ((1 : ℚ) - v)| ≤ (0 : ℚ) * ((1 : ℚ) - v) + 0 := by simp
  have z32 : (0 : ℚ) ≤ (1 : ℚ) - v := by linarith
  have b32 : (1 : ℚ) - v ≤ (1 : ℚ) := by linarith
  obtain ⟨w33, hw33⟩ : ∃ w : ℚ, w = round32 ((1 : ℚ) - v) := ⟨_, rfl⟩
  have r33 : |w33 - ((1 : ℚ) - v)| ≤ (1/16777216 : ℚ) * ((1 : ℚ) - v) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [hw33]; exact rm_mono (rm_round r32 z32 (by norm_num) (by linarith [b32])) z32 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z34 : (0 : ℚ) ≤ (((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v) := mul_nonneg z28 z32
  have b34 : (((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v) ≤ (8074573/10000000 : ℚ) := le_trans (mul_le_mul b28 b32 z32 (by norm_num)) (by norm_num)
  have r34 : |w29 * w33 - ((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v))| ≤ (1048595/1099511627776 : ℚ) * ((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) + (1/22300745198530623141535718272648361505980416 : ℚ) :=
    rm_mono (rm_mul r29 r33 z28 z32 b28 b32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z34 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w35, hw35⟩ : ∃ w : ℚ, w = round32 (w29 * w33) := ⟨_, rfl⟩
  have r35 : |w35 - ((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v))| ≤ (278533/274877906944 : ℚ) * ((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) + (1/11150372599265311570767859136324180752990208 : ℚ) := by
    rw [hw35]; exact rm_mono (rm_round r34 z34 (by norm_num) (by linarith [b34])) z34 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have r36 : |(2668522/1000000 : ℚ) - ((2668522/1000000 : ℚ))| ≤ (0 : ℚ) * ((2668522/1000000 : ℚ)) + 0 := by simp
  have z36 : (0 : ℚ) ≤ (2668522/1000000 : ℚ) := by norm_num
  have b36 : (2668522/1000000 : ℚ) ≤ (1334261/500000 : ℚ) := by norm_num
  obtain ⟨w37, hw37⟩ : ∃ w : ℚ, w = round32 ((2668522/1000000 : ℚ)) := ⟨_, rfl⟩
  have r37 : |w37 - ((2668522/1000000 : ℚ))| ≤ (1/16777216 : ℚ) * ((2668522/1000000 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [hw37]; exact rm_mono (rm_round r36 z36 (by norm_num) (by linarith [b36])) z36 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z38 : (0 : ℚ) ≤ ((2668522/1000000 : ℚ)) * (v) := mul_nonneg z36 z31
  have b38 : ((2668522/1000000 : ℚ)) * (v) ≤ (1334261/500000 : ℚ) := le_trans (mul_le_mul b36 b31 z31 (by norm_num)) (by norm_num)
  have r38 : |w37 * v - (((2668522/1000000 : ℚ)) * (v))| ≤ (1/16777216 : ℚ) * (((2668522/1000000 : ℚ)) * (v)) + (1/356811923176489970264571492362373784095686656 : ℚ) :=
    rm_mono (rm_mul r37 r31 z36 z31 b36 b31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z38 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w39, hw39⟩ : ∃ w : ℚ, w = round32 (w37 * v) := ⟨_, rfl⟩
  have r39 : |w39 - (((2668522/1000000 : ℚ)) * (v))| ≤ (131073/1099511627776 : ℚ) * (((2668522/1000000 : ℚ)) * (v)) + (1/178405961588244985132285746181186892047843328 : ℚ) := by
    rw [hw39]; exact rm_mono (rm_round r38 z38 (by norm_num) (by linarith [b38])) z38 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z40 : (0 : ℚ) ≤ ((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)) := add_nonneg z30 z38
  have b40 : ((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)) ≤ (1834261/500000 : ℚ) := le_trans (add_le_add b30 b38) (by norm_num)
  have r40 : |(1 : ℚ) + w39 - (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))| ≤ (131073/1099511627776 : ℚ) * (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v))) + (1/89202980794122492566142873090593446023921664 : ℚ) :=
    rm_mono (rm_add (rm_mono r30 z30 (by norm_num) le_rfl) (rm_mono r39 z38 (by norm_num) le_rfl)) z40 le_rfl (by norm_num)
  obtain ⟨w41, hw41⟩ : ∃ w : ℚ, w = round32 ((1 : ℚ) + w39) := ⟨_, rfl⟩
  have r41 : |w41 - (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))| ≤ (98305/549755813888 : ℚ) * (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v))) + (1/44601490397061246283071436545296723011960832 : ℚ) := by
    rw [hw41]; exact rm_mono (rm_round r40 z40 (by norm_num) (by linarith [b40])) z40 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w42, hw42⟩ : ∃ w : ℚ, w = round32 (w41) := ⟨_, rfl⟩
  have r42 : |w42 - (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))| ≤ (262147/1099511627776 : ℚ) * (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v))) + (1/22300745198530623141535718272648361505980416 : ℚ) := by
    rw [hw42]; exact rm_mono (rm_round r41 z40 (by norm_num) (by linarith [b40])) z40 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have dd1 : (1 : ℚ) ≤ ((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)) := by linarith [z38]
  have z43 : (0 : ℚ) ≤ ((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v))) := div_nonneg z34 (by linarith [dd1])
  have b43 : ((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v))) ≤ (8074573/10000000 : ℚ) := (div_le_self z34 dd1).trans b34
  have r43 : |w35 / w42 - (((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v))))| ≤ (1376281/1099511627776 : ℚ) * (((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))) + (1/5575186299632655785383929568162090376495104 : ℚ) :=
    rm_mono (rm_div_ge1 r35 (rm_fold r42 dd1 (by norm_num) (65537/274877906944 : ℚ) (by norm_num)) z34 dd1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) z43 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨w44, hw44⟩ : ∃ w : ℚ, w = round32 (w35 / w42) := ⟨_, rfl⟩
  have r44 : |w44 - (((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v))))| ≤ (720909/549755813888 : ℚ) * (((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))) + (1/2787593149816327892691964784081045188247552 : ℚ) := by
    rw [hw44]; exact rm_mono (rm_round r43 z43 (by norm_num) (by linarith [b43])) z43 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have z45 : (0 : ℚ) ≤ (((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))) / ρ := div_nonneg z43 (by linarith)
  have b45 : (((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))) / ρ ≤ (1152921504606846976 : ℚ) := by rw [div_le_iff₀ hρ0]; linarith [b43, hρ]
  have r45 : |w44 / ρ - ((((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))) / ρ)| ≤ (720909/549755813888 : ℚ) * ((((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))) / ρ) + (1/1208925819614629174706176 : ℚ) :=
    rm_mono (rm_div_exact r44 hρ (by norm_num) (by norm_num)) z45 le_rfl (by norm_num)
  obtain ⟨w46, hw46⟩ : ∃ w : ℚ, w = round32 (w44 / ρ) := ⟨_, rfl⟩
  have r46 : |w46 - ((((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))) / ρ)| ≤ (1507355/1099511627776 : ℚ) * ((((((((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ))))) * (((1 : ℚ)) / (((((1 : ℚ)) + (τ)) + ((((1/2 : ℚ)) * (τ)) * (τ))) + ((((τ) * (τ)) * (τ)) * ((1/6 : ℚ)))))) * ((8074573/10000000 : ℚ))) * ((1 : ℚ) - v)) / (((1 : ℚ)) + (((2668522/1000000 : ℚ)) * (v)))) / ρ) + (1/604462909807314587353088 : ℚ) := by
    rw [hw46]; exact rm_mono (rm_round r45 z45 (by norm_num) (by linarith [b45])) z45 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact clamp01Q_rm r46 z45 (by norm_num) (by norm_num) (by norm_num)

/-! ### Epidermal share `h` -/

/-- SPEC: EXT-004 skin, skin.h lbs_skin_profile: `h = tau / (1.0f + tau)`. -/
def h32 (τ : ℚ) : ℚ := round32 (τ / round32 (1 + τ))

theorem h_mem {τ : ℚ} (h0 : 0 ≤ τ) : 0 ≤ τ / (1 + τ) ∧ τ / (1 + τ) ≤ 1 :=
  ⟨div_nonneg h0 (by linarith), by rw [div_le_one (by linarith)]; linarith⟩

/-- The compiled `h` is within 3 u of `τ / (1 + τ)` for `τ ∈ [0, 1000]`. -/
theorem h32_error (τ : ℚ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1000) :
    |h32 τ - τ / (1 + τ)| ≤ 3 / 16777216 := by
  have hu : u32q = 1 / 16777216 := by unfold u32q pow2; norm_num
  have he : eta32q = 1 / 2 ^ 150 := by unfold eta32q pow2; norm_num
  have r1 : |round32 (1 + τ) - (1 + τ)| ≤ (u32q + eta32q) * (1 + τ) := by
    have := round32_error (1 + τ) (lt_maxMag_big (by rw [abs_of_nonneg (by linarith)]; linarith))
    rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ 1 + τ)] at this
    have : eta32q ≤ eta32q * (1 + τ) := le_mul_of_one_le_right eta32q_nonneg (by linarith)
    nlinarith
  have r0 : |τ - τ| ≤ 0 * τ + 0 := by simp
  have r2 := rm_div_ge1 r0 r1 h0 (by linarith) (by rw [hu, he]; norm_num) (by rw [hu, he]; norm_num)
    le_rfl le_rfl
  have hm := h_mem h0
  have r3 := rm_round r2 hm.1 (by rw [hu, he]; norm_num) (by
    have hE : (0 + (u32q + eta32q)) / (1 - (u32q + eta32q)) ≤ 1 := by rw [hu, he]; norm_num
    have hz : (0 : ℚ) / (1 - (u32q + eta32q)) = 0 := zero_div _
    rw [hz]
    nlinarith [hm.2, hm.1, hE])
  unfold h32
  refine r3.trans ?_
  have hc : 0 ≤ (0 + (u32q + eta32q)) / (1 - (u32q + eta32q)) +
      u32q * (1 + (0 + (u32q + eta32q)) / (1 - (u32q + eta32q))) := by rw [hu, he]; norm_num
  have := mul_le_mul_of_nonneg_left hm.2 hc
  have hk : (0 + (u32q + eta32q)) / (1 - (u32q + eta32q)) +
      u32q * (1 + (0 + (u32q + eta32q)) / (1 - (u32q + eta32q))) + (0 / (1 - (u32q + eta32q)) *
      (1 + u32q) + eta32q) ≤ 3 / 16777216 := by rw [hu, he]; norm_num
  nlinarith

/-! ### Knots, interpolation weight and coefficients -/

theorem knotP_error (c0 c1 c2 c3 D D' v h h' : ℚ) (mc0 : |c0| ≤ 16/5) (mc1 : |c1| ≤ 23/10)
    (mc2 : |c2| ≤ 7/2) (mc3 : |c3| ≤ 19/10) (mD : |D| ≤ 1) (rD : |D' - D| ≤ (47105/34359738368 : ℚ)) (mv : |v| ≤ 1)
    (mh : |h| ≤ 1) (rh : |h' - h| ≤ (3/16777216 : ℚ)) :
    |round32 (round32 (round32 (round32 c0 - round32 (round32 c1 * D')) + round32 (round32 c2 * v)) -
      round32 (round32 c3 * h')) - (((c0 - c1 * D) + c2 * v) - c3 * h)| ≤ (420261/68719476736 : ℚ) ∧
    |((c0 - c1 * D) + c2 * v) - c3 * h| ≤ (109/10 : ℚ) := by
  have kr0 : |c0 - c0| ≤ 0 := by simp
  have kr1 : |c1 - c1| ≤ 0 := by simp
  have kr2 : |c2 - c2| ≤ 0 := by simp
  have kr3 : |c3 - c3| ≤ 0 := by simp
  have kr4 : |v - v| ≤ 0 := by simp
  obtain ⟨kf5, hkf5⟩ : ∃ ξ : ℚ, ξ = round32 c0 := ⟨_, rfl⟩
  have kr5 : |kf5 - c0| ≤ (3277/17179869184 : ℚ) := by rw [hkf5]; exact st_round (Q := (16/5 : ℚ)) mc0 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf6, hkf6⟩ : ∃ ξ : ℚ, ξ = round32 c1 := ⟨_, rfl⟩
  have kr6 : |kf6 - c1| ≤ (9421/68719476736 : ℚ) := by rw [hkf6]; exact st_round (Q := (23/10 : ℚ)) mc1 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf7, hkf7⟩ : ∃ ξ : ℚ, ξ = round32 (kf6 * D') := ⟨_, rfl⟩
  obtain ⟨ke7, hke7⟩ : ∃ ξ : ℚ, ξ = c1 * D := ⟨_, rfl⟩
  have km7 : |ke7| ≤ (23/10 : ℚ) := by rw [hke7]; exact mag_mul mc1 mD (by norm_num)
  have kr7 : |kf7 - ke7| ≤ (235525/68719476736 : ℚ) := by rw [hkf7, hke7]; exact st_mul kr6 rD mc1 mD (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf8, hkf8⟩ : ∃ ξ : ℚ, ξ = round32 (kf5 - kf7) := ⟨_, rfl⟩
  obtain ⟨ke8, hke8⟩ : ∃ ξ : ℚ, ξ = c0 - ke7 := ⟨_, rfl⟩
  have km8 : |ke8| ≤ (11/2 : ℚ) := by rw [hke8]; exact mag_sub mc0 km7 (by norm_num)
  have kr8 : |kf8 - ke8| ≤ (135581/34359738368 : ℚ) := by rw [hkf8, hke8]; exact st_sub kr5 kr7 mc0 km7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf9, hkf9⟩ : ∃ ξ : ℚ, ξ = round32 c2 := ⟨_, rfl⟩
  have kr9 : |kf9 - c2| ≤ (14337/68719476736 : ℚ) := by rw [hkf9]; exact st_round (Q := (7/2 : ℚ)) mc2 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf10, hkf10⟩ : ∃ ξ : ℚ, ξ = round32 (kf9 * v) := ⟨_, rfl⟩
  obtain ⟨ke10, hke10⟩ : ∃ ξ : ℚ, ξ = c2 * v := ⟨_, rfl⟩
  have km10 : |ke10| ≤ (7/2 : ℚ) := by rw [hke10]; exact mag_mul mc2 mv (by norm_num)
  have kr10 : |kf10 - ke10| ≤ (14337/34359738368 : ℚ) := by rw [hkf10, hke10]; exact st_mul kr9 kr4 mc2 mv (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf11, hkf11⟩ : ∃ ξ : ℚ, ξ = round32 (kf8 + kf10) := ⟨_, rfl⟩
  obtain ⟨ke11, hke11⟩ : ∃ ξ : ℚ, ξ = ke8 + ke10 := ⟨_, rfl⟩
  have km11 : |ke11| ≤ (9 : ℚ) := by rw [hke11]; exact mag_add km8 km10 (by norm_num)
  have kr11 : |kf11 - ke11| ≤ (336701/68719476736 : ℚ) := by rw [hkf11, hke11]; exact st_add kr8 kr10 km8 km10 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf12, hkf12⟩ : ∃ ξ : ℚ, ξ = round32 c3 := ⟨_, rfl⟩
  have kr12 : |kf12 - c3| ≤ (7783/68719476736 : ℚ) := by rw [hkf12]; exact st_round (Q := (19/10 : ℚ)) mc3 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf13, hkf13⟩ : ∃ ξ : ℚ, ξ = round32 (kf12 * h') := ⟨_, rfl⟩
  obtain ⟨ke13, hke13⟩ : ∃ ξ : ℚ, ξ = c3 * h := ⟨_, rfl⟩
  have km13 : |ke13| ≤ (19/10 : ℚ) := by rw [hke13]; exact mag_mul mc3 mh (by norm_num)
  have kr13 : |kf13 - ke13| ≤ (38913/68719476736 : ℚ) := by rw [hkf13, hke13]; exact st_mul kr12 rh mc3 mh (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf14, hkf14⟩ : ∃ ξ : ℚ, ξ = round32 (kf11 - kf13) := ⟨_, rfl⟩
  obtain ⟨ke14, hke14⟩ : ∃ ξ : ℚ, ξ = ke11 - ke13 := ⟨_, rfl⟩
  have km14 : |ke14| ≤ (109/10 : ℚ) := by rw [hke14]; exact mag_sub km11 km13 (by norm_num)
  have kr14 : |kf14 - ke14| ≤ (420261/68719476736 : ℚ) := by rw [hkf14, hke14]; exact st_sub kr11 kr13 km11 km13 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact ⟨kr14, km14⟩

theorem knotM_error (c0 c1 c2 c3 D D' v h h' : ℚ) (mc0 : |c0| ≤ 16/5) (mc1 : |c1| ≤ 23/10)
    (mc2 : |c2| ≤ 7/2) (mc3 : |c3| ≤ 19/10) (mD : |D| ≤ 1) (rD : |D' - D| ≤ (47105/34359738368 : ℚ)) (mv : |v| ≤ 1)
    (mh : |h| ≤ 1) (rh : |h' - h| ≤ (3/16777216 : ℚ)) :
    |round32 (round32 (round32 (round32 c0 - round32 (round32 c1 * D')) - round32 (round32 c2 * v)) -
      round32 (round32 c3 * h')) - (((c0 - c1 * D) - c2 * v) - c3 * h)| ≤ (420261/68719476736 : ℚ) ∧
    |((c0 - c1 * D) - c2 * v) - c3 * h| ≤ (109/10 : ℚ) := by
  have kr0 : |c0 - c0| ≤ 0 := by simp
  have kr1 : |c1 - c1| ≤ 0 := by simp
  have kr2 : |c2 - c2| ≤ 0 := by simp
  have kr3 : |c3 - c3| ≤ 0 := by simp
  have kr4 : |v - v| ≤ 0 := by simp
  obtain ⟨kf5, hkf5⟩ : ∃ ξ : ℚ, ξ = round32 c0 := ⟨_, rfl⟩
  have kr5 : |kf5 - c0| ≤ (3277/17179869184 : ℚ) := by rw [hkf5]; exact st_round (Q := (16/5 : ℚ)) mc0 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf6, hkf6⟩ : ∃ ξ : ℚ, ξ = round32 c1 := ⟨_, rfl⟩
  have kr6 : |kf6 - c1| ≤ (9421/68719476736 : ℚ) := by rw [hkf6]; exact st_round (Q := (23/10 : ℚ)) mc1 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf7, hkf7⟩ : ∃ ξ : ℚ, ξ = round32 (kf6 * D') := ⟨_, rfl⟩
  obtain ⟨ke7, hke7⟩ : ∃ ξ : ℚ, ξ = c1 * D := ⟨_, rfl⟩
  have km7 : |ke7| ≤ (23/10 : ℚ) := by rw [hke7]; exact mag_mul mc1 mD (by norm_num)
  have kr7 : |kf7 - ke7| ≤ (235525/68719476736 : ℚ) := by rw [hkf7, hke7]; exact st_mul kr6 rD mc1 mD (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf8, hkf8⟩ : ∃ ξ : ℚ, ξ = round32 (kf5 - kf7) := ⟨_, rfl⟩
  obtain ⟨ke8, hke8⟩ : ∃ ξ : ℚ, ξ = c0 - ke7 := ⟨_, rfl⟩
  have km8 : |ke8| ≤ (11/2 : ℚ) := by rw [hke8]; exact mag_sub mc0 km7 (by norm_num)
  have kr8 : |kf8 - ke8| ≤ (135581/34359738368 : ℚ) := by rw [hkf8, hke8]; exact st_sub kr5 kr7 mc0 km7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf9, hkf9⟩ : ∃ ξ : ℚ, ξ = round32 c2 := ⟨_, rfl⟩
  have kr9 : |kf9 - c2| ≤ (14337/68719476736 : ℚ) := by rw [hkf9]; exact st_round (Q := (7/2 : ℚ)) mc2 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf10, hkf10⟩ : ∃ ξ : ℚ, ξ = round32 (kf9 * v) := ⟨_, rfl⟩
  obtain ⟨ke10, hke10⟩ : ∃ ξ : ℚ, ξ = c2 * v := ⟨_, rfl⟩
  have km10 : |ke10| ≤ (7/2 : ℚ) := by rw [hke10]; exact mag_mul mc2 mv (by norm_num)
  have kr10 : |kf10 - ke10| ≤ (14337/34359738368 : ℚ) := by rw [hkf10, hke10]; exact st_mul kr9 kr4 mc2 mv (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf11, hkf11⟩ : ∃ ξ : ℚ, ξ = round32 (kf8 - kf10) := ⟨_, rfl⟩
  obtain ⟨ke11, hke11⟩ : ∃ ξ : ℚ, ξ = ke8 - ke10 := ⟨_, rfl⟩
  have km11 : |ke11| ≤ (9 : ℚ) := by rw [hke11]; exact mag_sub km8 km10 (by norm_num)
  have kr11 : |kf11 - ke11| ≤ (336701/68719476736 : ℚ) := by rw [hkf11, hke11]; exact st_sub kr8 kr10 km8 km10 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf12, hkf12⟩ : ∃ ξ : ℚ, ξ = round32 c3 := ⟨_, rfl⟩
  have kr12 : |kf12 - c3| ≤ (7783/68719476736 : ℚ) := by rw [hkf12]; exact st_round (Q := (19/10 : ℚ)) mc3 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf13, hkf13⟩ : ∃ ξ : ℚ, ξ = round32 (kf12 * h') := ⟨_, rfl⟩
  obtain ⟨ke13, hke13⟩ : ∃ ξ : ℚ, ξ = c3 * h := ⟨_, rfl⟩
  have km13 : |ke13| ≤ (19/10 : ℚ) := by rw [hke13]; exact mag_mul mc3 mh (by norm_num)
  have kr13 : |kf13 - ke13| ≤ (38913/68719476736 : ℚ) := by rw [hkf13, hke13]; exact st_mul kr12 rh mc3 mh (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨kf14, hkf14⟩ : ∃ ξ : ℚ, ξ = round32 (kf11 - kf13) := ⟨_, rfl⟩
  obtain ⟨ke14, hke14⟩ : ∃ ξ : ℚ, ξ = ke11 - ke13 := ⟨_, rfl⟩
  have km14 : |ke14| ≤ (109/10 : ℚ) := by rw [hke14]; exact mag_sub km11 km13 (by norm_num)
  have kr14 : |kf14 - ke14| ≤ (420261/68719476736 : ℚ) := by rw [hkf14, hke14]; exact st_sub kr11 kr13 km11 km13 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact ⟨kr14, km14⟩

/-! ### Regression knots (`skin_profile.inc`) -/

/-- SPEC: EXT-004 skin, skin_profile.inc lbs_profile_knot (generated by gen_response.py from
skin_response.json): `c0 - c1 D ± c2 v - c3 h` in binary32, left to right. -/
def knot32 (j k : ℕ) (D v h : ℚ) : ℚ :=
  if j = 0 then
    (if k = 0 then round32 (round32 (round32 (round32 (1882975/1000000) - round32 (round32 (967556/1000000) * D)) + round32 (round32 (2193894/1000000) * v)) - round32 (round32 (1162641/1000000) * h)) else if k = 1 then round32 (round32 (round32 (round32 (434764/1000000) - round32 (round32 (4511/1000000) * D)) - round32 (round32 (390211/1000000) * v)) - round32 (round32 (57358/1000000) * h)) else round32 (round32 (round32 (round32 (14896/1000000) - round32 (round32 (48013/1000000) * D)) + round32 (round32 (99361/1000000) * v)) - round32 (round32 (11116/1000000) * h)))
  else if j = 1 then
    (if k = 0 then round32 (round32 (round32 (round32 (1814257/1000000) - round32 (round32 (875906/1000000) * D)) + round32 (round32 (2530051/1000000) * v)) - round32 (round32 (996710/1000000) * h)) else if k = 1 then round32 (round32 (round32 (round32 (505820/1000000) - round32 (round32 (170750/1000000) * D)) - round32 (round32 (812385/1000000) * v)) - round32 (round32 (221387/1000000) * h)) else round32 (round32 (round32 (round32 (800867/1000000) - round32 (round32 (378486/1000000) * D)) + round32 (round32 (415950/1000000) * v)) - round32 (round32 (425429/1000000) * h)))
  else if j = 2 then
    (if k = 0 then round32 (round32 (round32 (round32 (2083772/1000000) - round32 (round32 (1230982/1000000) * D)) + round32 (round32 (2314961/1000000) * v)) - round32 (round32 (1370039/1000000) * h)) else if k = 1 then round32 (round32 (round32 (round32 (1154968/1000000) - round32 (round32 (498897/1000000) * D)) + round32 (round32 (254336/1000000) * v)) - round32 (round32 (300839/1000000) * h)) else round32 (round32 (round32 (round32 (1357754/1000000) - round32 (round32 (648823/1000000) * D)) + round32 (round32 (807462/1000000) * v)) - round32 (round32 (541534/1000000) * h)))
  else
    (if k = 0 then round32 (round32 (round32 (round32 (3102067/1000000) - round32 (round32 (2235486/1000000) * D)) + round32 (round32 (3413423/1000000) * v)) - round32 (round32 (1899925/1000000) * h)) else if k = 1 then round32 (round32 (round32 (round32 (1667143/1000000) - round32 (round32 (758860/1000000) * D)) + round32 (round32 (279830/1000000) * v)) - round32 (round32 (345977/1000000) * h)) else round32 (round32 (round32 (round32 (1351323/1000000) - round32 (round32 (476507/1000000) * D)) + round32 (round32 (666180/1000000) * v)) - round32 (round32 (376772/1000000) * h)))

/-- SPEC: EXT-004 skin, the exact regression knots with the decimal constants of skin_profile.inc. -/
def knotQ (j k : ℕ) (D v h : ℚ) : ℚ :=
  if j = 0 then
    (if k = 0 then (((1882975/1000000) - (967556/1000000) * D) + (2193894/1000000) * v) - (1162641/1000000) * h else if k = 1 then (((434764/1000000) - (4511/1000000) * D) - (390211/1000000) * v) - (57358/1000000) * h else (((14896/1000000) - (48013/1000000) * D) + (99361/1000000) * v) - (11116/1000000) * h)
  else if j = 1 then
    (if k = 0 then (((1814257/1000000) - (875906/1000000) * D) + (2530051/1000000) * v) - (996710/1000000) * h else if k = 1 then (((505820/1000000) - (170750/1000000) * D) - (812385/1000000) * v) - (221387/1000000) * h else (((800867/1000000) - (378486/1000000) * D) + (415950/1000000) * v) - (425429/1000000) * h)
  else if j = 2 then
    (if k = 0 then (((2083772/1000000) - (1230982/1000000) * D) + (2314961/1000000) * v) - (1370039/1000000) * h else if k = 1 then (((1154968/1000000) - (498897/1000000) * D) + (254336/1000000) * v) - (300839/1000000) * h else (((1357754/1000000) - (648823/1000000) * D) + (807462/1000000) * v) - (541534/1000000) * h)
  else
    (if k = 0 then (((3102067/1000000) - (2235486/1000000) * D) + (3413423/1000000) * v) - (1899925/1000000) * h else if k = 1 then (((1667143/1000000) - (758860/1000000) * D) + (279830/1000000) * v) - (345977/1000000) * h else (((1351323/1000000) - (476507/1000000) * D) + (666180/1000000) * v) - (376772/1000000) * h)

theorem knot32_error (j k : ℕ) {D D' v h h' : ℚ} (mD : |D| ≤ 1) (rD : |D' - D| ≤ (47105/34359738368 : ℚ))
    (mv : |v| ≤ 1) (mh : |h| ≤ 1) (rh : |h' - h| ≤ (3/16777216 : ℚ)) :
    |knot32 j k D' v h' - knotQ j k D v h| ≤ (420261/68719476736 : ℚ) ∧ |knotQ j k D v h| ≤ (109/10 : ℚ) := by
  unfold knot32 knotQ
  split_ifs
  · exact knotP_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotM_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotP_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotP_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotM_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotP_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotP_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotP_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotP_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotP_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotP_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh
  · exact knotP_error _ _ _ _ D D' v h h' (by norm_num) (by norm_num) (by norm_num) (by norm_num) mD rD mv mh rh

/-- SPEC: EXT-004 skin, skin.h lbs_skin_profile: the knot interval `j` from the clamped roughness,
with the binary32 thresholds `0.2f`, `0.4f`. -/
def jOf (r : ℚ) : ℕ := if r < round32 (1/5) then 0 else if r < round32 (2/5) then 1 else 2

/-- SPEC: EXT-004 skin, skin.h lbs_skin_profile:
`t = lbs_skin_c01(j == 2 ? (r - 0.4f) / 0.3f : (r - 0.2f * j) * 5.0f)`. -/
def t32 (r : ℚ) : ℚ :=
  clamp01Q (if jOf r = 2 then round32 (round32 (r - round32 (2/5)) / round32 (3/10))
    else round32 (round32 (r - round32 (round32 (1/5) * (jOf r : ℚ))) * 5))

/-- SPEC: EXT-004 skin, the exact interpolation weight on the same knot interval. -/
def tQ (r : ℚ) : ℚ :=
  clamp01Q (if jOf r = 2 then (r - 2/5) / (3/10) else (r - 1/5 * (jOf r : ℚ)) * 5)

theorem t01_error (r j : ℚ) (mr : |r| ≤ 1) (mj : |j| ≤ 1) :
    |round32 (round32 (r - round32 (round32 (1/5) * j)) * 5) - (r - 1/5 * j) * 5| ≤ (57357/68719476736 : ℚ) := by
  have tr0 : |r - r| ≤ 0 := by simp
  have tr1 : |(j : ℚ) - (j : ℚ)| ≤ 0 := by simp
  have tr2 : |(5 : ℚ) - (5 : ℚ)| ≤ 0 := by simp
  have tm2 : |(5 : ℚ)| ≤ (5 : ℚ) := by norm_num
  obtain ⟨tf3, htf3⟩ : ∃ ξ : ℚ, ξ = round32 (1/5 : ℚ) := ⟨_, rfl⟩
  have tr3 : |tf3 - (1/5 : ℚ)| ≤ (205/17179869184 : ℚ) := by rw [htf3]; exact st_const (1/5 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have tm3 : |(1/5 : ℚ)| ≤ (1/5 : ℚ) := by norm_num
  obtain ⟨tf4, htf4⟩ : ∃ ξ : ℚ, ξ = round32 (tf3 * (j : ℚ)) := ⟨_, rfl⟩
  obtain ⟨te4, hte4⟩ : ∃ ξ : ℚ, ξ = (1/5 : ℚ) * (j : ℚ) := ⟨_, rfl⟩
  have tm4 : |te4| ≤ (1/5 : ℚ) := by rw [hte4]; exact mag_mul tm3 mj (by norm_num)
  have tr4 : |tf4 - te4| ≤ (205/8589934592 : ℚ) := by rw [htf4, hte4]; exact st_mul tr3 tr1 tm3 mj (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨tf5, htf5⟩ : ∃ ξ : ℚ, ξ = round32 (r - tf4) := ⟨_, rfl⟩
  obtain ⟨te5, hte5⟩ : ∃ ξ : ℚ, ξ = r - te4 := ⟨_, rfl⟩
  have tm5 : |te5| ≤ (6/5 : ℚ) := by rw [hte5]; exact mag_sub mr tm4 (by norm_num)
  have tr5 : |tf5 - te5| ≤ (1639/17179869184 : ℚ) := by rw [htf5, hte5]; exact st_sub tr0 tr4 mr tm4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨tf6, htf6⟩ : ∃ ξ : ℚ, ξ = round32 (tf5 * (5 : ℚ)) := ⟨_, rfl⟩
  obtain ⟨te6, hte6⟩ : ∃ ξ : ℚ, ξ = te5 * (5 : ℚ) := ⟨_, rfl⟩
  have tm6 : |te6| ≤ (6 : ℚ) := by rw [hte6]; exact mag_mul tm5 tm2 (by norm_num)
  have tr6 : |tf6 - te6| ≤ (57357/68719476736 : ℚ) := by rw [htf6, hte6]; exact st_mul tr5 tr2 tm5 tm2 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact tr6

theorem t2_error (r : ℚ) (mr : |r| ≤ 1) :
    |round32 (round32 (r - round32 (2/5)) / round32 (3/10)) - (r - 2/5) / (3/10)| ≤ (62813/68719476736 : ℚ) := by
  have ur0 : |r - r| ≤ 0 := by simp
  obtain ⟨uf1, huf1⟩ : ∃ ξ : ℚ, ξ = round32 (2/5 : ℚ) := ⟨_, rfl⟩
  have ur1 : |uf1 - (2/5 : ℚ)| ≤ (1639/68719476736 : ℚ) := by rw [huf1]; exact st_const (2/5 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have um1 : |(2/5 : ℚ)| ≤ (2/5 : ℚ) := by norm_num
  obtain ⟨uf2, huf2⟩ : ∃ ξ : ℚ, ξ = round32 (r - uf1) := ⟨_, rfl⟩
  obtain ⟨ue2, hue2⟩ : ∃ ξ : ℚ, ξ = r - (2/5 : ℚ) := ⟨_, rfl⟩
  have um2 : |ue2| ≤ (7/5 : ℚ) := by rw [hue2]; exact mag_sub mr um1 (by norm_num)
  have ur2 : |uf2 - ue2| ≤ (3687/34359738368 : ℚ) := by rw [huf2, hue2]; exact st_sub ur0 ur1 mr um1 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨uf3, huf3⟩ : ∃ ξ : ℚ, ξ = round32 (3/10 : ℚ) := ⟨_, rfl⟩
  have ur3 : |uf3 - (3/10 : ℚ)| ≤ (1229/68719476736 : ℚ) := by rw [huf3]; exact st_const (3/10 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have um3 : |(3/10 : ℚ)| ≤ (3/10 : ℚ) := by norm_num
  have ulo4 : (3/10 : ℚ) ≤ |(3/10 : ℚ)| := by norm_num
  obtain ⟨uf5, huf5⟩ : ∃ ξ : ℚ, ξ = round32 (uf2 / uf3) := ⟨_, rfl⟩
  obtain ⟨ue5, hue5⟩ : ∃ ξ : ℚ, ξ = ue2 / (3/10 : ℚ) := ⟨_, rfl⟩
  have um5 : |ue5| ≤ (4667/1000 : ℚ) := by rw [hue5]; exact mag_div um2 ulo4 (by norm_num) (by norm_num)
  have ur5 : |uf5 - ue5| ≤ (62813/68719476736 : ℚ) := by rw [huf5, hue5]; exact st_div ur2 ur3 um2 ulo4 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact ur5

theorem jOf_le (r : ℚ) : jOf r ≤ 2 := by unfold jOf; split_ifs <;> omega

theorem t32_error (r : ℚ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : |t32 r - tQ r| ≤ (62813/68719476736 : ℚ) := by
  have mr : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  unfold t32 tQ
  split_ifs with h
  · exact (clamp01Q_lipschitz _ _).trans ((t2_error r mr).trans (by norm_num))
  · have hj : jOf r ≤ 1 := by have := jOf_le r; omega
    have mj : |(jOf r : ℚ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hj
    exact (clamp01Q_lipschitz _ _).trans ((t01_error r _ mr mj).trans (by norm_num))

theorem clamp01Q_abs (x : ℚ) : |clamp01Q x| ≤ 1 := by
  have h0 : 0 ≤ clamp01Q x := by unfold clamp01Q; exact le_max_left _ _
  rw [abs_of_nonneg h0]; exact clamp01Q_le_one _

theorem tQ_mem (r : ℚ) : |tQ r| ≤ 1 := by
  unfold tQ; exact clamp01Q_abs _

theorem interp_error (lo lo' hi hi' t t' : ℚ) (mlo : |lo| ≤ (109/10 : ℚ)) (rlo : |lo' - lo| ≤ (420261/68719476736 : ℚ))
    (mhi : |hi| ≤ (109/10 : ℚ)) (rhi : |hi' - hi| ≤ (420261/68719476736 : ℚ)) (mt : |t| ≤ 1) (rt : |t' - t| ≤ (62813/68719476736 : ℚ)) :
    |round32 (lo' + round32 (t' * round32 (hi' - lo'))) - (lo + t * (hi - lo))| ≤ (2942635/68719476736 : ℚ) := by
  obtain ⟨cf0, hcf0⟩ : ∃ ξ : ℚ, ξ = round32 (hi' - lo') := ⟨_, rfl⟩
  obtain ⟨ce0, hce0⟩ : ∃ ξ : ℚ, ξ = hi - lo := ⟨_, rfl⟩
  have cm0 : |ce0| ≤ (109/5 : ℚ) := by rw [hce0]; exact mag_sub mhi mlo (by norm_num)
  have cr0 : |cf0 - ce0| ≤ (929815/68719476736 : ℚ) := by rw [hcf0, hce0]; exact st_sub rhi rlo mhi mlo (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cf1, hcf1⟩ : ∃ ξ : ℚ, ξ = round32 (t' * cf0) := ⟨_, rfl⟩
  obtain ⟨ce1, hce1⟩ : ∃ ξ : ℚ, ξ = t * ce0 := ⟨_, rfl⟩
  have cm1 : |ce1| ≤ (109/5 : ℚ) := by rw [hce1]; exact mag_mul mt cm0 (by norm_num)
  have cr1 : |cf1 - ce1| ≤ (1194217/34359738368 : ℚ) := by rw [hcf1, hce1]; exact st_mul rt cr0 mt cm0 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cf2, hcf2⟩ : ∃ ξ : ℚ, ξ = round32 (lo' + cf1) := ⟨_, rfl⟩
  obtain ⟨ce2, hce2⟩ : ∃ ξ : ℚ, ξ = lo + ce1 := ⟨_, rfl⟩
  have cm2 : |ce2| ≤ (327/10 : ℚ) := by rw [hce2]; exact mag_add mlo cm1 (by norm_num)
  have cr2 : |cf2 - ce2| ≤ (2942635/68719476736 : ℚ) := by rw [hcf2, hce2]; exact st_add rlo cr1 mlo cm1 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact cr2

/-- SPEC: EXT-004 skin, skin.h lbs_skin_coef: `fminf(3.5f, fmaxf(0.01f, lo + t * (hi - lo)))`. -/
def coef32 (lo hi t : ℚ) : ℚ :=
  min (7/2) (max (round32 (1/100)) (round32 (lo + round32 (t * round32 (hi - lo)))))

theorem coef32_mem (lo hi t : ℚ) : 0 ≤ coef32 lo hi t ∧ coef32 lo hi t ≤ 7/2 := by
  unfold coef32
  have h0 : 0 ≤ round32 (1/100) := round32_nonneg (by norm_num) (by norm_num)
  exact ⟨le_min (by norm_num) (le_max_of_le_left h0), min_le_left _ _⟩

/-- One compiled coefficient is within `(2942635/68719476736 : ℚ)` (about 4.3e-5) of `coefficient` at the exact
knots and weight. -/
theorem coef32_error (j k : ℕ) {D D' v h h' t t' : ℚ} (mD : |D| ≤ 1) (rD : |D' - D| ≤ (47105/34359738368 : ℚ))
    (mv : |v| ≤ 1) (mh : |h| ≤ 1) (rh : |h' - h| ≤ (3/16777216 : ℚ)) (mt : |t| ≤ 1)
    (rt : |t' - t| ≤ (62813/68719476736 : ℚ)) :
    |coef32 (knot32 j k D' v h') (knot32 (j + 1) k D' v h') t' -
      coefficient (knotQ j k D v h) (knotQ (j + 1) k D v h) t| ≤ (2942635/68719476736 : ℚ) := by
  obtain ⟨rlo, mlo⟩ := knot32_error j k mD rD mv mh rh
  obtain ⟨rhi, mhi⟩ := knot32_error (j + 1) k mD rD mv mh rh
  have ri := interp_error _ _ _ _ _ _ mlo rlo mhi rhi mt rt
  have rc : |round32 (1/100) - (1/100 : ℚ)| ≤ (2942635/68719476736 : ℚ) :=
    st_const _ (by norm_num) (by norm_num [u32q, eta32q, pow2])
  unfold coef32 coefficient
  exact err_min (by simp : |(7/2 : ℚ) - 7/2| ≤ 0) (err_max rc ri le_rfl (by norm_num))
    (by norm_num) le_rfl

/-! ### Anchoring is Lipschitz in its coefficients -/

theorem numC_lip {b c g b' c' g' x ε : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hb : |b' - b| ≤ ε)
    (hc : |c' - c| ≤ ε) (hg : |g' - g| ≤ ε) : |numC b' c' g' x - numC b c g x| ≤ ε := by
  unfold numC
  dsimp only
  have h20 : 0 ≤ x * x := by positivity
  have h2 : x * x ≤ 1 := by nlinarith
  have h4 : x * x * (x * x) ≤ x * x := by nlinarith
  have h40 : 0 ≤ x * x * (x * x) := by positivity
  have h8 : x * x * (x * x) * (x * x * (x * x)) ≤ x * x * (x * x) := by nlinarith
  have h10 : x * x * (x * x) * (x * x * (x * x)) * (x * x) ≤ x * x * (x * x) := by nlinarith
  have h100 : 0 ≤ x * x * (x * x) * (x * x * (x * x)) * (x * x) := by positivity
  set w2 := x * x - x * x * (x * x)
  set w3 := x * x * (x * x) - x * x * (x * x) * (x * x * (x * x)) * (x * x)
  set w4 := x * x * (x * x) * (x * x * (x * x)) * (x * x)
  have hw2 : 0 ≤ w2 := by simp only [w2]; linarith
  have hw3 : 0 ≤ w3 := by simp only [w3]; linarith
  have hs : w2 + w3 + w4 ≤ 1 := by simp only [w2, w3, w4]; linarith
  have e : (1 - x * x) + b' * w2 + c' * w3 + g' * w4 - ((1 - x * x) + b * w2 + c * w3 + g * w4) =
      (b' - b) * w2 + (c' - c) * w3 + (g' - g) * w4 := by ring
  rw [e]
  have t1 : |(b' - b) * w2| ≤ ε * w2 := by rw [abs_mul, abs_of_nonneg hw2]; exact mul_le_mul_of_nonneg_right hb hw2
  have t2 : |(c' - c) * w3| ≤ ε * w3 := by rw [abs_mul, abs_of_nonneg hw3]; exact mul_le_mul_of_nonneg_right hc hw3
  have t3 : |(g' - g) * w4| ≤ ε * w4 := by rw [abs_mul, abs_of_nonneg h100]; exact mul_le_mul_of_nonneg_right hg h100
  have hε : 0 ≤ ε := (abs_nonneg _).trans hb
  calc _ ≤ |(b' - b) * w2 + (c' - c) * w3| + |(g' - g) * w4| := abs_add_le _ _
    _ ≤ |(b' - b) * w2| + |(c' - c) * w3| + |(g' - g) * w4| := by
        linarith [abs_add_le ((b' - b) * w2) ((c' - c) * w3)]
    _ ≤ ε * (w2 + w3 + w4) := by linarith
    _ ≤ ε := by nlinarith

theorem anchored_eq (b c g mi mo : ℚ) (hN : normalizer b c g ≠ 0) :
    anchored b c g mi mo =
      normalGain * (numC b c g (1 - mi) * numC b c g (1 - mo)) / normalizer b c g := by
  unfold anchored
  rw [profile_eq, profile_eq]
  field_simp

theorem quot_lip {P P' N N' ε : ℚ} (hε : 0 ≤ ε) (hN : 5/6 ≤ N) (hN' : 5/6 ≤ N') (hP : |P| ≤ 49/4)
    (hPP : |P' - P| ≤ 7 * ε) (hNN : |N' - N| ≤ ε / 6) : |P' / N' - P / N| ≤ 12 * ε := by
  have hN0 : 0 < N := by linarith
  have hN0' : 0 < N' := by linarith
  have e : P' / N' - P / N = (P' - P) / N' + P * (N - N') / (N * N') := by field_simp; ring
  rw [e]
  have a1 : |(P' - P) / N'| ≤ 7 * ε * (6/5) := by
    rw [abs_div, abs_of_pos hN0', div_le_iff₀ hN0']; nlinarith
  have a2 : |P * (N - N') / (N * N')| ≤ 49/4 * (ε / 6) * (36/25) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hN0 hN0'), div_le_iff₀ (mul_pos hN0 hN0'),
      abs_sub_comm]
    have hNN' : 25/36 ≤ N * N' := by nlinarith
    have := mul_le_mul hP hNN (abs_nonneg _) (by norm_num)
    nlinarith
  calc _ ≤ |(P' - P) / N'| + |P * (N - N') / (N * N')| := abs_add_le _ _
    _ ≤ 12 * ε := by nlinarith

/-- The anchoring moves by at most `13 ε` when each coefficient in `[0, 7/2]` moves by `ε`. -/
theorem anchored_lipschitz {b c g b' c' g' mi mo ε : ℚ} (hb0 : 0 ≤ b) (hb1 : b ≤ 7/2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 7/2) (hg0 : 0 ≤ g) (hg1 : g ≤ 7/2) (hb0' : 0 ≤ b') (hb1' : b' ≤ 7/2)
    (hc0' : 0 ≤ c') (hc1' : c' ≤ 7/2) (hg0' : 0 ≤ g') (hg1' : g' ≤ 7/2) (hmi0 : 0 ≤ mi)
    (hmi1 : mi ≤ 1) (hmo0 : 0 ≤ mo) (hmo1 : mo ≤ 1) (hb : |b' - b| ≤ ε) (hc : |c' - c| ≤ ε)
    (hg : |g' - g| ≤ ε) :
    |anchored b' c' g' mi mo - anchored b c g mi mo| ≤ 13 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hb
  have hN := normalizer_ge hb0 hc0 hg0
  have hN' := normalizer_ge hb0' hc0' hg0'
  rw [anchored_eq _ _ _ _ _ (by linarith), anchored_eq _ _ _ _ _ (by linarith)]
  have ni := numC_mem (x := 1 - mi) hb0 hb1 hc0 hc1 hg0 hg1 (by linarith) (by linarith)
  have no := numC_mem (x := 1 - mo) hb0 hb1 hc0 hc1 hg0 hg1 (by linarith) (by linarith)
  have no' := numC_mem (x := 1 - mo) hb0' hb1' hc0' hc1' hg0' hg1' (by linarith) (by linarith)
  have li := numC_lip (x := 1 - mi) (by linarith) (by linarith) hb hc hg
  have lo := numC_lip (x := 1 - mo) (by linarith) (by linarith) hb hc hg
  have hP : |numC b c g (1 - mi) * numC b c g (1 - mo)| ≤ 49/4 := by
    rw [abs_of_nonneg (mul_nonneg ni.1 no.1)]; nlinarith
  have hPP : |numC b' c' g' (1 - mi) * numC b' c' g' (1 - mo) -
      numC b c g (1 - mi) * numC b c g (1 - mo)| ≤ 7 * ε := by
    have e : numC b' c' g' (1 - mi) * numC b' c' g' (1 - mo) -
        numC b c g (1 - mi) * numC b c g (1 - mo) =
        (numC b' c' g' (1 - mi) - numC b c g (1 - mi)) * numC b' c' g' (1 - mo) +
        numC b c g (1 - mi) * (numC b' c' g' (1 - mo) - numC b c g (1 - mo)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg no'.1, abs_of_nonneg ni.1]
    nlinarith [mul_le_mul li no'.2 no'.1 hε, mul_le_mul ni.2 lo (abs_nonneg _) (by norm_num)]
  have hNN : |normalizer b' c' g' - normalizer b c g| ≤ ε / 6 := by
    unfold normalizer
    have e : 5/6 + b'/10 + c' * (17/330) + g'/66 - (5/6 + b/10 + c * (17/330) + g/66) =
        (b' - b) / 10 + (c' - c) * (17/330) + (g' - g) / 66 := by ring
    rw [e]
    have := abs_add_le ((b' - b) / 10 + (c' - c) * (17/330)) ((g' - g) / 66)
    have := abs_add_le ((b' - b) / 10) ((c' - c) * (17/330))
    rw [abs_div, abs_mul, abs_div] at *
    norm_num at *
    linarith
  have q := quot_lip hε hN hN' hP hPP hNN
  have e : normalGain * (numC b' c' g' (1 - mi) * numC b' c' g' (1 - mo)) / normalizer b' c' g' -
      normalGain * (numC b c g (1 - mi) * numC b c g (1 - mo)) / normalizer b c g =
      normalGain * (numC b' c' g' (1 - mi) * numC b' c' g' (1 - mo) / normalizer b' c' g' -
        numC b c g (1 - mi) * numC b c g (1 - mo) / normalizer b c g) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num [normalGain] : (0:ℚ) < normalGain)]
  have h1 := mul_le_mul_of_nonneg_left q (by norm_num [normalGain] : (0:ℚ) ≤ normalGain)
  have h2 : normalGain * (12 * ε) ≤ 13 * ε := by unfold normalGain; nlinarith
  linarith

/-! ### The whole compiled profile -/

/-- SPEC: EXT-004 skin, skin.h lbs_skin_profile for `rho > 0`, a clamped roughness `r` and cosines
in `[0, 1]`: the regression, the coefficients and the anchoring in binary32. -/
def profile32 (τ v ρ r mi mo : ℚ) : ℚ :=
  let D := dermD32 τ v ρ
  let h := h32 τ
  let j := jOf r
  let t := t32 r
  anchored32 (coef32 (knot32 j 0 D v h) (knot32 (j + 1) 0 D v h) t)
    (coef32 (knot32 j 1 D v h) (knot32 (j + 1) 1 D v h) t)
    (coef32 (knot32 j 2 D v h) (knot32 (j + 1) 2 D v h) t) mi mo

/-- SPEC: EXT-004 skin, the exact profile: the exact regression on the same knot interval, the
clamped coefficients and the exact anchoring. -/
def profileQ (τ v ρ r mi mo : ℚ) : ℚ :=
  let D := dermDQ τ v ρ
  let h := τ / (1 + τ)
  let j := jOf r
  let t := tQ r
  anchored (coefficient (knotQ j 0 D v h) (knotQ (j + 1) 0 D v h) t)
    (coefficient (knotQ j 1 D v h) (knotQ (j + 1) 1 D v h) t)
    (coefficient (knotQ j 2 D v h) (knotQ (j + 1) 2 D v h) t) mi mo

/-- The compiled `lbs_skin_profile` is within `(14209/16777216 : ℚ)` (about 8.5e-4 absolute) of the exact
profile for `τ ∈ [0, 1000]`, `v ∈ [0, 1]`, `ρ ≥ 2⁻⁶⁰`, a clamped roughness and cosines in [0, 1]. -/
theorem profile32_error (τ v ρ r mi mo : ℚ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1000) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hρ : (1 / 2 ^ 60 : ℚ) ≤ ρ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hmi0 : 0 ≤ mi)
    (hmi1 : mi ≤ 1) (hmo0 : 0 ≤ mo) (hmo1 : mo ≤ 1) :
    |profile32 τ v ρ r mi mo - profileQ τ v ρ r mi mo| ≤ (14209/16777216 : ℚ) := by
  have rD : |dermD32 τ v ρ - dermDQ τ v ρ| ≤ (47105/34359738368 : ℚ) :=
    (dermD32_error τ v ρ hτ0 hτ1 hv0 hv1 hρ).trans (by norm_num)
  have mD : |dermDQ τ v ρ| ≤ 1 := by
    unfold dermDQ; split_ifs
    · exact clamp01Q_abs _
    · simp
  have mv : |v| ≤ 1 := abs_le.mpr ⟨by linarith, hv1⟩
  have hm := h_mem hτ0
  have mh : |τ / (1 + τ)| ≤ 1 := abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  have rh := h32_error τ hτ0 hτ1
  have rt := t32_error r hr0 hr1
  have mt := tQ_mem r
  have e0 := coef32_error (jOf r) 0 mD rD mv mh rh mt rt
  have e1 := coef32_error (jOf r) 1 mD rD mv mh rh mt rt
  have e2 := coef32_error (jOf r) 2 mD rD mv mh rh mt rt
  have m0 := coef32_mem (knot32 (jOf r) 0 (dermD32 τ v ρ) v (h32 τ))
    (knot32 (jOf r + 1) 0 (dermD32 τ v ρ) v (h32 τ)) (t32 r)
  have m1 := coef32_mem (knot32 (jOf r) 1 (dermD32 τ v ρ) v (h32 τ))
    (knot32 (jOf r + 1) 1 (dermD32 τ v ρ) v (h32 τ)) (t32 r)
  have m2 := coef32_mem (knot32 (jOf r) 2 (dermD32 τ v ρ) v (h32 τ))
    (knot32 (jOf r + 1) 2 (dermD32 τ v ρ) v (h32 τ)) (t32 r)
  have q0 := Set.mem_Icc.mp <| coefficient_mem (knotQ (jOf r) 0 (dermDQ τ v ρ) v (τ / (1 + τ)))
    (knotQ (jOf r + 1) 0 (dermDQ τ v ρ) v (τ / (1 + τ))) (tQ r)
  have q1 := Set.mem_Icc.mp <| coefficient_mem (knotQ (jOf r) 1 (dermDQ τ v ρ) v (τ / (1 + τ)))
    (knotQ (jOf r + 1) 1 (dermDQ τ v ρ) v (τ / (1 + τ))) (tQ r)
  have q2 := Set.mem_Icc.mp <| coefficient_mem (knotQ (jOf r) 2 (dermDQ τ v ρ) v (τ / (1 + τ)))
    (knotQ (jOf r + 1) 2 (dermDQ τ v ρ) v (τ / (1 + τ))) (tQ r)
  have ra := anchored32_error _ _ _ mi mo m0.1 m0.2 m1.1 m1.2 m2.1 m2.2 hmi0 hmi1 hmo0 hmo1
  have rl := anchored_lipschitz (by linarith [q0.1]) q0.2 (by linarith [q1.1]) q1.2
    (by linarith [q2.1]) q2.2 m0.1 m0.2 m1.1 m1.2 m2.1 m2.2 hmi0 hmi1 hmo0 hmo1 e0 e1 e2
  simp only [profile32, profileQ]
  exact ((abs_sub_le _ _ _).trans (add_le_add ra rl)).trans (by norm_num)

end MtlxSpec.LightBsdfSkinCompiled
