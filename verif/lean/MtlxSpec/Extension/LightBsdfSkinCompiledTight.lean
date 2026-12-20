import MtlxSpec.Extension.LightBsdfSkinCompiledProfile

/-!
EXT-SUPPORT: EXT-004 — tighter binary32 bounds for the compiled skin strip, coat and profile.

`prev32_error` in `LightBsdfSkinCompiled` bounds the recomputed guard pass with interval magnitudes
over the whole square `α, μ ∈ [0, 1]`, where the Schlick endpoint's denominator
`1 + scale / (μ + 0.087)` reaches about 98 and an absolute chain loses three orders of magnitude.
Here the endpoints are bounded in the mixed relative/absolute form of
`LightBsdfSkinCompiledProfile` on the guard's own cosines `μ ≤ 11/128`, the guard term `9 - 512 μ`
is split at `μ = 1/50` (above it the raw endpoint always wins the `max`), and the strip and coat
bounds are re-derived from the result. The whole-profile bound is re-derived with the knot spans of
each roughness interval (`knotQ_span`, at most 11/5) instead of interval sums. No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.LightBsdfSkinCompiled

open MtlxSpec.LightBsdf MtlxSpec.Binary32 MtlxSpec.LightBsdfSkinResponse MtlxSpec.LightBsdfSkin

set_option maxHeartbeats 4000000

/-- A mixed error on a value at least `m > 0` folds into a relative one. -/
theorem rm_fold_m {y' Y e a m : ℚ} (hy : |y' - Y| ≤ e * Y + a) (hY : m ≤ Y) (hm : 0 < m)
    (ha : 0 ≤ a) (b : ℚ) (hb : e + a / m ≤ b) : |y' - Y| ≤ b * Y := by
  have h1 : a ≤ a / m * Y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]; exact mul_le_mul_of_nonneg_left hY ha
  have hY0 : 0 ≤ Y := by linarith
  have h2 : (e + a / m) * Y ≤ b * Y := mul_le_mul_of_nonneg_right hb hY0
  nlinarith

/-- Division by a computed value with a relative error, at least `m > 0`. -/
theorem rm_div_pos {x' X y' Y e1 a1 b m : ℚ} (hx : |x' - X| ≤ e1 * X + a1) (hy : |y' - Y| ≤ b * Y)
    (hX : 0 ≤ X) (hY : m ≤ Y) (hm : 0 < m) (_hb0 : 0 ≤ b) (hb : b < 1) (ha1 : 0 ≤ a1)
    (_he1 : 0 ≤ e1) :
    |x' / y' - X / Y| ≤ (e1 + b) / (1 - b) * (X / Y) + a1 / ((1 - b) * m) := by
  have hY0 : 0 < Y := lt_of_lt_of_le hm hY
  have h1b : 0 < 1 - b := by linarith
  have hy' : (1 - b) * Y ≤ y' := by
    have := neg_abs_le (y' - Y); nlinarith
  have hy0 : 0 < y' := lt_of_lt_of_le (by positivity) hy'
  have hs : x' / y' - X / Y = ((x' - X) * Y - X * (y' - Y)) / (y' * Y) := by
    field_simp; ring
  have hn : |(x' - X) * Y - X * (y' - Y)| ≤ (e1 * X + a1) * Y + X * (b * Y) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hY0]; exact mul_le_mul_of_nonneg_right hx hY0.le
    · rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left hy hX
  have hd : (1 - b) * Y * Y ≤ y' * Y := mul_le_mul_of_nonneg_right hy' hY0.le
  have hd0 : 0 < (1 - b) * Y * Y := by positivity
  rw [hs, abs_div, abs_of_pos (mul_pos hy0 hY0)]
  calc |(x' - X) * Y - X * (y' - Y)| / (y' * Y)
      ≤ |(x' - X) * Y - X * (y' - Y)| / ((1 - b) * Y * Y) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hd0 hd
    _ ≤ ((e1 * X + a1) * Y + X * (b * Y)) / ((1 - b) * Y * Y) :=
        div_le_div_of_nonneg_right hn hd0.le
    _ = (e1 + b) / (1 - b) * (X / Y) + a1 / ((1 - b) * Y) := by
        field_simp; ring
    _ ≤ (e1 + b) / (1 - b) * (X / Y) + a1 / ((1 - b) * m) := by
        gcongr

/-- The rough-term input `t = max 0 (α - 0.28f)` of `lb_a_raw` in mixed form. -/
theorem tRaw_rm (α : ℚ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    |max 0 (round32 (α - round32 (7/25))) - max 0 (α - 7/25)| ≤
      u32q * max 0 (α - 7/25) + (5/8 : ℚ) * u32q := by
  have hu : u32q = 1 / 16777216 := by unfold u32q pow2; norm_num
  have he : eta32q = 1 / 2 ^ 150 := by unfold eta32q pow2; norm_num
  have hc := round32_error (7/25 : ℚ) (lt_maxMag (by norm_num))
  rw [abs_of_pos (by norm_num : (0:ℚ) < 7/25), hu, he] at hc
  have hc' := abs_le.mp hc
  have hx := round32_error (α - round32 (7/25)) (lt_maxMag (by
    rw [abs_le]; constructor <;> linarith [hc'.1, hc'.2]))
  rw [hu, he] at hx
  refine (max0_lipschitz _ _).trans ?_
  rw [hu]
  have hm := le_max_right 0 (α - 7/25)
  have hm0 := le_max_left 0 (α - 7/25)
  have ha : |α - round32 (7/25)| ≤ max 0 (α - 7/25) + 7/25 + (1 / 16777216 * (7/25) + 1 / 2 ^ 150) := by
    rw [abs_le]; constructor <;> linarith [hc'.1, hc'.2]
  have hx' := abs_le.mp hx
  rw [abs_le]; constructor <;> linarith [hc'.1, hc'.2, hx'.1, hx'.2]

/-- `max 0 (round32 x')` against `max 0 x` for `x ∈ [-100, 1]`, whatever the sign of `x'`. -/
theorem max0_round_near {x' x E : ℚ} (h : |x' - x| ≤ E) (hx : x ≤ 1) (hxl : -100 ≤ x)
    (hE0 : 0 ≤ E) (hE : E ≤ 1) :
    |max 0 (round32 x') - max 0 x| ≤ E + u32q * (1 + E) + eta32q := by
  have hu : u32q = 1 / 16777216 := by unfold u32q pow2; norm_num
  have he : 0 ≤ eta32q := by unfold eta32q pow2; norm_num
  have h' := abs_le.mp h
  have hr := round32_error x' (lt_maxMag (abs_le.mpr ⟨by linarith, by linarith⟩))
  rcases le_total x' 0 with hn | hp
  · rw [abs_of_nonpos hn] at hr
    have hr' := abs_le.mp hr
    have a1 : max 0 (round32 x') ≤ eta32q := max_le he (by rw [hu] at hr'; nlinarith [hr'.2])
    have a2 : max 0 x ≤ E := max_le hE0 (by linarith)
    have b1 := le_max_left 0 (round32 x')
    have b2 := le_max_left 0 x
    rw [abs_le]; constructor <;> nlinarith [u32q_nonneg]
  · rw [abs_of_nonneg hp] at hr
    refine (max0_lipschitz _ _).trans ?_
    have hr' := abs_le.mp hr
    have : u32q * x' ≤ u32q * (1 + E) := mul_le_mul_of_nonneg_left (by linarith) u32q_nonneg
    rw [abs_le]; constructor <;> linarith

theorem bCornerQ_ge (α μ : ℚ) (hα0 : 0 ≤ α) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    17/1000 ≤ bCornerQ μ α μ := by
  unfold bCornerQ
  have h1 : 0 ≤ 1 - μ := by linarith
  have h2 : 0 ≤ 29/25 * (1 - μ) ^ 5 / (1 + (37/50 * α + 77/10 * α ^ 2) / (μ + 87/1000)) :=
    div_nonneg (by positivity) (by positivity)
  have h3 : 0 ≤ 11/250 * (1 - μ) := by positivity
  have h4 : 0 ≤ 61/500 * (1 - μ) ^ 2 := by positivity
  linarith

/-- The guard `9 - 512 μ` against its binary32 form: within 31 u for `μ ≤ 1/50`, and below the raw
endpoint for `μ > 1/50`; with `max0_round_near` this bounds the recomputed pass by the raw error. -/
theorem prev_core {R' R μ ER : ℚ} (hR : |R' - R| ≤ ER) (hR0 : 17/1000 ≤ R) (hR1 : R ≤ 1343/1000)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 11/128) (hER0 : 0 ≤ ER) (hER : ER ≤ 1/100) :
    |max 0 (round32 (1 - max (round32 (9 - round32 (512 * μ))) R')) -
      max 0 (1 - max (9 - 512 * μ) R)| ≤
      max ER (31/16777216) + u32q * (1 + max ER (31/16777216)) + eta32q := by
  have hu : u32q = 1 / 16777216 := by unfold u32q pow2; norm_num
  have he : eta32q = 1 / 2 ^ 150 := by unfold eta32q pow2; norm_num
  have h1 := round32_error (512 * μ) (lt_maxMag (abs_le.mpr ⟨by linarith, by linarith⟩))
  rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ 512 * μ), hu, he] at h1
  have h1' := abs_le.mp h1
  have h2 := round32_error (9 - round32 (512 * μ)) (lt_maxMag (abs_le.mpr ⟨by linarith [h1'.1, h1'.2], by linarith [h1'.1, h1'.2]⟩))
  rw [hu, he] at h2
  have hR' := abs_le.mp hR
  have hE : |max (round32 (9 - round32 (512 * μ))) R' - max (9 - 512 * μ) R| ≤ max ER (31/16777216) := by
    rcases le_total μ (1/50) with hs | hs
    · have hg : |round32 (9 - round32 (512 * μ)) - (9 - 512 * μ)| ≤ 31/16777216 := by
        have hb : |9 - round32 (512 * μ)| ≤ 10 := by
          rw [abs_le]; constructor <;> linarith [h1'.1, h1'.2]
        have hb' := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℚ) ≤ 1 / 16777216)
        have h2' := abs_le.mp h2
        rw [abs_le]; constructor <;> linarith [h1'.1, h1'.2]
      exact err_max hg hR (le_max_right _ _) (le_max_left _ _)
    · have hg : round32 (9 - round32 (512 * μ)) ≤ R' := by
        have hb : |9 - round32 (512 * μ)| ≤ 54 := by
          rw [abs_le]; constructor <;> linarith [h1'.1, h1'.2]
        have hb' := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℚ) ≤ 1 / 16777216)
        have h2' := abs_le.mp h2
        linarith [h1'.1, h1'.2]
      rw [max_eq_right hg, max_eq_right (by linarith : 9 - 512 * μ ≤ R)]
      exact hR.trans (le_max_left _ _)
  have hx : 1 - max (9 - 512 * μ) R ≤ 1 := by linarith [le_max_right (9 - 512 * μ) R]
  have hxl : -100 ≤ 1 - max (9 - 512 * μ) R := by
    have := max_le (by linarith : 9 - 512 * μ ≤ 9) (by linarith : R ≤ 9); linarith
  have hd : |(1 - max (round32 (9 - round32 (512 * μ))) R') - (1 - max (9 - 512 * μ) R)| ≤
      max ER (31/16777216) := by
    rw [show (1 - max (round32 (9 - round32 (512 * μ))) R') - (1 - max (9 - 512 * μ) R) =
      -(max (round32 (9 - round32 (512 * μ))) R' - max (9 - 512 * μ) R) by ring, abs_neg]
    exact hE
  exact max0_round_near hd hx hxl (le_trans hER0 (le_max_left _ _))
    (max_le (by linarith) (by norm_num))

/-- The binary32 Schlick endpoint `bRaw32` in mixed form on the guard's cosines `μ ≤ 11/128`:
within (688139/549755813888 : ℚ) relative plus (1/87112285931760246646623899502532662132736 : ℚ) of `bCornerQ`. -/
theorem bRaw32_rm (α μ : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 11/128) :
    |bRaw32 α μ - bCornerQ μ α μ| ≤ (688139/549755813888 : ℚ) * bCornerQ μ α μ + (1/87112285931760246646623899502532662132736 : ℚ) ∧ 0 ≤ bCornerQ μ α μ ∧
      bCornerQ μ α μ ≤ (1343/1000 : ℚ) := by
  have hX : bCornerQ μ α μ = ((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))) + ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))))) := by unfold bCornerQ; ring
  rw [hX]
  unfold bRaw32
  dsimp only
  have br1 : |μ - (μ)| ≤ (0 : ℚ) * (μ) + 0 := by simp
  have bz1 : (0 : ℚ) ≤ μ := hμ0
  have bb1 : μ ≤ (11/128 : ℚ) := hμ1
  have br2 : |α - (α)| ≤ (0 : ℚ) * (α) + 0 := by simp
  have bz2 : (0 : ℚ) ≤ α := hα0
  have bb2 : α ≤ (1 : ℚ) := hα1
  have br3 : |(1 : ℚ) - μ - ((1 : ℚ) - μ)| ≤ (0 : ℚ) * ((1 : ℚ) - μ) + 0 := by simp
  have bz4 : (0 : ℚ) ≤ (1 : ℚ) - μ := by linarith
  have bb4 : (1 : ℚ) - μ ≤ (1 : ℚ) := by linarith
  obtain ⟨bw5, bhw5⟩ : ∃ ξ : ℚ, ξ = round32 ((1 : ℚ) - μ) := ⟨_, rfl⟩
  have br5 : |bw5 - ((1 : ℚ) - μ)| ≤ (1/16777216 : ℚ) * ((1 : ℚ) - μ) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [bhw5]; exact rm_mono (rm_round br3 bz4 (by norm_num) (by linarith [bb4])) bz4 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz6 : (0 : ℚ) ≤ ((1 : ℚ) - μ) * ((1 : ℚ) - μ) := mul_nonneg bz4 bz4
  have bb6 : ((1 : ℚ) - μ) * ((1 : ℚ) - μ) ≤ (1 : ℚ) := le_trans (mul_le_mul bb4 bb4 bz4 (by norm_num)) (by norm_num)
  have br6 : |bw5 * bw5 - (((1 : ℚ) - μ) * ((1 : ℚ) - μ))| ≤ (131073/1099511627776 : ℚ) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)) + (1/178405961588244985132285746181186892047843328 : ℚ) :=
    rm_mono (rm_mul br5 br5 bz4 bz4 bb4 bb4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz6 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw7, bhw7⟩ : ∃ ξ : ℚ, ξ = round32 (bw5 * bw5) := ⟨_, rfl⟩
  have br7 : |bw7 - (((1 : ℚ) - μ) * ((1 : ℚ) - μ))| ≤ (98305/549755813888 : ℚ) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)) + (1/89202980794122492566142873090593446023921664 : ℚ) := by
    rw [bhw7]; exact rm_mono (rm_round br6 bz6 (by norm_num) (by linarith [bb6])) bz6 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have br8 : |(17/1000 : ℚ) - ((17/1000 : ℚ))| ≤ (0 : ℚ) * ((17/1000 : ℚ)) + 0 := by simp
  have bz8 : (0 : ℚ) ≤ (17/1000 : ℚ) := by norm_num
  have bb8 : (17/1000 : ℚ) ≤ (17/1000 : ℚ) := by norm_num
  obtain ⟨bw9, bhw9⟩ : ∃ ξ : ℚ, ξ = round32 ((17/1000 : ℚ)) := ⟨_, rfl⟩
  have br9 : |bw9 - ((17/1000 : ℚ))| ≤ (1/16777216 : ℚ) * ((17/1000 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [bhw9]; exact rm_mono (rm_round br8 bz8 (by norm_num) (by linarith [bb8])) bz8 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have br10 : |(11/250 : ℚ) - ((11/250 : ℚ))| ≤ (0 : ℚ) * ((11/250 : ℚ)) + 0 := by simp
  have bz10 : (0 : ℚ) ≤ (11/250 : ℚ) := by norm_num
  have bb10 : (11/250 : ℚ) ≤ (11/250 : ℚ) := by norm_num
  obtain ⟨bw11, bhw11⟩ : ∃ ξ : ℚ, ξ = round32 ((11/250 : ℚ)) := ⟨_, rfl⟩
  have br11 : |bw11 - ((11/250 : ℚ))| ≤ (1/16777216 : ℚ) * ((11/250 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [bhw11]; exact rm_mono (rm_round br10 bz10 (by norm_num) (by linarith [bb10])) bz10 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz12 : (0 : ℚ) ≤ ((11/250 : ℚ)) * ((1 : ℚ) - μ) := mul_nonneg bz10 bz4
  have bb12 : ((11/250 : ℚ)) * ((1 : ℚ) - μ) ≤ (11/250 : ℚ) := le_trans (mul_le_mul bb10 bb4 bz4 (by norm_num)) (by norm_num)
  have br12 : |bw11 * bw5 - (((11/250 : ℚ)) * ((1 : ℚ) - μ))| ≤ (131073/1099511627776 : ℚ) * (((11/250 : ℚ)) * ((1 : ℚ) - μ)) + (1/356811923176489970264571492362373784095686656 : ℚ) :=
    rm_mono (rm_mul br11 br5 bz10 bz4 bb10 bb4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz12 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw13, bhw13⟩ : ∃ ξ : ℚ, ξ = round32 (bw11 * bw5) := ⟨_, rfl⟩
  have br13 : |bw13 - (((11/250 : ℚ)) * ((1 : ℚ) - μ))| ≤ (98305/549755813888 : ℚ) * (((11/250 : ℚ)) * ((1 : ℚ) - μ)) + (1/178405961588244985132285746181186892047843328 : ℚ) := by
    rw [bhw13]; exact rm_mono (rm_round br12 bz12 (by norm_num) (by linarith [bb12])) bz12 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz14 : (0 : ℚ) ≤ ((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ)) := add_nonneg bz8 bz12
  have bb14 : ((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ)) ≤ (61/1000 : ℚ) := le_trans (add_le_add bb8 bb12) (by norm_num)
  have br14 : |bw9 + bw13 - (((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ)))| ≤ (98305/549755813888 : ℚ) * (((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (1/89202980794122492566142873090593446023921664 : ℚ) :=
    rm_mono (rm_add (rm_mono br9 bz8 (by norm_num) le_rfl) (rm_mono br13 bz12 (by norm_num) le_rfl)) bz14 le_rfl (by norm_num)
  obtain ⟨bw15, bhw15⟩ : ∃ ξ : ℚ, ξ = round32 (bw9 + bw13) := ⟨_, rfl⟩
  have br15 : |bw15 - (((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ)))| ≤ (262147/1099511627776 : ℚ) * (((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (1/44601490397061246283071436545296723011960832 : ℚ) := by
    rw [bhw15]; exact rm_mono (rm_round br14 bz14 (by norm_num) (by linarith [bb14])) bz14 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have br16 : |(61/500 : ℚ) - ((61/500 : ℚ))| ≤ (0 : ℚ) * ((61/500 : ℚ)) + 0 := by simp
  have bz16 : (0 : ℚ) ≤ (61/500 : ℚ) := by norm_num
  have bb16 : (61/500 : ℚ) ≤ (61/500 : ℚ) := by norm_num
  obtain ⟨bw17, bhw17⟩ : ∃ ξ : ℚ, ξ = round32 ((61/500 : ℚ)) := ⟨_, rfl⟩
  have br17 : |bw17 - ((61/500 : ℚ))| ≤ (1/16777216 : ℚ) * ((61/500 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [bhw17]; exact rm_mono (rm_round br16 bz16 (by norm_num) (by linarith [bb16])) bz16 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz18 : (0 : ℚ) ≤ ((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)) := mul_nonneg bz16 bz6
  have bb18 : ((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)) ≤ (61/500 : ℚ) := le_trans (mul_le_mul bb16 bb6 bz6 (by norm_num)) (by norm_num)
  have br18 : |bw17 * bw7 - (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))| ≤ (262147/1099511627776 : ℚ) * (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) + (1/356811923176489970264571492362373784095686656 : ℚ) :=
    rm_mono (rm_mul br17 br7 bz16 bz6 bb16 bb6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz18 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw19, bhw19⟩ : ∃ ξ : ℚ, ξ = round32 (bw17 * bw7) := ⟨_, rfl⟩
  have br19 : |bw19 - (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))| ≤ (81921/274877906944 : ℚ) * (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) + (1/178405961588244985132285746181186892047843328 : ℚ) := by
    rw [bhw19]; exact rm_mono (rm_round br18 bz18 (by norm_num) (by linarith [bb18])) bz18 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz20 : (0 : ℚ) ≤ (((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) := add_nonneg bz14 bz18
  have bb20 : (((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) ≤ (183/1000 : ℚ) := le_trans (add_le_add bb14 bb18) (by norm_num)
  have br20 : |bw15 + bw19 - ((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))))| ≤ (81921/274877906944 : ℚ) * ((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))) + (1/22300745198530623141535718272648361505980416 : ℚ) :=
    rm_mono (rm_add (rm_mono br15 bz14 (by norm_num) le_rfl) (rm_mono br19 bz18 (by norm_num) le_rfl)) bz20 le_rfl (by norm_num)
  obtain ⟨bw21, bhw21⟩ : ∃ ξ : ℚ, ξ = round32 (bw15 + bw19) := ⟨_, rfl⟩
  have br21 : |bw21 - ((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))))| ≤ (393221/1099511627776 : ℚ) * ((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))) + (1/11150372599265311570767859136324180752990208 : ℚ) := by
    rw [bhw21]; exact rm_mono (rm_round br20 bz20 (by norm_num) (by linarith [bb20])) bz20 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have br22 : |(29/25 : ℚ) - ((29/25 : ℚ))| ≤ (0 : ℚ) * ((29/25 : ℚ)) + 0 := by simp
  have bz22 : (0 : ℚ) ≤ (29/25 : ℚ) := by norm_num
  have bb22 : (29/25 : ℚ) ≤ (29/25 : ℚ) := by norm_num
  obtain ⟨bw23, bhw23⟩ : ∃ ξ : ℚ, ξ = round32 ((29/25 : ℚ)) := ⟨_, rfl⟩
  have br23 : |bw23 - ((29/25 : ℚ))| ≤ (1/16777216 : ℚ) * ((29/25 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [bhw23]; exact rm_mono (rm_round br22 bz22 (by norm_num) (by linarith [bb22])) bz22 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz24 : (0 : ℚ) ≤ ((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)) := mul_nonneg bz22 bz6
  have bb24 : ((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)) ≤ (29/25 : ℚ) := le_trans (mul_le_mul bb22 bb6 bz6 (by norm_num)) (by norm_num)
  have br24 : |bw23 * bw7 - (((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))| ≤ (262147/1099511627776 : ℚ) * (((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) + (1/44601490397061246283071436545296723011960832 : ℚ) :=
    rm_mono (rm_mul br23 br7 bz22 bz6 bb22 bb6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz24 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw25, bhw25⟩ : ∃ ξ : ℚ, ξ = round32 (bw23 * bw7) := ⟨_, rfl⟩
  have br25 : |bw25 - (((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))| ≤ (81921/274877906944 : ℚ) * (((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) + (1/22300745198530623141535718272648361505980416 : ℚ) := by
    rw [bhw25]; exact rm_mono (rm_round br24 bz24 (by norm_num) (by linarith [bb24])) bz24 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz26 : (0 : ℚ) ≤ (((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)) := mul_nonneg bz24 bz6
  have bb26 : (((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)) ≤ (29/25 : ℚ) := le_trans (mul_le_mul bb24 bb6 bz6 (by norm_num)) (by norm_num)
  have br26 : |bw25 * bw7 - ((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))| ≤ (524295/1099511627776 : ℚ) * ((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) + (1/11150372599265311570767859136324180752990208 : ℚ) :=
    rm_mono (rm_mul br25 br7 bz24 bz6 bb24 bb6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz26 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw27, bhw27⟩ : ∃ ξ : ℚ, ξ = round32 (bw25 * bw7) := ⟨_, rfl⟩
  have br27 : |bw27 - ((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))| ≤ (73729/137438953472 : ℚ) * ((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) + (1/5575186299632655785383929568162090376495104 : ℚ) := by
    rw [bhw27]; exact rm_mono (rm_round br26 bz26 (by norm_num) (by linarith [bb26])) bz26 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz28 : (0 : ℚ) ≤ ((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ) := mul_nonneg bz26 bz4
  have bb28 : ((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ) ≤ (29/25 : ℚ) := le_trans (mul_le_mul bb26 bb4 bz4 (by norm_num)) (by norm_num)
  have br28 : |bw27 * bw5 - (((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ))| ≤ (655369/1099511627776 : ℚ) * (((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) + (1/2787593149816327892691964784081045188247552 : ℚ) :=
    rm_mono (rm_mul br27 br5 bz26 bz4 bb26 bb4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz28 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw29, bhw29⟩ : ∃ ξ : ℚ, ξ = round32 (bw27 * bw5) := ⟨_, rfl⟩
  have br29 : |bw29 - (((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ))| ≤ (360453/549755813888 : ℚ) * (((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) + (1/1393796574908163946345982392040522594123776 : ℚ) := by
    rw [bhw29]; exact rm_mono (rm_round br28 bz28 (by norm_num) (by linarith [bb28])) bz28 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have br30 : |(37/50 : ℚ) - ((37/50 : ℚ))| ≤ (0 : ℚ) * ((37/50 : ℚ)) + 0 := by simp
  have bz30 : (0 : ℚ) ≤ (37/50 : ℚ) := by norm_num
  have bb30 : (37/50 : ℚ) ≤ (37/50 : ℚ) := by norm_num
  obtain ⟨bw31, bhw31⟩ : ∃ ξ : ℚ, ξ = round32 ((37/50 : ℚ)) := ⟨_, rfl⟩
  have br31 : |bw31 - ((37/50 : ℚ))| ≤ (1/16777216 : ℚ) * ((37/50 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [bhw31]; exact rm_mono (rm_round br30 bz30 (by norm_num) (by linarith [bb30])) bz30 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz32 : (0 : ℚ) ≤ ((37/50 : ℚ)) * (α) := mul_nonneg bz30 bz2
  have bb32 : ((37/50 : ℚ)) * (α) ≤ (37/50 : ℚ) := le_trans (mul_le_mul bb30 bb2 bz2 (by norm_num)) (by norm_num)
  have br32 : |bw31 * α - (((37/50 : ℚ)) * (α))| ≤ (1/16777216 : ℚ) * (((37/50 : ℚ)) * (α)) + (1/356811923176489970264571492362373784095686656 : ℚ) :=
    rm_mono (rm_mul br31 br2 bz30 bz2 bb30 bb2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz32 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw33, bhw33⟩ : ∃ ξ : ℚ, ξ = round32 (bw31 * α) := ⟨_, rfl⟩
  have br33 : |bw33 - (((37/50 : ℚ)) * (α))| ≤ (131073/1099511627776 : ℚ) * (((37/50 : ℚ)) * (α)) + (1/178405961588244985132285746181186892047843328 : ℚ) := by
    rw [bhw33]; exact rm_mono (rm_round br32 bz32 (by norm_num) (by linarith [bb32])) bz32 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have br34 : |(77/10 : ℚ) - ((77/10 : ℚ))| ≤ (0 : ℚ) * ((77/10 : ℚ)) + 0 := by simp
  have bz34 : (0 : ℚ) ≤ (77/10 : ℚ) := by norm_num
  have bb34 : (77/10 : ℚ) ≤ (77/10 : ℚ) := by norm_num
  obtain ⟨bw35, bhw35⟩ : ∃ ξ : ℚ, ξ = round32 ((77/10 : ℚ)) := ⟨_, rfl⟩
  have br35 : |bw35 - ((77/10 : ℚ))| ≤ (1/16777216 : ℚ) * ((77/10 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [bhw35]; exact rm_mono (rm_round br34 bz34 (by norm_num) (by linarith [bb34])) bz34 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz36 : (0 : ℚ) ≤ ((77/10 : ℚ)) * (α) := mul_nonneg bz34 bz2
  have bb36 : ((77/10 : ℚ)) * (α) ≤ (77/10 : ℚ) := le_trans (mul_le_mul bb34 bb2 bz2 (by norm_num)) (by norm_num)
  have br36 : |bw35 * α - (((77/10 : ℚ)) * (α))| ≤ (1/16777216 : ℚ) * (((77/10 : ℚ)) * (α)) + (1/356811923176489970264571492362373784095686656 : ℚ) :=
    rm_mono (rm_mul br35 br2 bz34 bz2 bb34 bb2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz36 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw37, bhw37⟩ : ∃ ξ : ℚ, ξ = round32 (bw35 * α) := ⟨_, rfl⟩
  have br37 : |bw37 - (((77/10 : ℚ)) * (α))| ≤ (131073/1099511627776 : ℚ) * (((77/10 : ℚ)) * (α)) + (1/178405961588244985132285746181186892047843328 : ℚ) := by
    rw [bhw37]; exact rm_mono (rm_round br36 bz36 (by norm_num) (by linarith [bb36])) bz36 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz38 : (0 : ℚ) ≤ (((77/10 : ℚ)) * (α)) * (α) := mul_nonneg bz36 bz2
  have bb38 : (((77/10 : ℚ)) * (α)) * (α) ≤ (77/10 : ℚ) := le_trans (mul_le_mul bb36 bb2 bz2 (by norm_num)) (by norm_num)
  have br38 : |bw37 * α - ((((77/10 : ℚ)) * (α)) * (α))| ≤ (131073/1099511627776 : ℚ) * ((((77/10 : ℚ)) * (α)) * (α)) + (1/89202980794122492566142873090593446023921664 : ℚ) :=
    rm_mono (rm_mul br37 br2 bz36 bz2 bb36 bb2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz38 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw39, bhw39⟩ : ∃ ξ : ℚ, ξ = round32 (bw37 * α) := ⟨_, rfl⟩
  have br39 : |bw39 - ((((77/10 : ℚ)) * (α)) * (α))| ≤ (98305/549755813888 : ℚ) * ((((77/10 : ℚ)) * (α)) * (α)) + (1/44601490397061246283071436545296723011960832 : ℚ) := by
    rw [bhw39]; exact rm_mono (rm_round br38 bz38 (by norm_num) (by linarith [bb38])) bz38 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz40 : (0 : ℚ) ≤ (((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α)) := add_nonneg bz32 bz38
  have bb40 : (((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α)) ≤ (211/25 : ℚ) := le_trans (add_le_add bb32 bb38) (by norm_num)
  have br40 : |bw33 + bw39 - ((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α)))| ≤ (98305/549755813888 : ℚ) * ((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) + (1/22300745198530623141535718272648361505980416 : ℚ) :=
    rm_mono (rm_add (rm_mono br33 bz32 (by norm_num) le_rfl) (rm_mono br39 bz38 (by norm_num) le_rfl)) bz40 le_rfl (by norm_num)
  obtain ⟨bw41, bhw41⟩ : ∃ ξ : ℚ, ξ = round32 (bw33 + bw39) := ⟨_, rfl⟩
  have br41 : |bw41 - ((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α)))| ≤ (262147/1099511627776 : ℚ) * ((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) + (1/11150372599265311570767859136324180752990208 : ℚ) := by
    rw [bhw41]; exact rm_mono (rm_round br40 bz40 (by norm_num) (by linarith [bb40])) bz40 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have br42 : |(87/1000 : ℚ) - ((87/1000 : ℚ))| ≤ (0 : ℚ) * ((87/1000 : ℚ)) + 0 := by simp
  have bz42 : (0 : ℚ) ≤ (87/1000 : ℚ) := by norm_num
  have bb42 : (87/1000 : ℚ) ≤ (87/1000 : ℚ) := by norm_num
  obtain ⟨bw43, bhw43⟩ : ∃ ξ : ℚ, ξ = round32 ((87/1000 : ℚ)) := ⟨_, rfl⟩
  have br43 : |bw43 - ((87/1000 : ℚ))| ≤ (1/16777216 : ℚ) * ((87/1000 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [bhw43]; exact rm_mono (rm_round br42 bz42 (by norm_num) (by linarith [bb42])) bz42 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz44 : (0 : ℚ) ≤ (μ) + ((87/1000 : ℚ)) := add_nonneg bz1 bz42
  have bb44 : (μ) + ((87/1000 : ℚ)) ≤ (2767/16000 : ℚ) := le_trans (add_le_add bb1 bb42) (by norm_num)
  have br44 : |μ + bw43 - ((μ) + ((87/1000 : ℚ)))| ≤ (1/16777216 : ℚ) * ((μ) + ((87/1000 : ℚ))) + (1/356811923176489970264571492362373784095686656 : ℚ) :=
    rm_mono (rm_add (rm_mono br1 bz1 (by norm_num) le_rfl) (rm_mono br43 bz42 (by norm_num) le_rfl)) bz44 le_rfl (by norm_num)
  obtain ⟨bw45, bhw45⟩ : ∃ ξ : ℚ, ξ = round32 (μ + bw43) := ⟨_, rfl⟩
  have br45 : |bw45 - ((μ) + ((87/1000 : ℚ)))| ≤ (131073/1099511627776 : ℚ) * ((μ) + ((87/1000 : ℚ))) + (1/178405961588244985132285746181186892047843328 : ℚ) := by
    rw [bhw45]; exact rm_mono (rm_round br44 bz44 (by norm_num) (by linarith [bb44])) bz44 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bm46 : (87/1000 : ℚ) ≤ (μ) + ((87/1000 : ℚ)) := by linarith [bz1]
  have bz46 : (0 : ℚ) ≤ ((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))) := div_nonneg bz40 (by linarith [bm46])
  have bb46 : ((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))) ≤ (98 : ℚ) := by rw [div_le_iff₀ (by linarith)]; linarith [bb40, bz1]
  have br46 : |bw41 / bw45 - (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))))| ≤ (196611/549755813888 : ℚ) * (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))) + (1/696898287454081973172991196020261297061888 : ℚ) :=
    rm_mono (rm_div_pos br41 (rm_fold_m br45 bm46 (by norm_num) (by norm_num) (65537/549755813888 : ℚ) (by norm_num)) bz40 bm46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz46 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw47, bhw47⟩ : ∃ ξ : ℚ, ξ = round32 (bw41 / bw45) := ⟨_, rfl⟩
  have br47 : |bw47 - (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))))| ≤ (458759/1099511627776 : ℚ) * (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))) + (1/348449143727040986586495598010130648530944 : ℚ) := by
    rw [bhw47]; exact rm_mono (rm_round br46 bz46 (by norm_num) (by linarith [bb46])) bz46 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have br48 : |(1 : ℚ) - ((1 : ℚ))| ≤ (0 : ℚ) * ((1 : ℚ)) + 0 := by simp
  have bz48 : (0 : ℚ) ≤ (1 : ℚ) := by norm_num
  have bb48 : (1 : ℚ) ≤ (1 : ℚ) := by norm_num
  have bz49 : (0 : ℚ) ≤ ((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))) := add_nonneg bz48 bz46
  have bb49 : ((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))) ≤ (99 : ℚ) := le_trans (add_le_add bb48 bb46) (by norm_num)
  have br49 : |(1 : ℚ) + bw47 - (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))))| ≤ (458759/1099511627776 : ℚ) * (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))))) + (1/174224571863520493293247799005065324265472 : ℚ) :=
    rm_mono (rm_add (rm_mono br48 bz48 (by norm_num) le_rfl) (rm_mono br47 bz46 (by norm_num) le_rfl)) bz49 le_rfl (by norm_num)
  obtain ⟨bw50, bhw50⟩ : ∃ ξ : ℚ, ξ = round32 ((1 : ℚ) + bw47) := ⟨_, rfl⟩
  have br50 : |bw50 - (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))))| ≤ (65537/137438953472 : ℚ) * (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))))) + (1/87112285931760246646623899502532662132736 : ℚ) := by
    rw [bhw50]; exact rm_mono (rm_round br49 bz49 (by norm_num) (by linarith [bb49])) bz49 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bm51 : (1 : ℚ) ≤ ((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))) := by linarith [bz46]
  have bz51 : (0 : ℚ) ≤ (((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))))) := div_nonneg bz28 (by linarith [bm51])
  have bb51 : (((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))))) ≤ (29/25 : ℚ) := by rw [div_le_iff₀ (by linarith [bz46])]; linarith [bb28, bz46]
  have br51 : |bw29 / bw50 - ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))))))| ≤ (311301/274877906944 : ℚ) * ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))))) + (1/696898287454081973172991196020261297061888 : ℚ) :=
    rm_mono (rm_div_pos br29 (rm_fold_m br50 bm51 (by norm_num) (by norm_num) (524297/1099511627776 : ℚ) (by norm_num)) bz28 bm51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) bz51 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bw52, bhw52⟩ : ∃ ξ : ℚ, ξ = round32 (bw29 / bw50) := ⟨_, rfl⟩
  have br52 : |bw52 - ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))))))| ≤ (1310741/1099511627776 : ℚ) * ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))))) + (1/348449143727040986586495598010130648530944 : ℚ) := by
    rw [bhw52]; exact rm_mono (rm_round br51 bz51 (by norm_num) (by linarith [bb51])) bz51 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have bz53 : (0 : ℚ) ≤ ((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))) + ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))))) := add_nonneg bz20 bz51
  have bb53 : ((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))) + ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))))) ≤ (1343/1000 : ℚ) := le_trans (add_le_add bb20 bb51) (by norm_num)
  have br53 : |bw21 + bw52 - (((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))) + ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))))))| ≤ (1310741/1099511627776 : ℚ) * (((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))) + ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))))))) + (1/174224571863520493293247799005065324265472 : ℚ) :=
    rm_mono (rm_add (rm_mono br21 bz20 (by norm_num) le_rfl) (rm_mono br52 bz51 (by norm_num) le_rfl)) bz53 le_rfl (by norm_num)
  obtain ⟨bw54, bhw54⟩ : ∃ ξ : ℚ, ξ = round32 (bw21 + bw52) := ⟨_, rfl⟩
  have br54 : |bw54 - (((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))) + ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ)))))))| ≤ (688139/549755813888 : ℚ) * (((((17/1000 : ℚ)) + (((11/250 : ℚ)) * ((1 : ℚ) - μ))) + (((61/500 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))) + ((((((29/25 : ℚ)) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / (((1 : ℚ)) + (((((37/50 : ℚ)) * (α)) + ((((77/10 : ℚ)) * (α)) * (α))) / ((μ) + ((87/1000 : ℚ))))))) + (1/87112285931760246646623899502532662132736 : ℚ) := by
    rw [bhw54]; exact rm_mono (rm_round br53 bz53 (by norm_num) (by linarith [bb53])) bz53 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact ⟨br54, bz53, bb53⟩

/-- The binary32 endpoint `aRaw32` is within (174605/549755813888 : ℚ) (about 5 u) of `aUpperQ` on the guard's
cosines `μ ≤ 11/128`, where `aUpperQ ≥ 22/25`. -/
theorem aRaw32_tight (α μ : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 11/128) :
    |aRaw32 α μ - aUpperQ μ α| ≤ (174605/549755813888 : ℚ) ∧ 22/25 ≤ aUpperQ μ α ∧ aUpperQ μ α ≤ 1 := by
  have hT : |max 0 (round32 (α - round32 (7/25))) - max 0 (α - 7/25)| ≤
      (1/16777216 : ℚ) * (max 0 (α - 7/25)) + (5/134217728 : ℚ) := by
    have h := tRaw_rm α hα0 hα1
    have hu : u32q = 1 / 16777216 := by unfold u32q pow2; norm_num
    rw [hu] at h; linarith
  have hX : aUpperQ μ α = 1 - ((((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ))))) := by unfold aUpperQ; ring
  rw [hX]
  unfold aRaw32
  dsimp only
  have ar1 : |μ - (μ)| ≤ (0 : ℚ) * (μ) + 0 := by simp
  have az1 : (0 : ℚ) ≤ μ := hμ0
  have ab1 : μ ≤ (11/128 : ℚ) := hμ1
  have az2 : (0 : ℚ) ≤ max 0 (α - 7/25) := le_max_left _ _
  have ab2 : max 0 (α - 7/25) ≤ (18/25 : ℚ) := max_le (by norm_num) (by linarith)
  have az3 : (0 : ℚ) ≤ (max 0 (α - 7/25)) * (max 0 (α - 7/25)) := mul_nonneg az2 az2
  have ab3 : (max 0 (α - 7/25)) * (max 0 (α - 7/25)) ≤ (324/625 : ℚ) := le_trans (mul_le_mul ab2 ab2 az2 (by norm_num)) (by norm_num)
  have ar3 : |max 0 (round32 (α - round32 (7/25))) * max 0 (round32 (α - round32 (7/25))) - ((max 0 (α - 7/25)) * (max 0 (α - 7/25)))| ≤ (131073/1099511627776 : ℚ) * ((max 0 (α - 7/25)) * (max 0 (α - 7/25))) + (58983/1099511627776 : ℚ) :=
    rm_mono (rm_mul hT hT az2 az2 ab2 ab2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) az3 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨aw4, ahw4⟩ : ∃ ξ : ℚ, ξ = round32 (max 0 (round32 (α - round32 (7/25))) * max 0 (round32 (α - round32 (7/25)))) := ⟨_, rfl⟩
  have ar4 : |aw4 - ((max 0 (α - 7/25)) * (max 0 (α - 7/25)))| ≤ (98305/549755813888 : ℚ) * ((max 0 (α - 7/25)) * (max 0 (α - 7/25))) + (7373/137438953472 : ℚ) := by
    rw [ahw4]; exact rm_mono (rm_round ar3 az3 (by norm_num) (by linarith [ab3])) az3 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have ar5 : |(3/40 : ℚ) - ((3/40 : ℚ))| ≤ (0 : ℚ) * ((3/40 : ℚ)) + 0 := by simp
  have az5 : (0 : ℚ) ≤ (3/40 : ℚ) := by norm_num
  have ab5 : (3/40 : ℚ) ≤ (3/40 : ℚ) := by norm_num
  obtain ⟨aw6, ahw6⟩ : ∃ ξ : ℚ, ξ = round32 ((3/40 : ℚ)) := ⟨_, rfl⟩
  have ar6 : |aw6 - ((3/40 : ℚ))| ≤ (1/16777216 : ℚ) * ((3/40 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [ahw6]; exact rm_mono (rm_round ar5 az5 (by norm_num) (by linarith [ab5])) az5 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have az7 : (0 : ℚ) ≤ (max 0 (α - 7/25)) + ((3/40 : ℚ)) := add_nonneg az2 az5
  have ab7 : (max 0 (α - 7/25)) + ((3/40 : ℚ)) ≤ (159/200 : ℚ) := le_trans (add_le_add ab2 ab5) (by norm_num)
  have ar7 : |max 0 (round32 (α - round32 (7/25))) + aw6 - ((max 0 (α - 7/25)) + ((3/40 : ℚ)))| ≤ (1/16777216 : ℚ) * ((max 0 (α - 7/25)) + ((3/40 : ℚ))) + (40961/1099511627776 : ℚ) :=
    rm_mono (rm_add (rm_mono hT az2 (by norm_num) le_rfl) (rm_mono ar6 az5 (by norm_num) le_rfl)) az7 le_rfl (by norm_num)
  obtain ⟨aw8, ahw8⟩ : ∃ ξ : ℚ, ξ = round32 (max 0 (round32 (α - round32 (7/25))) + aw6) := ⟨_, rfl⟩
  have ar8 : |aw8 - ((max 0 (α - 7/25)) + ((3/40 : ℚ)))| ≤ (131073/1099511627776 : ℚ) * ((max 0 (α - 7/25)) + ((3/40 : ℚ))) + (20481/549755813888 : ℚ) := by
    rw [ahw8]; exact rm_mono (rm_round ar7 az7 (by norm_num) (by linarith [ab7])) az7 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have am9 : (3/40 : ℚ) ≤ (max 0 (α - 7/25)) + ((3/40 : ℚ)) := by linarith [az2]
  have az9 : (0 : ℚ) ≤ ((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ))) := div_nonneg az3 (by linarith [am9])
  have ab9 : ((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ))) ≤ (18/25 : ℚ) := by rw [div_le_iff₀ (by linarith [az2])]; linarith [mul_le_mul_of_nonneg_left ab2 az2, az2]
  have ar9 : |aw4 / aw8 - (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ))))| ≤ (218461/274877906944 : ℚ) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ)))) + (393227/549755813888 : ℚ) :=
    rm_mono (rm_div_pos ar4 (rm_fold_m ar8 am9 (by norm_num) (by norm_num) (677233/1099511627776 : ℚ) (by norm_num)) az3 am9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) az9 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨aw10, ahw10⟩ : ∃ ξ : ℚ, ξ = round32 (aw4 / aw8) := ⟨_, rfl⟩
  have ar10 : |aw10 - (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ))))| ≤ (939381/1099511627776 : ℚ) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ)))) + (786455/1099511627776 : ℚ) := by
    rw [ahw10]; exact rm_mono (rm_round ar9 az9 (by norm_num) (by linarith [ab9])) az9 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have ar11 : |(31/50 : ℚ) - ((31/50 : ℚ))| ≤ (0 : ℚ) * ((31/50 : ℚ)) + 0 := by simp
  have az11 : (0 : ℚ) ≤ (31/50 : ℚ) := by norm_num
  have ab11 : (31/50 : ℚ) ≤ (31/50 : ℚ) := by norm_num
  obtain ⟨aw12, ahw12⟩ : ∃ ξ : ℚ, ξ = round32 ((31/50 : ℚ)) := ⟨_, rfl⟩
  have ar12 : |aw12 - ((31/50 : ℚ))| ≤ (1/16777216 : ℚ) * ((31/50 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [ahw12]; exact rm_mono (rm_round ar11 az11 (by norm_num) (by linarith [ab11])) az11 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have az13 : (0 : ℚ) ≤ (μ) + ((31/50 : ℚ)) := add_nonneg az1 az11
  have ab13 : (μ) + ((31/50 : ℚ)) ≤ (2259/3200 : ℚ) := le_trans (add_le_add ab1 ab11) (by norm_num)
  have ar13 : |μ + aw12 - ((μ) + ((31/50 : ℚ)))| ≤ (1/16777216 : ℚ) * ((μ) + ((31/50 : ℚ))) + (1/356811923176489970264571492362373784095686656 : ℚ) :=
    rm_mono (rm_add (rm_mono ar1 az1 (by norm_num) le_rfl) (rm_mono ar12 az11 (by norm_num) le_rfl)) az13 le_rfl (by norm_num)
  obtain ⟨aw14, ahw14⟩ : ∃ ξ : ℚ, ξ = round32 (μ + aw12) := ⟨_, rfl⟩
  have ar14 : |aw14 - ((μ) + ((31/50 : ℚ)))| ≤ (131073/1099511627776 : ℚ) * ((μ) + ((31/50 : ℚ))) + (1/178405961588244985132285746181186892047843328 : ℚ) := by
    rw [ahw14]; exact rm_mono (rm_round ar13 az13 (by norm_num) (by linarith [ab13])) az13 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have am15 : (31/50 : ℚ) ≤ (μ) + ((31/50 : ℚ)) := by linarith [az1]
  have az15 : (0 : ℚ) ≤ (μ) / ((μ) + ((31/50 : ℚ))) := div_nonneg az1 (by linarith [am15])
  have ab15 : (μ) / ((μ) + ((31/50 : ℚ))) ≤ (7/50 : ℚ) := by rw [div_le_iff₀ (by linarith [az1])]; linarith [az1, ab1]
  have ar15 : |μ / aw14 - ((μ) / ((μ) + ((31/50 : ℚ))))| ≤ (131075/1099511627776 : ℚ) * ((μ) / ((μ) + ((31/50 : ℚ)))) + (0 : ℚ) :=
    rm_mono (rm_div_pos ar1 (rm_fold_m ar14 am15 (by norm_num) (by norm_num) (65537/549755813888 : ℚ) (by norm_num)) az1 am15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) az15 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨aw16, ahw16⟩ : ∃ ξ : ℚ, ξ = round32 (μ / aw14) := ⟨_, rfl⟩
  have ar16 : |aw16 - ((μ) / ((μ) + ((31/50 : ℚ))))| ≤ (49153/274877906944 : ℚ) * ((μ) / ((μ) + ((31/50 : ℚ)))) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [ahw16]; exact rm_mono (rm_round ar15 az15 (by norm_num) (by linarith [ab15])) az15 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have ar17 : |(113/100 : ℚ) - ((113/100 : ℚ))| ≤ (0 : ℚ) * ((113/100 : ℚ)) + 0 := by simp
  have az17 : (0 : ℚ) ≤ (113/100 : ℚ) := by norm_num
  have ab17 : (113/100 : ℚ) ≤ (113/100 : ℚ) := by norm_num
  obtain ⟨aw18, ahw18⟩ : ∃ ξ : ℚ, ξ = round32 ((113/100 : ℚ)) := ⟨_, rfl⟩
  have ar18 : |aw18 - ((113/100 : ℚ))| ≤ (1/16777216 : ℚ) * ((113/100 : ℚ)) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [ahw18]; exact rm_mono (rm_round ar17 az17 (by norm_num) (by linarith [ab17])) az17 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have az19 : (0 : ℚ) ≤ ((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ)))) := mul_nonneg az17 az15
  have ab19 : ((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ)))) ≤ (791/5000 : ℚ) := le_trans (mul_le_mul ab17 ab15 az15 (by norm_num)) (by norm_num)
  have ar19 : |aw18 * aw16 - (((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ)))))| ≤ (262149/1099511627776 : ℚ) * (((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) + (1/356811923176489970264571492362373784095686656 : ℚ) :=
    rm_mono (rm_mul ar18 ar16 az17 az15 ab17 ab15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) az19 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨aw20, ahw20⟩ : ∃ ξ : ℚ, ξ = round32 (aw18 * aw16) := ⟨_, rfl⟩
  have ar20 : |aw20 - (((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ)))))| ≤ (163843/549755813888 : ℚ) * (((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) + (1/178405961588244985132285746181186892047843328 : ℚ) := by
    rw [ahw20]; exact rm_mono (rm_round ar19 az19 (by norm_num) (by linarith [ab19])) az19 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have az21 : (0 : ℚ) ≤ (((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ)))) := mul_nonneg az19 az9
  have ab21 : (((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ)))) ≤ (7119/62500 : ℚ) := le_trans (mul_le_mul ab19 ab9 az9 (by norm_num)) (by norm_num)
  have ar21 : |aw20 * aw10 - ((((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ)))))| ≤ (316767/274877906944 : ℚ) * ((((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ))))) + (62209/549755813888 : ℚ) :=
    rm_mono (rm_mul ar20 ar10 az19 az9 ab19 ab9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) az21 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨aw22, ahw22⟩ : ∃ ξ : ℚ, ξ = round32 (aw20 * aw10) := ⟨_, rfl⟩
  have ar22 : |aw22 - ((((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ)))))| ≤ (1332605/1099511627776 : ℚ) * ((((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ))))) + (124419/1099511627776 : ℚ) := by
    rw [ahw22]; exact rm_mono (rm_round ar21 az21 (by norm_num) (by linarith [ab21])) az21 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have rP : |aw22 - ((((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ)))))| ≤ (276209/1099511627776 : ℚ) := le_trans ar22 (by
    have := mul_le_mul_of_nonneg_left ab21 (by norm_num : (0 : ℚ) ≤ (1332605/1099511627776 : ℚ)); linarith)
  have mP : |(((113/100 : ℚ)) * ((μ) / ((μ) + ((31/50 : ℚ))))) * (((max 0 (α - 7/25)) * (max 0 (α - 7/25))) / ((max 0 (α - 7/25)) + ((3/40 : ℚ))))| ≤ (7119/62500 : ℚ) := abs_le.mpr ⟨by linarith [az21], ab21⟩
  have r1 : |(1 : ℚ) - 1| ≤ 0 := by simp
  have fin := st_sub r1 rP (by norm_num : |(1 : ℚ)| ≤ 1) mP (by norm_num) (E := (174605/549755813888 : ℚ))
    (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact ⟨fin, by linarith [ab21], by linarith [az21]⟩

/-- The recomputed guard pass is within (631785/274877906944 : ℚ) (about 39 u) of the exact one on
its cosines `μ ≤ 11/128`; `prev32_error` gave 4451 u over the same domain. -/
theorem prev32_error_tight (a f0 μ : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hf0 : 0 ≤ f0) (hf1 : f0 ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 11/128) :
    |prev32 a f0 μ - prevQ a f0 μ| ≤ (631785/274877906944 : ℚ) := by
  have hA := aRaw32_tight a μ ha0 ha1 hμ0 hμ1
  have hB := bRaw32_rm a μ ha0 ha1 hμ0 hμ1
  have hBg := bCornerQ_ge a μ ha0 hμ0 (by linarith)
  have rA0 : |aRaw32 a μ - aUpperQ μ a| ≤ (0 : ℚ) * aUpperQ μ a + (174605/549755813888 : ℚ) := by linarith [hA.1]
  have cz1 : (0 : ℚ) ≤ aUpperQ μ a := by linarith [hA.2.1]
  have cb1 : aUpperQ μ a ≤ (1 : ℚ) := hA.2.2
  have cz2 : (0 : ℚ) ≤ bCornerQ μ a μ := hB.2.1
  have cb2 : bCornerQ μ a μ ≤ (1343/1000 : ℚ) := hB.2.2
  have cr3 : |f0 - (f0)| ≤ (0 : ℚ) * (f0) + 0 := by simp
  have cz3 : (0 : ℚ) ≤ f0 := hf0
  have cb3 : f0 ≤ (1 : ℚ) := hf1
  have cr4 : |(1 : ℚ) - f0 - ((1 : ℚ) - f0)| ≤ (0 : ℚ) * ((1 : ℚ) - f0) + 0 := by simp
  have cz5 : (0 : ℚ) ≤ (1 : ℚ) - f0 := by linarith
  have cb5 : (1 : ℚ) - f0 ≤ (1 : ℚ) := by linarith
  obtain ⟨cw6, chw6⟩ : ∃ ξ : ℚ, ξ = round32 ((1 : ℚ) - f0) := ⟨_, rfl⟩
  have cr6 : |cw6 - ((1 : ℚ) - f0)| ≤ (1/16777216 : ℚ) * ((1 : ℚ) - f0) + (1/713623846352979940529142984724747568191373312 : ℚ) := by
    rw [chw6]; exact rm_mono (rm_round cr4 cz5 (by norm_num) (by linarith [cb5])) cz5 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have cz7 : (0 : ℚ) ≤ (f0) * (aUpperQ μ a) := mul_nonneg cz3 cz1
  have cb7 : (f0) * (aUpperQ μ a) ≤ (1 : ℚ) := le_trans (mul_le_mul cb3 cb1 cz1 (by norm_num)) (by norm_num)
  have cr7 : |f0 * aRaw32 a μ - ((f0) * (aUpperQ μ a))| ≤ (0 : ℚ) * ((f0) * (aUpperQ μ a)) + (174605/549755813888 : ℚ) :=
    rm_mono (rm_mul cr3 rA0 cz3 cz1 cb3 cb1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) cz7 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cw8, chw8⟩ : ∃ ξ : ℚ, ξ = round32 (f0 * aRaw32 a μ) := ⟨_, rfl⟩
  have cr8 : |cw8 - ((f0) * (aUpperQ μ a))| ≤ (1/16777216 : ℚ) * ((f0) * (aUpperQ μ a)) + (349211/1099511627776 : ℚ) := by
    rw [chw8]; exact rm_mono (rm_round cr7 cz7 (by norm_num) (by linarith [cb7])) cz7 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have cz9 : (0 : ℚ) ≤ ((1 : ℚ) - f0) * (bCornerQ μ a μ) := mul_nonneg cz5 cz2
  have cb9 : ((1 : ℚ) - f0) * (bCornerQ μ a μ) ≤ (1343/1000 : ℚ) := le_trans (mul_le_mul cb5 cb2 cz2 (by norm_num)) (by norm_num)
  have cr9 : |cw6 * bRaw32 a μ - (((1 : ℚ) - f0) * (bCornerQ μ a μ))| ≤ (1441815/1099511627776 : ℚ) * (((1 : ℚ) - f0) * (bCornerQ μ a μ)) + (1/43556142965880123323311949751266331066368 : ℚ) :=
    rm_mono (rm_mul cr6 hB.1 cz5 cz2 cb5 cb2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) cz9 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cw10, chw10⟩ : ∃ ξ : ℚ, ξ = round32 (cw6 * bRaw32 a μ) := ⟨_, rfl⟩
  have cr10 : |cw10 - (((1 : ℚ) - f0) * (bCornerQ μ a μ))| ≤ (188419/137438953472 : ℚ) * (((1 : ℚ) - f0) * (bCornerQ μ a μ)) + (1/21778071482940061661655974875633165533184 : ℚ) := by
    rw [chw10]; exact rm_mono (rm_round cr9 cz9 (by norm_num) (by linarith [cb9])) cz9 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have cz11 : (0 : ℚ) ≤ ((f0) * (aUpperQ μ a)) + (((1 : ℚ) - f0) * (bCornerQ μ a μ)) := add_nonneg cz7 cz9
  have cb11 : ((f0) * (aUpperQ μ a)) + (((1 : ℚ) - f0) * (bCornerQ μ a μ)) ≤ (1343/1000 : ℚ) := by linarith [mul_le_mul_of_nonneg_left hA.2.2 hf0, mul_le_mul_of_nonneg_left hB.2.2 (by linarith : (0 : ℚ) ≤ 1 - f0)]
  have cr11 : |cw8 + cw10 - (((f0) * (aUpperQ μ a)) + (((1 : ℚ) - f0) * (bCornerQ μ a μ)))| ≤ (188419/137438953472 : ℚ) * (((f0) * (aUpperQ μ a)) + (((1 : ℚ) - f0) * (bCornerQ μ a μ))) + (87303/274877906944 : ℚ) :=
    rm_mono (rm_add (rm_mono cr8 cz7 (by norm_num) le_rfl) (rm_mono cr10 cz9 (by norm_num) le_rfl)) cz11 le_rfl (by norm_num)
  obtain ⟨cw12, chw12⟩ : ∃ ξ : ℚ, ξ = round32 (cw8 + cw10) := ⟨_, rfl⟩
  have cr12 : |cw12 - (((f0) * (aUpperQ μ a)) + (((1 : ℚ) - f0) * (bCornerQ μ a μ)))| ≤ (1572889/1099511627776 : ℚ) * (((f0) * (aUpperQ μ a)) + (((1 : ℚ) - f0) * (bCornerQ μ a μ))) + (349213/1099511627776 : ℚ) := by
    rw [chw12]; exact rm_mono (rm_round cr11 cz11 (by norm_num) (by linarith [cb11])) cz11 (by norm_num [u32q, eta32q, pow2]) (by norm_num [u32q, eta32q, pow2])
  have rR := le_trans cr12 (by
    have := mul_le_mul_of_nonneg_left cb11 (by norm_num : (0 : ℚ) ≤ (1572889/1099511627776 : ℚ)); linarith : _ ≤ (2461603/1099511627776 : ℚ))
  have hR0 : 17/1000 ≤ ((f0) * (aUpperQ μ a)) + (((1 : ℚ) - f0) * (bCornerQ μ a μ)) := by
    linarith [mul_le_mul_of_nonneg_left (show (17/1000 : ℚ) ≤ aUpperQ μ a by linarith [hA.2.1]) hf0,
      mul_le_mul_of_nonneg_left hBg (show (0 : ℚ) ≤ 1 - f0 by linarith)]
  have core := prev_core rR hR0 cb11 hμ0 hμ1 (by norm_num) (by norm_num)
  unfold prev32 prevQ grazingPass
  subst_vars
  exact core.trans (by norm_num [u32q, eta32q, pow2])

/-! ### Tighter strip and coat bounds -/

/-- The compiled `lbs_strip_pass` is within (47107/17179869184 : ℚ) (about 2.7e-6) of the exact pass for every
float `a ∈ [0, 1]`, `f0 ∈ [0, 1]`, `μ ≥ 0` and pass; `stripPass32_error` gave 2.7e-4. -/
theorem stripPass32_error_tight (a f0 μ pass : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hf0 : 0 ≤ f0)
    (hf1 : f0 ≤ 1) (hμ0 : 0 ≤ μ) :
    |stripPass32 a f0 μ pass - stripC a f0 μ pass (prevQ a f0 μ)| ≤ (47107/17179869184 : ℚ) := by
  have hs := strip32_error a f0 ha0 ha1 hf0 hf1
  have hE : (0 : ℚ) ≤ (47107/17179869184 : ℚ) := by norm_num
  unfold stripPass32 stripC
  dsimp only
  split_ifs with h1 h2 h3 h4
  · simpa using hE
  · simpa using hE
  · exact hs.trans (by norm_num)
  · exact err_max (prev32_error_tight a f0 μ ha0 ha1 hf0 hf1 hμ0 h4.2) hs (by norm_num) (by norm_num)
  · have hμ : μ ≤ 11/128 := by
      by_contra h; exact h2 ⟨h4, by linarith [not_le.mp h]⟩
    exact err_max (prev32_error_tight a f0 μ ha0 ha1 hf0 hf1 hμ0 hμ)
      (err_min (E := (47107/17179869184 : ℚ)) (fade32_error μ hμ0 hμ) hs (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

/-- On its cosines the exact guard pass is at most one: the raw endpoint combination is positive. -/
theorem prevQ_le_one (a f0 μ : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hf0 : 0 ≤ f0) (hf1 : f0 ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 11/128) : prevQ a f0 μ ≤ 1 := by
  have hA := (aRaw32_tight a μ ha0 ha1 hμ0 hμ1).2.1
  have hB := bCornerQ_ge a μ ha0 hμ0 (by linarith)
  have hr : 0 ≤ f0 * aUpperQ μ a + (1 - f0) * bCornerQ μ a μ :=
    add_nonneg (mul_nonneg hf0 (by linarith)) (mul_nonneg (by linarith) (by linarith))
  unfold prevQ grazingPass
  exact max_le (by norm_num) (by linarith [le_max_right (9 - 512 * μ) (f0 * aUpperQ μ a + (1 - f0) * bCornerQ μ a μ)])

theorem stripC_mid_mem_one {a f0 μ pass : ℚ} (h : ¬coatEarly a μ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hf0 : 0 ≤ f0) (hf1 : f0 ≤ 1) (hμ0 : 0 ≤ μ) : 0 ≤ stripC a f0 μ pass (prevQ a f0 μ) ∧
      stripC a f0 μ pass (prevQ a f0 μ) ≤ 1 := by
  unfold coatEarly at h
  rw [not_or] at h
  have hs0 : 0 ≤ (1 - f0) * (4 * a / (1 + 4 * a)) :=
    mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
  have hs1 : (1 - f0) * (4 * a / (1 + 4 * a)) ≤ 1 := by
    have hq : 4 * a / (1 + 4 * a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hq0 : 0 ≤ 4 * a / (1 + 4 * a) := div_nonneg (by linarith) (by linarith)
    nlinarith
  have hp0 : 0 ≤ prevQ a f0 μ := by unfold prevQ grazingPass; exact le_max_left _ _
  unfold stripC
  dsimp only
  rw [if_neg h.1, if_neg h.2]
  split_ifs with h3 h4
  · exact ⟨hs0, hs1⟩
  · have hp := prevQ_le_one a f0 μ ha0 ha1 hf0 hf1 hμ0 h4.2
    exact ⟨le_max_of_le_left hp0, max_le hp hs1⟩
  · have hμ : μ ≤ 11/128 := by
      by_contra hc; exact h.2 ⟨h4, by linarith [not_le.mp hc]⟩
    have hp := prevQ_le_one a f0 μ ha0 ha1 hf0 hf1 hμ0 hμ
    exact ⟨le_max_of_le_left hp0, max_le hp ((min_le_right _ _).trans hs1)⟩

theorem coat32_main_error_tight (cw col u ac f0c μ : ℚ) (hcw0 : 0 ≤ cw) (hcw1 : cw ≤ 1)
    (hcol0 : 0 ≤ col) (hcol1 : col ≤ 1) (hac0 : 0 ≤ ac) (hac1 : ac ≤ 1) (hf0 : 0 ≤ f0c)
    (hf1 : f0c ≤ 1) (hμ0 : 0 ≤ μ) (h : ¬coatEarly ac μ) :
    |round32 (round32 (1 - round32 (cw * round32 (1 - col))) * round32 (round32 (1 - cw) +
      round32 (cw * stripPass32 ac f0c μ (max 0 (1 - u))))) - coatC cw col u ac f0c μ| ≤
      (122891/34359738368 : ℚ) := by
  have mcw : |cw| ≤ 1 := abs_le.mpr ⟨by linarith, hcw1⟩
  have mcol : |col| ≤ 1 := abs_le.mpr ⟨by linarith, hcol1⟩
  have rP := stripPass32_error_tight ac f0c μ (max 0 (1 - u)) hac0 hac1 hf0 hf1 hμ0
  have hm := stripC_mid_mem_one (pass := max 0 (1 - u)) h hac0 hac1 hf0 hf1 hμ0
  have mP : |stripC ac f0c μ (max 0 (1 - u)) (prevQ ac f0c μ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  unfold coatC
  have ctr0 : |cw - cw| ≤ 0 := by simp
  have ctr1 : |col - col| ≤ 0 := by simp
  have ctr2 : |(1 : ℚ) - (1 : ℚ)| ≤ 0 := by simp
  have ctm2 : |(1 : ℚ)| ≤ (1 : ℚ) := by norm_num
  obtain ⟨ctf3, hctf3⟩ : ∃ ξ : ℚ, ξ = round32 ((1 : ℚ) - col) := ⟨_, rfl⟩
  obtain ⟨cte3, hcte3⟩ : ∃ ξ : ℚ, ξ = (1 : ℚ) - col := ⟨_, rfl⟩
  have ctm3 : |cte3| ≤ (1 : ℚ) := by rw [hcte3]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ctr3 : |ctf3 - cte3| ≤ (4097/68719476736 : ℚ) := by rw [hctf3, hcte3]; exact st_round (Q := (1 : ℚ)) (by rw [← hcte3]; exact ctm3) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨ctf4, hctf4⟩ : ∃ ξ : ℚ, ξ = round32 (cw * ctf3) := ⟨_, rfl⟩
  obtain ⟨cte4, hcte4⟩ : ∃ ξ : ℚ, ξ = cw * cte3 := ⟨_, rfl⟩
  have ctm4 : |cte4| ≤ (1 : ℚ) := by rw [hcte4]; exact mag_mul mcw ctm3 (by norm_num)
  have ctr4 : |ctf4 - cte4| ≤ (4097/34359738368 : ℚ) := by rw [hctf4, hcte4]; exact st_mul ctr0 ctr3 mcw ctm3 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨ctf5, hctf5⟩ : ∃ ξ : ℚ, ξ = round32 ((1 : ℚ) - ctf4) := ⟨_, rfl⟩
  obtain ⟨cte5, hcte5⟩ : ∃ ξ : ℚ, ξ = (1 : ℚ) - cte4 := ⟨_, rfl⟩
  have ctm5 : |cte5| ≤ (1 : ℚ) := by rw [hcte5]; rw [hcte4, hcte3]; exact abs_le.mpr ⟨by nlinarith [mul_nonneg hcw0 hcol0], by nlinarith [mul_nonneg hcw0 (sub_nonneg.2 hcol1)]⟩
  have ctr5 : |ctf5 - cte5| ≤ (16387/68719476736 : ℚ) := by rw [hctf5, hcte5]; exact st_sub ctr2 ctr4 ctm2 ctm4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨ctf6, hctf6⟩ : ∃ ξ : ℚ, ξ = round32 ((1 : ℚ) - cw) := ⟨_, rfl⟩
  obtain ⟨cte6, hcte6⟩ : ∃ ξ : ℚ, ξ = (1 : ℚ) - cw := ⟨_, rfl⟩
  have ctm6 : |cte6| ≤ (1 : ℚ) := by rw [hcte6]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ctr6 : |ctf6 - cte6| ≤ (4097/68719476736 : ℚ) := by rw [hctf6, hcte6]; exact st_round (Q := (1 : ℚ)) (by rw [← hcte6]; exact ctm6) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨ctf7, hctf7⟩ : ∃ ξ : ℚ, ξ = round32 (cw * stripPass32 ac f0c μ (max 0 (1 - u))) := ⟨_, rfl⟩
  obtain ⟨cte7, hcte7⟩ : ∃ ξ : ℚ, ξ = cw * stripC ac f0c μ (max 0 (1 - u)) (prevQ ac f0c μ) := ⟨_, rfl⟩
  have ctm7 : |cte7| ≤ (1 : ℚ) := by rw [hcte7]; exact mag_mul mcw mP (by norm_num)
  have ctr7 : |ctf7 - cte7| ≤ (192525/68719476736 : ℚ) := by rw [hctf7, hcte7]; exact st_mul ctr0 rP mcw mP (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨ctf8, hctf8⟩ : ∃ ξ : ℚ, ξ = round32 (ctf6 + ctf7) := ⟨_, rfl⟩
  obtain ⟨cte8, hcte8⟩ : ∃ ξ : ℚ, ξ = cte6 + cte7 := ⟨_, rfl⟩
  have ctm8 : |cte8| ≤ (2 : ℚ) := by rw [hcte8]; exact mag_add ctm6 ctm7 (by norm_num)
  have ctr8 : |ctf8 - cte8| ≤ (204815/68719476736 : ℚ) := by rw [hctf8, hcte8]; exact st_add ctr6 ctr7 ctm6 ctm7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨ctf9, hctf9⟩ : ∃ ξ : ℚ, ξ = round32 (ctf5 * ctf8) := ⟨_, rfl⟩
  obtain ⟨cte9, hcte9⟩ : ∃ ξ : ℚ, ξ = cte5 * cte8 := ⟨_, rfl⟩
  have ctm9 : |cte9| ≤ (2 : ℚ) := by rw [hcte9]; exact mag_mul ctm5 ctm8 (by norm_num)
  have ctr9 : |ctf9 - cte9| ≤ (122891/34359738368 : ℚ) := by rw [hctf9, hcte9]; exact st_mul ctr5 ctr8 ctm5 ctm8 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact ctr9

/-- The compiled `lbs_coat_skin_through` is within (122891/34359738368 : ℚ) (about 3.6e-6) of the exact coat factor
under the hypotheses of `coat32_error`, which gave 2.8e-4. -/
theorem coat32_error_tight (cw col u ac f0c μ : ℚ) (hcw0 : 0 ≤ cw) (hcw1 : cw ≤ 1)
    (hcol0 : 0 ≤ col) (hcol1 : col ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hac0 : 0 ≤ ac)
    (hac1 : ac ≤ 1) (hf0 : 0 ≤ f0c) (hf1 : f0c ≤ 1) (hμ0 : 0 ≤ μ) :
    |coat32 cw col u ac f0c μ - coatC cw col u ac f0c μ| ≤ (122891/34359738368 : ℚ) := by
  unfold coat32
  dsimp only
  split_ifs with h
  · have hC : coatC cw col u ac f0c μ = (1 - cw * (1 - col)) * max 0 (1 - cw * u) := by
      unfold coatC
      rw [stripC_early h, max_eq_right (by linarith), max_eq_right (by nlinarith)]
      ring
    rw [hC]
    exact (coat32_early_error cw col u hcw0 hcw1 hcol0 hcol1 hu0 hu1).trans (by norm_num)
  · rw [stripPass32_pass_irrel h _ (max 0 (1 - u))]
    exact (coat32_main_error_tight cw col u ac f0c μ hcw0 hcw1 hcol0 hcol1 hac0 hac1 hf0 hf1 hμ0
      h).trans (by norm_num)


/-! ### Tighter profile: the knot spans of each roughness interval -/

/-- Every exact knot of `skin_profile.inc` is at most 33/5 in magnitude on the unit box. -/
theorem knotQ_mag (j k : ℕ) {D v h : ℚ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : |knotQ j k D v h| ≤ 33/5 := by
  unfold knotQ
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- On each roughness interval the two knots of a coefficient differ by at most 11/5 on the unit box
(the generic bound is 109/5). -/
theorem knotQ_span (j k : ℕ) (hj : j ≤ 2) {D v h : ℚ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : |knotQ (j + 1) k D v h - knotQ j k D v h| ≤ 11/5 := by
  unfold knotQ
  split_ifs <;> first | (exfalso; omega) | (rw [abs_le]; constructor <;> linarith)

theorem interp_error_tight (lo lo' hi hi' t t' : ℚ) (mlo : |lo| ≤ (33/5 : ℚ)) (rlo : |lo' - lo| ≤ (420261/68719476736 : ℚ))
    (mhi : |hi| ≤ (33/5 : ℚ)) (rhi : |hi' - hi| ≤ (420261/68719476736 : ℚ)) (md : |hi - lo| ≤ (11/5 : ℚ)) (mt : |t| ≤ 1)
    (rt : |t' - t| ≤ (62813/68719476736 : ℚ)) :
    |round32 (lo' + round32 (t' * round32 (hi' - lo'))) - (lo + t * (hi - lo))| ≤ (1498099/68719476736 : ℚ) := by
  obtain ⟨itf0, hitf0⟩ : ∃ ξ : ℚ, ξ = round32 (hi' - lo') := ⟨_, rfl⟩
  obtain ⟨ite0, hite0⟩ : ∃ ξ : ℚ, ξ = hi - lo := ⟨_, rfl⟩
  have itm0 : |ite0| ≤ (11/5 : ℚ) := by rw [hite0]; exact md
  have itr0 : |itf0 - ite0| ≤ (447295/34359738368 : ℚ) := by rw [hitf0, hite0]; exact st_sub rhi rlo mhi mlo (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨itf1, hitf1⟩ : ∃ ξ : ℚ, ξ = round32 (t' * itf0) := ⟨_, rfl⟩
  obtain ⟨ite1, hite1⟩ : ∃ ξ : ℚ, ξ = t * ite0 := ⟨_, rfl⟩
  have itm1 : |ite1| ≤ (11/5 : ℚ) := by rw [hite1]; exact mag_mul mt itm0 (by norm_num)
  have itr1 : |itf1 - ite1| ≤ (1041793/68719476736 : ℚ) := by rw [hitf1, hite1]; exact st_mul rt itr0 mt itm0 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨itf2, hitf2⟩ : ∃ ξ : ℚ, ξ = round32 (lo' + itf1) := ⟨_, rfl⟩
  obtain ⟨ite2, hite2⟩ : ∃ ξ : ℚ, ξ = lo + ite1 := ⟨_, rfl⟩
  have itm2 : |ite2| ≤ (44/5 : ℚ) := by rw [hite2]; exact mag_add mlo itm1 (by norm_num)
  have itr2 : |itf2 - ite2| ≤ (1498099/68719476736 : ℚ) := by rw [hitf2, hite2]; exact st_add rlo itr1 mlo itm1 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact itr2

theorem coef32_error_tight (j k : ℕ) (hj : j ≤ 2) {D D' v h h' t t' : ℚ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (rD : |D' - D| ≤ (47105/34359738368 : ℚ)) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (rh : |h' - h| ≤ (3/16777216 : ℚ)) (mt : |t| ≤ 1) (rt : |t' - t| ≤ (62813/68719476736 : ℚ)) :
    |coef32 (knot32 j k D' v h') (knot32 (j + 1) k D' v h') t' -
      coefficient (knotQ j k D v h) (knotQ (j + 1) k D v h) t| ≤ (1498099/68719476736 : ℚ) := by
  have mD : |D| ≤ 1 := abs_le.mpr ⟨by linarith, hD1⟩
  have mv : |v| ≤ 1 := abs_le.mpr ⟨by linarith, hv1⟩
  have mh : |h| ≤ 1 := abs_le.mpr ⟨by linarith, hh1⟩
  have rlo := (knot32_error j k mD rD mv mh rh).1
  have rhi := (knot32_error (j + 1) k mD rD mv mh rh).1
  have ri := interp_error_tight _ _ _ _ _ _ (knotQ_mag j k hD0 hD1 hv0 hv1 hh0 hh1) rlo
    (knotQ_mag (j + 1) k hD0 hD1 hv0 hv1 hh0 hh1) rhi (knotQ_span j k hj hD0 hD1 hv0 hv1 hh0 hh1) mt rt
  have rc : |round32 (1/100) - (1/100 : ℚ)| ≤ (1498099/68719476736 : ℚ) :=
    st_const _ (by norm_num) (by norm_num [u32q, eta32q, pow2])
  unfold coef32 coefficient
  exact err_min (by simp : |(7/2 : ℚ) - 7/2| ≤ 0) (err_max rc ri (by norm_num) (by norm_num))
    (by norm_num) le_rfl

/-- The compiled `lbs_skin_profile` is within (9625/16777216 : ℚ) (about 5.7e-04) of the exact profile under the
hypotheses of `profile32_error`, which gave 8.5e-4. -/
theorem profile32_error_tight (τ v ρ r mi mo : ℚ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1000) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hρ : (1 / 2 ^ 60 : ℚ) ≤ ρ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hmi0 : 0 ≤ mi)
    (hmi1 : mi ≤ 1) (hmo0 : 0 ≤ mo) (hmo1 : mo ≤ 1) :
    |profile32 τ v ρ r mi mo - profileQ τ v ρ r mi mo| ≤ (9625/16777216 : ℚ) := by
  have rD : |dermD32 τ v ρ - dermDQ τ v ρ| ≤ (47105/34359738368 : ℚ) :=
    (dermD32_error τ v ρ hτ0 hτ1 hv0 hv1 hρ).trans (by norm_num)
  have hD : 0 ≤ dermDQ τ v ρ ∧ dermDQ τ v ρ ≤ 1 := by
    unfold dermDQ; split_ifs
    · exact ⟨le_max_left _ _, clamp01Q_le_one _⟩
    · exact ⟨le_rfl, by norm_num⟩
  have hm := h_mem hτ0
  have rh := h32_error τ hτ0 hτ1
  have rt := t32_error r hr0 hr1
  have mt := tQ_mem r
  have hj := jOf_le r
  have e0 := coef32_error_tight (jOf r) 0 hj hD.1 hD.2 rD hv0 hv1 hm.1 hm.2 rh mt rt
  have e1 := coef32_error_tight (jOf r) 1 hj hD.1 hD.2 rD hv0 hv1 hm.1 hm.2 rh mt rt
  have e2 := coef32_error_tight (jOf r) 2 hj hD.1 hD.2 rD hv0 hv1 hm.1 hm.2 rh mt rt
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
