import MtlxSpec.FresnelFlChain

/-
# Binary32 encoding of real direction components

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

`roundRealNear` maps a real direction component `x` with `1/4 <= |x| <= 1` to binary32 `Bits`
by rational approximation followed by `roundRat`.  `roundRealNear_rel` proves the encoding
approximates `x` within `3 * u24` relative error, using `roundRat_relative` (valid because the
chosen rational is normal and finite).  This supplies the `Rel` hypotheses needed to
instantiate `fresnel_fl_chain` for real UV-derived directions.
-/
set_option maxHeartbeats 1000000
namespace MtlxSpec.LobeError
open Binary32 Real

/-- Rational approximation of a real in [1/4,1] within one binary32 ulp. -/
theorem exists_rat_near (x : ℝ) (hxlo : (1 / 4 : ℝ) ≤ |x|) (hxhi : |x| ≤ 1) :
    ∃ q : ℚ, |(q : ℝ) - x| ≤ u24 * |x| ∧ |q| ≤ 2 ∧ pow2 (-126) ≤ |q| := by
  let δ : ℝ := u24 * |x|
  have hδpos : (0 : ℝ) < δ := by
    have hu : (0 : ℝ) < u24 := by norm_num [u24]
    have hxpos : (0 : ℝ) < |x| := lt_of_lt_of_le (by norm_num) hxlo
    exact mul_pos hu hxpos
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
  have hqa' : x - u24 * |x| < (q : ℝ) := by simpa [δ] using hqa
  have hqb' : (q : ℝ) < x + u24 * |x| := by simpa [δ] using hqb
  have hclose : |(q : ℝ) - x| ≤ u24 * |x| := by
    rw [abs_le]
    constructor <;> linarith
  have hqhiR : |(q : ℝ)| ≤ 2 := by
    have ht := abs_sub_le (q : ℝ) x 0
    rw [sub_zero, sub_zero] at ht
    have hu1 : u24 ≤ (1 : ℝ) := by norm_num [u24]
    nlinarith [ht, hclose, hxhi, abs_nonneg x]
  have hqloR : (1 / 5 : ℝ) ≤ |(q : ℝ)| := by
    have ht : |x| - |(q : ℝ)| ≤ |x - (q : ℝ)| := abs_sub_abs_le_abs_sub x (q : ℝ)
    have hclose' : |x - (q : ℝ)| ≤ u24 * |x| := by simpa [abs_sub_comm] using hclose
    have hu : u24 = (1 / 16777216 : ℝ) := by norm_num [u24]
    rw [hu] at hclose'
    have hcoef : (1 / 5 : ℝ) ≤ (1 - 1 / 16777216) * (1 / 4) := by norm_num
    nlinarith [ht, hclose', hxlo, hcoef, abs_nonneg (q : ℝ)]
  refine ⟨q, hclose, ?_, ?_⟩
  · exact_mod_cast hqhiR
  · have hratR : ((pow2 (-126) : Rat) : ℝ) ≤ |(q : ℝ)| := by
      norm_num [pow2]
      linarith
    exact_mod_cast hratR

/-- Binary32 encoding of a real direction component. -/
noncomputable def roundRealNear (x : ℝ) (hxlo : (1 / 4 : ℝ) ≤ |x|) (hxhi : |x| ≤ 1) : Bits :=
  (roundRat (Classical.choose (exists_rat_near x hxlo hxhi))).bits

/-- The encoding approximates the real within 3 ulps (relative). -/
theorem roundRealNear_rel (x : ℝ) (hxlo : (1 / 4 : ℝ) ≤ |x|) (hxhi : |x| ≤ 1) :
    Rel x ((value (roundRealNear x hxlo hxhi) : Rat) : ℝ) (3 * u24) := by
  let q := Classical.choose (exists_rat_near x hxlo hxhi)
  have hspec := Classical.choose_spec (exists_rat_near x hxlo hxhi)
  have hqfin : |q| < magnitudeRat maxFinite + pow2 103 := by
    have hb : (2 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    exact hspec.2.1.trans_lt hb
  have hround := roundRat_relative q hspec.2.2 hqfin false
  have hroundR : |((value (roundRat q false).bits : Rat) : ℝ) - (q : ℝ)| ≤
      u24 * |(q : ℝ)| := by
    have hcast : ((|value (roundRat q false).bits - q| : Rat) : ℝ) ≤
        ((pow2 (-24) * |q| : Rat) : ℝ) := by exact_mod_cast hround
    norm_num [pow2, u24] at hcast ⊢
    exact hcast
  have hqr : |(q : ℝ) - x| ≤ u24 * |x| := hspec.1
  have hqabs : |(q : ℝ)| ≤ 2 := by exact_mod_cast hspec.2.1
  unfold Rel roundRealNear
  calc |((value (roundRat q false).bits : Rat) : ℝ) - x| ≤
      |((value (roundRat q false).bits : Rat) : ℝ) - (q : ℝ)| + |(q : ℝ) - x| := by
        have := abs_sub_le ((value (roundRat q false).bits : Rat) : ℝ) (q : ℝ) x
        simpa using this
    _ ≤ u24 * |(q : ℝ)| + u24 * |x| := add_le_add hroundR hqr
    _ ≤ u24 * 2 * |x| + u24 * |x| := by
      have hu0 : (0 : ℝ) ≤ u24 := by norm_num [u24]
      have hqabs2 : |(q : ℝ)| ≤ 2 * |x| := by
        have ht := abs_sub_le (q : ℝ) x 0
        rw [sub_zero, sub_zero] at ht
        have hu1 : u24 ≤ (1 : ℝ) := by norm_num [u24]
        nlinarith [ht, hqr, abs_nonneg x, hu1]
      nlinarith [mul_le_mul_of_nonneg_left hqabs2 hu0]
    _ = (3 * u24) * |x| := by ring

end MtlxSpec.LobeError
