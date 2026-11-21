import MtlxSpec.LobeErrorBridge

/-
# Generic (axiom-free) Fl side-condition discharge

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

The concrete Fresnel worked example discharges the `Fl` side conditions of `mul_Fl`, `add_Fl`,
`sub_Fl` and `div_Fl` with `native_decide` on rational literals.  This module gives generic,
kernel-checked alternatives for operands bounded in `[1/2, 2]` (normal range is then automatic
because `1/4 > 2⁻¹²⁶`, and finiteness because `4` is far below `maxFinite`).

They are the first step toward instantiating `fres_F` at UV-derived real directions; the full
generalization additionally requires a binary32 model for those directions, which the repo does
not yet have (`Binary32.roundRat` takes a `Rat`).
-/
set_option maxHeartbeats 1000000

namespace MtlxSpec.LobeError
open Binary32 Real LobeError

/-- Generic multiplication Fl fact: operands bounded in `[1/2, 2]` in magnitude. -/
theorem fl_mul_bounded (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hxlo : (1 / 2 : Rat) ≤ |value x|) (hxhi : |value x| ≤ (2 : Rat))
    (hylo : (1 / 2 : Rat) ≤ |value y|) (hyhi : |value y| ≤ (2 : Rat)) :
    exponent (mul x y).bits < 255 ∧
      Fl u24 ((value x : ℝ) * (value y : ℝ)) ((value (mul x y).bits : Rat) : ℝ) := by
  apply mul_Fl x y hx hy
  · right
    have hlo : (1 / 4 : Rat) ≤ |value x * value y| := by
      rw [abs_mul]
      nlinarith [mul_nonneg (by linarith : (0 : Rat) ≤ |value x| - 1 / 2)
        (by linarith : (0 : Rat) ≤ |value y| - 1 / 2)]
    have hp : pow2 (-126) ≤ (1 / 4 : Rat) := by norm_num [pow2]
    exact hp.trans hlo
  · have hhi : |value x * value y| ≤ (4 : Rat) := by
      rw [abs_mul]
      nlinarith [mul_nonneg (by linarith : (0 : Rat) ≤ 2 - |value x|) (abs_nonneg (value y))]
    have hb : (4 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    exact hhi.trans_lt hb

/-- Generic addition Fl fact for nonnegative operands in `[1/2, 2]`. -/
theorem fl_add_bounded (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hxlo : (1 / 2 : Rat) ≤ value x) (hxhi : value x ≤ (2 : Rat))
    (hylo : (1 / 2 : Rat) ≤ value y) (hyhi : value y ≤ (2 : Rat)) :
    exponent (add x y).bits < 255 ∧
      Fl u24 ((value x : ℝ) + (value y : ℝ)) ((value (add x y).bits : Rat) : ℝ) := by
  apply add_Fl x y hx hy
  · right
    have hlo : (1 / 2 : Rat) ≤ value x + value y := by linarith
    have hp : pow2 (-126) ≤ (1 / 2 : Rat) := by norm_num [pow2]
    rw [abs_of_nonneg (by linarith : (0 : Rat) ≤ value x + value y)]
    exact hp.trans hlo
  · have hhi : value x + value y ≤ (4 : Rat) := by linarith
    have hb : (4 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    rw [abs_of_nonneg (by linarith : (0 : Rat) ≤ value x + value y)]
    exact hhi.trans_lt hb

/-- Generic subtraction Fl fact; the difference must be zero or normal. -/
theorem fl_sub_bounded (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hxhi : |value x| ≤ (2 : Rat)) (hyhi : |value y| ≤ (2 : Rat))
    (hn : value x - value y = 0 ∨ pow2 (-126) ≤ |value x - value y|) :
    exponent (sub x y).bits < 255 ∧
      Fl u24 ((value x : ℝ) - (value y : ℝ)) ((value (sub x y).bits : Rat) : ℝ) := by
  apply sub_Fl x y hx hy hn
  have hi : |value x - value y| ≤ (4 : Rat) := by
    have ha : |value x - value y| ≤ |value x| + |value y| := abs_sub _ _
    nlinarith
  have hb : (4 : Rat) < magnitudeRat maxFinite + pow2 103 := by
    norm_num [magnitudeRat, maxFinite, pow2]
  exact hi.trans_lt hb

/-- Generic division Fl fact; denominator bounded away from zero. -/
theorem fl_div_bounded (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hylo : (1 / 2 : Rat) ≤ |value y|)
    (hxhi : |value x| ≤ (2 : Rat))
    (hn : value x / value y = 0 ∨ pow2 (-126) ≤ |value x / value y|) :
    exponent (div x y).bits < 255 ∧
      Fl u24 ((value x : ℝ) / (value y : ℝ)) ((value (div x y).bits : Rat) : ℝ) := by
  have hyexp : exponent y ≠ 255 := by omega
  have hv_eq : value y = (if sign y then -magnitudeRat (magnitude y) else magnitudeRat (magnitude y)) := by
    simp [value, toRat, hyexp]
  have hmag : magnitude y ≠ 0 := by
    intro hm
    have hv0 : value y = 0 := by rw [hv_eq, hm]; simp [magnitudeRat]
    have hypos : (0 : Rat) < |value y| := by linarith [hylo]
    rw [hv0] at hypos
    norm_num at hypos
  have hynz : isZero y = false := by
    unfold isZero
    simp [hmag]
  apply div_Fl x y hx hy hynz hn
  have hi : |value x / value y| ≤ (4 : Rat) := by
    rw [abs_div]
    have hden : (0 : Rat) < |value y| := by linarith
    rw [div_le_iff₀ hden]
    nlinarith [hxhi]
  have hb : (4 : Rat) < magnitudeRat maxFinite + pow2 103 := by
    norm_num [magnitudeRat, maxFinite, pow2]
  exact hi.trans_lt hb

end MtlxSpec.LobeError
