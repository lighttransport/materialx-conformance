import MtlxSpec.Extension.LightBsdfFilmBinary32
import MtlxSpec.Binary32Sqrt

/-! EXT-SUPPORT: EXT-004 — preparation of binary32 film amplitudes.
The square root certificate uses the returned value's squared residual, so
a backend can also supply a measured finite result in place of the model. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {a b c d : B} {x y z w : ℝ}

/-- Enclose a nonnegative root, including a zero result at underflow.
For zero use the input upper bound when it exceeds one. -/
def rootAt (a : B) (r : ℚ) : B :=
  ⟨r, if 0 < r then (|r*r-a.v|+a.e)/r else max 1 (a.v+a.e)⟩

theorem rootAt_covers (ha : a.covers x) (hx : 0 ≤ x) {r : ℚ} (hr : 0 ≤ r) :
    (rootAt a r).covers (Real.sqrt x) := by
  unfold B.covers rootAt at *
  dsimp only
  split
  next hp =>
    have h : (0 : ℝ) < r := by exact_mod_cast hp
    push_cast
    apply (le_div_iff₀ h).2
    calc
      _ ≤ |(r:ℝ)-Real.sqrt x| * |(r:ℝ)+Real.sqrt x| := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_abs_self _)
      _ = |(r:ℝ)*r-x| := by
        rw [← abs_mul]
        congr 1
        linear_combination -Real.sq_sqrt hx
      _ ≤ _ := (abs_sub_le _ (a.v:ℝ) _).trans (add_le_add le_rfl ha)
  next hp =>
    have hz := le_antisymm (le_of_not_gt hp) hr
    rw [hz, Rat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    push_cast
    by_cases hs : Real.sqrt x ≤ 1
    · exact hs.trans (le_max_left _ _)
    apply le_max_of_le_right
    nlinarith [Real.sq_sqrt hx, (abs_le.mp ha).1]

/-- Binary32 square root of a prepared input word, in the finite domain. -/
def root32 (a : B) : B :=
  rootAt a (Binary32.value (Binary32.sqrt (Binary32.roundRat a.v).bits).bits)

open Binary32 in
theorem root32_covers (ha : a.covers x) (hx : 0 ≤ x)
    (hf : exponent (roundRat a.v).bits < 255)
    (hs : sign (roundRat a.v).bits = false) : (root32 a).covers (Real.sqrt x) := by
  apply rootAt_covers ha hx
  cases hz : isZero (roundRat a.v).bits with
  | false =>
    rw [sqrt_positive_value _ hf hs hz]
    exact magnitudeRat_nonneg _
  | true =>
    have hn : isNaN (roundRat a.v).bits = false := by simp [isNaN, ne_of_lt hf]
    rw [sqrt_signed_zero _ hn hz]
    exact (finite_nonnegative_bounds _ hf hs).1

/-- A single rounding after the exact product and sum. -/
def B.fma (a b c : B) : B :=
  rnd (a.v*b.v+c.v) (|a.v| * b.e + a.e*(|b.v|+b.e) + c.e)

theorem B.covers.fma (ha : a.covers x) (hb : b.covers y) (hc : c.covers z) :
    (a.fma b c).covers (x*y+z) := by
  apply rnd_covers
  push_cast
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (product_error ha hb) hc)

/-- Real and imaginary components of (x + iy) / (z + iw), in the
separately rounded order used for the p amplitude in lb_film_metal. -/
def quotient32 (a b c d : B) : B × B :=
  let den := (c.mul c).add (d.mul d)
  (((a.mul c).add (b.mul d)).ratio den, ((b.mul c).sub (a.mul d)).ratio den)

theorem quotient32_covers (ha : a.covers x) (hb : b.covers y)
    (hc : c.covers z) (hd : d.covers w)
    (hden : ((c.mul c).add (d.mul d)).v ≠ 0)
    (hpos : 0 < z*z+w*w) (hpassive : x*x+y*y ≤ z*z+w*w) :
    (quotient32 a b c d).1.covers ((x*z+y*w)/(z*z+w*w)) ∧
    (quotient32 a b c d).2.covers ((y*z-x*w)/(z*z+w*w)) := by
  have hs : (x*z+y*w)^2 + (y*z-x*w)^2 ≤ (z*z+w*w)^2 := by
    linear_combination (z*z+w*w) * hpassive
  have bound (t : ℝ) (ht : t^2 ≤ (z*z+w*w)^2) : |t/(z*z+w*w)| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    nlinarith [sq_abs t]
  have h := (hc.mul hc).add (hd.mul hd)
  constructor
  · exact ratio_covers ((ha.mul hc).add (hb.mul hd)) h hden
      (bound _ (by nlinarith [sq_nonneg (y*z-x*w)])) (div_mul_cancel₀ _ hpos.ne').symm
  · exact ratio_covers ((hb.mul hc).sub (ha.mul hd)) h hden
      (bound _ (by nlinarith [sq_nonneg (x*z+y*w)])) (div_mul_cancel₀ _ hpos.ne').symm

end MtlxSpec.Extension.LightBsdfFilm.F32
