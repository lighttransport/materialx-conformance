import MtlxSpec.Binary32Error
import MtlxSpec.Binary32Sqrt
import MtlxSpec.LobeErrorCalculus

/-!
Bridge from the abstract rounding model `Fl` of `LobeErrorCalculus` to the executable binary32
semantics (`Binary32.add`, `mul`, `div`, `sqrt`).

`Fl u r rh` is `rh = r (1 + δ)`, `|δ| ≤ u`.  For results in the normal range
(`|r| ≥ 2⁻¹²⁶`, below overflow) the executable operations satisfy it with `u = 2⁻²⁴`.  Zero
results are exact.  Underflow to the subnormal range is the only case excluded, and it is
exactly the `2⁻¹⁵⁰` absolute term of `Binary32.*_global_error`.
-/

namespace MtlxSpec.LobeError
open MtlxSpec.Binary32

/-- `u = 2⁻²⁴`. -/
noncomputable abbrev u24 : ℝ := (2:ℝ)⁻¹ ^ 24

/-- A relative error bound is the rounding model. -/
theorem fl_of_abs {u r rh : ℝ} (hu : 0 ≤ u) (h : |rh - r| ≤ u * |r|) : Fl u r rh := by
  by_cases hr : r = 0
  · subst hr
    have : rh = 0 := by simpa using h
    exact ⟨0, by simpa using hu, by simp [this]⟩
  · refine ⟨(rh - r) / r, ?_, by field_simp; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hr)]; exact h

/-- A value at least `2⁻¹²⁶` lies in a normal binade. -/
theorem floor_normal (a : Rat) (ha : pow2 (-126) ≤ a) : floorMagnitude a / 8388608 ≠ 0 := by
  intro h0
  have ha0 : 0 ≤ a := le_trans (by norm_num [pow2]) ha
  obtain ⟨hb, hlo, hhi⟩ := floorMagnitude_spec a ha0
  have hlt : floorMagnitude a < 8388608 := by omega
  rcases hhi with he | hlt'
  · simp only [maxFinite] at he; omega
  · have hm := magnitudeRat_strictMono.monotone (show floorMagnitude a + 1 ≤ 8388608 by omega)
    have h126 : magnitudeRat 8388608 = pow2 (-126) := by norm_num [magnitudeRat, pow2]
    linarith

/-- Signed relative rounding error in the normal range. -/
theorem roundRat_relative (q : Rat) (hq : pow2 (-126) ≤ |q|)
    (hfinite : |q| < magnitudeRat maxFinite + pow2 103) (nz : Bool := false) :
    |value (roundRat q nz).bits - q| ≤ pow2 (-24) * |q| := by
  have hq0 : q ≠ 0 := by
    intro h; rw [h] at hq; norm_num [pow2] at hq
  rcases lt_or_gt_of_ne hq0 with hneg | hpos
  · rw [abs_of_neg hneg] at hfinite hq ⊢
    rw [roundRat_value_negative q hneg hfinite nz]
    have he : |-magnitudeRat (nearestMagnitude (-q)) - q| =
        |magnitudeRat (nearestMagnitude (-q)) - (-q)| := by rw [← abs_neg]; congr 1; ring
    rw [he]
    exact nearestMagnitude_relative_error (-q) (by linarith) hfinite (floor_normal (-q) hq)
  · rw [abs_of_pos hpos] at hfinite hq ⊢
    rw [roundRat_value_positive q hpos hfinite nz]
    exact nearestMagnitude_relative_error q hpos.le hfinite (floor_normal q hq)

theorem u24_nonneg : 0 ≤ u24 := by unfold u24; positivity

theorem fl_of_rat {q r : Rat} (h : |r - q| ≤ pow2 (-24) * |q|) :
    Fl u24 (q : ℝ) (r : ℝ) := by
  apply fl_of_abs u24_nonneg
  have h' : ((|r - q| : Rat) : ℝ) ≤ ((pow2 (-24) * |q| : Rat) : ℝ) := by exact_mod_cast h
  have hp : ((pow2 (-24) : Rat) : ℝ) = u24 := by norm_num [pow2, u24]
  push_cast at h'
  rw [hp] at h'
  exact h'

/-- Result of rounding a quantity that is zero or in the normal range. -/
theorem round_Fl (q : Rat) (nz : Bool)
    (hn : q = 0 ∨ pow2 (-126) ≤ |q|) (hfin : |q| < magnitudeRat maxFinite + pow2 103) :
    exponent (roundRat q nz).bits < 255 ∧ Fl u24 (q : ℝ) ((value (roundRat q nz).bits : Rat) : ℝ) := by
  refine ⟨roundRat_finite_below_overflow q hfin nz, ?_⟩
  rcases hn with h0 | hq
  · subst h0
    rw [roundRat_value_zero]
    exact fl_of_abs u24_nonneg (by simp)
  · exact fl_of_rat (roundRat_relative q hq hfin nz)

theorem mul_Fl (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hn : value x * value y = 0 ∨ pow2 (-126) ≤ |value x * value y|)
    (hfin : |value x * value y| < magnitudeRat maxFinite + pow2 103) :
    exponent (mul x y).bits < 255 ∧
      Fl u24 ((value x : ℝ) * (value y : ℝ)) ((value (mul x y).bits : Rat) : ℝ) := by
  rw [mul_of_finite x y hx hy]
  have := round_Fl (value x * value y) (sign x != sign y) hn hfin
  push_cast at this; exact this

theorem add_Fl (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hn : value x + value y = 0 ∨ pow2 (-126) ≤ |value x + value y|)
    (hfin : |value x + value y| < magnitudeRat maxFinite + pow2 103) :
    exponent (add x y).bits < 255 ∧
      Fl u24 ((value x : ℝ) + (value y : ℝ)) ((value (add x y).bits : Rat) : ℝ) := by
  rw [add_of_finite x y hx hy]
  have := round_Fl (value x + value y) (sign x && sign y) hn hfin
  push_cast at this; exact this

theorem sub_Fl (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hn : value x - value y = 0 ∨ pow2 (-126) ≤ |value x - value y|)
    (hfin : |value x - value y| < magnitudeRat maxFinite + pow2 103) :
    exponent (sub x y).bits < 255 ∧
      Fl u24 ((value x : ℝ) - (value y : ℝ)) ((value (sub x y).bits : Rat) : ℝ) := by
  have hn' : exponent (negate y) < 255 := by simpa only [exponent_negate] using hy
  have hv := value_negate y hy
  have h1 : value x + value (negate y) = 0 ∨ pow2 (-126) ≤ |value x + value (negate y)| := by
    rw [hv, ← sub_eq_add_neg]; exact hn
  have h2 : |value x + value (negate y)| < magnitudeRat maxFinite + pow2 103 := by
    rw [hv, ← sub_eq_add_neg]; exact hfin
  have := add_Fl x (negate y) hx hn' h1 h2
  rw [hv] at this
  simpa only [sub, Rat.cast_add, Rat.cast_neg, sub_eq_add_neg] using this

theorem div_Fl (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255) (hnz : isZero y = false)
    (hn : value x / value y = 0 ∨ pow2 (-126) ≤ |value x / value y|)
    (hfin : |value x / value y| < magnitudeRat maxFinite + pow2 103) :
    exponent (div x y).bits < 255 ∧
      Fl u24 ((value x : ℝ) / (value y : ℝ)) ((value (div x y).bits : Rat) : ℝ) := by
  rw [div_of_finite_nonzero x y hx hy hnz]
  have := round_Fl (value x / value y) (sign x != sign y) hn hfin
  push_cast at this; exact this

/-- Square root of a positive finite input: the result is always normal, so there is no side condition. -/
theorem sqrt_Fl (x : Bits) (hx : exponent x < 255) (hs : sign x = false) (hz : isZero x = false) :
    exponent (sqrt x).bits < 255 ∧
      Fl u24 (Real.sqrt (value x : ℝ)) ((value (sqrt x).bits : Rat) : ℝ) := by
  have ha := positive_finite_value_min x hx hs hz
  have hv := value_nonnegative_of_sign_false x hx hs
  have hmax : value x ≤ magnitudeRat maxFinite := by
    rw [hv]; exact magnitudeRat_strictMono.monotone (finite_magnitude_le x hx)
  have ha0 : 0 ≤ value x := by rw [hv]; exact magnitudeRat_nonneg _
  have hnear := sqrtNearest_le_max (value x) ha0 hmax
  have hfl := sqrtFloor_normal (value x) ha hmax
  refine ⟨(sqrt_positive_finite_normal x hx hs hz).2, ?_⟩
  rw [sqrt_of_finite_positive x hx hs hz, value_pack false _ hnear]
  simp only [Bool.false_eq_true, ite_false]
  apply fl_of_abs u24_nonneg
  have h1 := sqrtNearest_half_ulp (value x) ha0 hmax
  have h2 := normal_half_ulp (sqrtFloor (value x)) (by omega)
  have h3 := (sqrtFloor_real_bracket (value x) ha0 hmax).1
  have h2r : ((ulp (sqrtFloor (value x)) : Rat) : ℝ) / 2 ≤
      u24 * (magnitudeRat (sqrtFloor (value x)) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at this
    have hp : ((pow2 (-24) : Rat) : ℝ) = u24 := by norm_num [pow2, u24]
    rw [hp] at this; exact this
  have hsq : 0 ≤ Real.sqrt (value x : ℝ) := Real.sqrt_nonneg _
  rw [abs_of_nonneg hsq]
  exact h1.trans (h2r.trans (mul_le_mul_of_nonneg_left h3 u24_nonneg))

/-! ### The calculus rules instantiated with the executable operations -/

theorem f32_mul_rel {a b : ℝ} {X Y : ℝ} (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : Rel X (value x : ℝ) a) (hY : Rel Y (value y : ℝ) b)
    (hn : value x * value y = 0 ∨ pow2 (-126) ≤ |value x * value y|)
    (hfin : |value x * value y| < magnitudeRat maxFinite + pow2 103) :
    Rel (X * Y) ((value (mul x y).bits : Rat) : ℝ) ((1 + a) * (1 + b) * (1 + u24) - 1) :=
  rel_mul u24_nonneg ha hb hX hY (mul_Fl x y hx hy hn hfin).2

theorem f32_div_rel {a b : ℝ} {X Y : ℝ} (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hnz : isZero y = false) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b < 1) (hY0 : Y ≠ 0)
    (hX : Rel X (value x : ℝ) a) (hY : Rel Y (value y : ℝ) b)
    (hn : value x / value y = 0 ∨ pow2 (-126) ≤ |value x / value y|)
    (hfin : |value x / value y| < magnitudeRat maxFinite + pow2 103) :
    Rel (X / Y) ((value (div x y).bits : Rat) : ℝ) (((1 + a) * (1 + u24) + b - 1) / (1 - b) + 0) :=
  rel_div u24_nonneg ha hb hb1 hY0 hX hY (div_Fl x y hx hy hnz hn hfin).2

theorem f32_add_rel {a b : ℝ} {X Y : ℝ} (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hX : Rel X (value x : ℝ) a) (hY : Rel Y (value y : ℝ) b)
    (hn : value x + value y = 0 ∨ pow2 (-126) ≤ |value x + value y|)
    (hfin : |value x + value y| < magnitudeRat maxFinite + pow2 103) :
    Rel (X + Y) ((value (add x y).bits : Rat) : ℝ) (max a b + u24 * (1 + max a b)) :=
  rel_add_nonneg u24_nonneg ha hb hX0 hY0 hX hY (add_Fl x y hx hy hn hfin).2

theorem f32_sqrt_rel {a : ℝ} {X : ℝ} (x : Bits) (hx : exponent x < 255) (hs : sign x = false)
    (hz : isZero x = false) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hX0 : 0 ≤ X)
    (hX : Rel X (value x : ℝ) a) :
    Rel (Real.sqrt X) ((value (sqrt x).bits : Rat) : ℝ) (a + u24 * (1 + a)) :=
  rel_sqrt u24_nonneg ha ha1 hX0 hX (sqrt_Fl x hx hs hz).2

end MtlxSpec.LobeError
