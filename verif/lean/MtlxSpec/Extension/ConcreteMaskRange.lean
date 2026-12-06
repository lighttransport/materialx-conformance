import Mathlib
import MtlxSpec.Extension.ConcreteG2Derived
import MtlxSpec.Extension.ConcreteMaskFl

/-!
EXT-SUPPORT: EXT-001 — derived bounds for the Smith radicand steps.

Step 1 of the mask-range companion: the two bounds on `w = fl(1 − a2)` that the
product chain needs,

* `oneSubA2_nonneg : 0 ≤ value w` for `a2 ≤ 1` (rounding a nonnegative quantity),
* `oneSubA2_le_one_plus : value w ≤ 1 + 2⁻²⁴` for `a2 ∈ [2⁻⁶, 1]`.

Both are stated in `Rat` (`pow2 (-24)`, not the real `u24`) so no ℝ→ℚ cast is
needed; `Fl_bounds` is used once, inside `oneSubA2_le_one_plus`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Binary32

/-- `w = 1 − a2` is nonnegative for `a2 ≤ 1`. -/
theorem oneSubA2_nonneg (a2 : Bits) (ha2 : exponent a2 < 255)
    (ha2nn : (0 : Rat) ≤ value a2) (ha2hi : value a2 ≤ 1) :
    (0 : Rat) ≤ value (sub oneBits a2).bits := by
  have hone : exponent oneBits < 255 := by decide +kernel
  have hneg : exponent (negate a2) < 255 := by simpa only [exponent_negate] using ha2
  have hq0 : (0 : Rat) ≤ value oneBits + value (negate a2) := by
    rw [oneBits_value, value_negate a2 ha2]
    linarith
  have hfin : |value oneBits + value (negate a2)| < magnitudeRat maxFinite + pow2 103 := by
    rw [oneBits_value, value_negate a2 ha2, abs_of_nonneg (by linarith)]
    have hb : (1 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith [ha2nn, hb]
  have hfin' : value oneBits + value (negate a2) < magnitudeRat maxFinite + pow2 103 := by
    rwa [abs_of_nonneg (by linarith)] at hfin
  rw [sub, add_of_finite oneBits (negate a2) hone hneg]
  exact roundRat_value_nonneg _ hq0 hfin' _

/-- `w = fl(1 − a2) ≤ 1 + 2⁻²⁴` for `a2 ∈ [2⁻⁶, 1]`. -/
theorem oneSubA2_le_one_plus (a2 : Bits) (ha2 : exponent a2 < 255)
    (ha2lo : pow2 (-6) ≤ value a2) (ha2hi : value a2 ≤ 1) :
    value (sub oneBits a2).bits ≤ 1 + pow2 (-24) := by
  have hq : (0 : Rat) < pow2 (-6) := by norm_num [pow2]
  have h0 : (0 : Rat) ≤ value a2 := le_trans hq.le ha2lo
  have hf : Fl u24 ((1 : ℝ) - (value a2 : ℝ))
      ((value (sub oneBits a2).bits : Rat) : ℝ) :=
    (distributionOneSubFlChain a2 ha2 h0 ha2hi).2
  have ha2R1 : (value a2 : ℝ) ≤ 1 := by exact_mod_cast ha2hi
  have ha2R0 : (0 : ℝ) ≤ (value a2 : ℝ) := by exact_mod_cast h0
  have hr0 : (0 : ℝ) ≤ 1 - (value a2 : ℝ) := by linarith
  have hb := (Fl_bounds hf hr0).2
  have hle : (1 : ℝ) - (value a2 : ℝ) ≤ 1 := by linarith
  have hcoef : (0 : ℝ) ≤ 1 + u24 := by positivity
  have hstep : (1 + u24) * (1 - (value a2 : ℝ)) ≤ (1 + u24) * 1 :=
    mul_le_mul_of_nonneg_left hle hcoef
  have hres : ((value (sub oneBits a2).bits : Rat) : ℝ) ≤
      ((1 + pow2 (-24) : Rat) : ℝ) := by
    have hcast : ((1 + pow2 (-24) : Rat) : ℝ) = 1 + u24 := by
      push_cast
      norm_num [u24, pow2]
    rw [hcast]
    linarith [hb, hstep]
  exact_mod_cast hres

/-- A rounded product of nonnegative values: finite, nonnegative, and at most
`B + 2⁻²⁴` when the exact product is at most `B` (with `B ≤ 2 − 2⁻²⁴`). -/
theorem mulRangeOfProd (x y : Bits) (B : Rat)
    (hx : exponent x < 255) (hy : exponent y < 255)
    (hB2 : B ≤ 2 - pow2 (-24)) (hq0 : (0 : Rat) ≤ value x * value y)
    (hqB : value x * value y ≤ B) :
    exponent (mul x y).bits < 255 ∧
    (0 : Rat) ≤ value (mul x y).bits ∧ value (mul x y).bits ≤ B + pow2 (-24) := by
  have m24 : (pow2 (-24) : Rat) = 1 / 16777216 := by norm_num [pow2]
  rw [m24] at hB2 ⊢
  have hq2 : value x * value y < 2 := by linarith
  have hfin : value x * value y < magnitudeRat maxFinite + pow2 103 := by
    have hb : (2 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_of_finite x y hx hy]
    exact roundRat_finite_below_overflow _ (by rw [abs_of_nonneg hq0]; exact hfin) _
  · rw [mul_of_finite x y hx hy]
    exact roundRat_value_nonneg _ hq0 hfin _
  · rw [mul_of_finite x y hx hy]
    have hsmall0 : |value (roundRat (value x * value y) (sign x != sign y)).bits -
        value x * value y| ≤ pow2 (-24) :=
      roundRat_small_error (value x * value y) (by rw [abs_of_nonneg hq0]; exact hq2) _
    have hsmall := abs_le.mp hsmall0
    rw [m24] at hsmall
    have hmain : value (roundRat (value x * value y) (sign x != sign y)).bits ≤
        B + 1 / 16777216 := by linarith [hsmall.2, hqB]
    exact hmain

/-- Radicand `q = a2 + (w·v)·v` and its `sqrt`, for `a2 ∈ [2⁻⁶,1]`,
`v ∈ [0,1]`. -/
theorem maskSqrtRange (a2 v : Bits)
    (ha2 : exponent a2 < 255) (hv : exponent v < 255)
    (ha2lo : pow2 (-6) ≤ value a2) (ha2hi : value a2 ≤ 1)
    (hv0 : (0 : Rat) ≤ value v) (hvhi : value v ≤ 1) :
    let w := sub oneBits a2
    let wv := mul w.bits v
    let wvv := mul wv.bits v
    let q := add a2 wvv.bits
    exponent (sqrt q.bits).bits < 255 ∧
    pow2 (-5) ≤ value (sqrt q.bits).bits ∧ value (sqrt q.bits).bits ≤ 2 := by
  intro w wv wvv q
  have m24 : (pow2 (-24) : Rat) = 1 / 16777216 := by norm_num [pow2]
  have m16 : (pow2 (-16) : Rat) = 1 / 65536 := by norm_num [pow2]
  have m7 : (pow2 (-7) : Rat) = 1 / 128 := by norm_num [pow2]
  have m6 : (pow2 (-6) : Rat) = 1 / 64 := by norm_num [pow2]
  have m126 : (pow2 (-126) : Rat) = 1 / 85070591730234615865843651857942052864 := by
    norm_num [pow2]
  have hu : u24 ≤ 1 / 2 := by norm_num [u24]
  have h0 : (0 : Rat) ≤ value a2 := by rw [m6] at ha2lo; linarith
  have hwfin : exponent w.bits < 255 := (distributionOneSubFlChain a2 ha2 h0 ha2hi).1
  have hw_nn : (0 : Rat) ≤ value w.bits := oneSubA2_nonneg a2 ha2 h0 ha2hi
  have hw_le : value w.bits ≤ 1 + pow2 (-24) := oneSubA2_le_one_plus a2 ha2 ha2lo ha2hi
  rw [m24] at hw_le
  -- step 1: wv
  have hwv_prod : value w.bits * value v ≤ 1 + pow2 (-16) := by
    rw [m16]
    have h1 : value w.bits * value v ≤ (1 + 1 / 16777216) * 1 :=
      mul_le_mul hw_le hvhi hv0 (by norm_num)
    linarith [h1]
  have hwvB : (1 + pow2 (-16) : Rat) ≤ 2 - pow2 (-24) := by rw [m16, m24]; norm_num
  have hwv := mulRangeOfProd w.bits v (1 + pow2 (-16)) hwfin hv hwvB (by positivity) hwv_prod
  have hwv_le : value wv.bits ≤ 1 + pow2 (-16) + 1 / 16777216 := by
    have h := hwv.2.2
    rw [m24] at h
    linarith [h]
  -- step 2: wvv
  have hwvv_prod : value wv.bits * value v ≤ 1 + pow2 (-16) + 1 / 16777216 := by
    have h1 : value wv.bits * value v ≤ (1 + pow2 (-16) + 1 / 16777216) * 1 :=
      mul_le_mul hwv_le hvhi hv0 (by rw [m16]; norm_num)
    linarith [h1]
  have hwvvB : (1 + pow2 (-16) + 1 / 16777216 : Rat) ≤ 2 - pow2 (-24) := by
    rw [m16, m24]; norm_num
  have hwvv := mulRangeOfProd wv.bits v (1 + pow2 (-16) + 1 / 16777216) hwv.1 hv
    hwvvB (mul_nonneg hwv.2.1 hv0) hwvv_prod
  -- q = a2 + wvv
  have hqex_lo : (0 : Rat) < value a2 + value wvv.bits := by linarith [ha2lo, hwvv.2.1]
  have hqex_le : value a2 + value wvv.bits ≤ 3 := by
    have h3 : (1 + pow2 (-16) + 1 / 16777216 + 1 / 16777216 : Rat) ≤ 2 := by
      rw [m16]; norm_num
    linarith [ha2hi, hwvv.2.2, h3]
  have hqnorm : (pow2 (-126) : Rat) ≤ |value a2 + value wvv.bits| := by
    rw [abs_of_pos hqex_lo, m126]
    linarith [ha2lo, hwvv.2.1]
  have hq_n : value a2 + value wvv.bits = 0 ∨ pow2 (-126) ≤ |value a2 + value wvv.bits| :=
    Or.inr hqnorm
  have hq_f : |value a2 + value wvv.bits| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_pos hqex_lo]
    have hb : (3 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith [hqex_le, hb]
  have hq_exp : exponent q.bits < 255 := by
    show exponent (add a2 wvv.bits).bits < 255
    exact (add_Fl a2 wvv.bits ha2 hwvv.1 hq_n hq_f).1
  have hqrel : |value q.bits - (value a2 + value wvv.bits)| ≤
      pow2 (-24) * |value a2 + value wvv.bits| := by
    show |value (add a2 wvv.bits).bits - (value a2 + value wvv.bits)| ≤
      pow2 (-24) * |value a2 + value wvv.bits|
    rw [add_of_finite a2 wvv.bits ha2 hwvv.1]
    exact roundRat_relative _ hqnorm hq_f _
  rw [abs_of_pos hqex_lo] at hqrel
  have hqb := abs_le.mp hqrel
  rw [m24] at hqb
  have hq_lo : (pow2 (-7) : Rat) ≤ value q.bits := by
    rw [m7]
    have hq6 : (1 / 64 : Rat) ≤ value a2 + value wvv.bits := by linarith [ha2lo, hwvv.2.1]
    have hstep : (1 / 16777216 : Rat) * (value a2 + value wvv.bits) ≤
        (1 / 2 : Rat) * (value a2 + value wvv.bits) :=
      mul_le_mul_of_nonneg_right (by norm_num : (1 / 16777216 : Rat) ≤ 1 / 2) hqex_lo.le
    have hhalf : (1 / 2 : Rat) * (1 / 64) = 1 / 128 := by norm_num
    linarith [hqb.1, hstep, hq6, hhalf]
  have hq_hi : value q.bits ≤ 30001 / 10000 := by
    have hu3 : (1 / 16777216 : Rat) * (value a2 + value wvv.bits) ≤ 3 / 16777216 := by
      have hm := mul_le_mul_of_nonneg_left hqex_le (by norm_num : (0 : Rat) ≤ 1 / 16777216)
      linarith [hm]
    linarith [hqb.2, hqex_le, hu3]
  have hqpos : (0 : Rat) < value q.bits := by
    have h : (0 : Rat) < 1 / 128 := by norm_num
    rw [m7] at hq_lo
    linarith [hq_lo, h]
  have hsign : sign q.bits = false := by
    by_contra h
    have hs : sign q.bits = true := by simpa using h
    have hval := finite_value_sign q.bits hq_exp
    rw [hval] at hqpos
    simp only [hs, if_true] at hqpos
    have hnn := magnitudeRat_nonneg (magnitude q.bits)
    linarith [hqpos, hnn]
  have hz : isZero q.bits = false := by
    by_contra h
    have hf : isZero q.bits = true := by simpa using h
    have := value_of_isZero hf
    linarith [hqpos]
  have hs := sqrt_Fl q.bits hq_exp hsign hz
  refine ⟨hs.1, ?_, ?_⟩
  · have hR : ((pow2 (-5) : Rat) : ℝ) ≤ ((value (sqrt q.bits).bits : Rat) : ℝ) := by
      have hpw : ((pow2 (-5) : Rat) : ℝ) = (1 / 32 : ℝ) := by norm_num [pow2]
      rw [hpw]
      have hb : (1 - u24) * Real.sqrt ((value q.bits : Rat) : ℝ) ≤
          ((value (sqrt q.bits).bits : Rat) : ℝ) :=
        (Fl_bounds hs.2 (Real.sqrt_nonneg _)).1
      have hlo : ((pow2 (-7) : Rat) : ℝ) ≤ ((value q.bits : Rat) : ℝ) := by exact_mod_cast hq_lo
      have h7 : ((pow2 (-7) : Rat) : ℝ) = (1 / 128 : ℝ) := by norm_num [pow2]
      rw [h7] at hlo
      have h16 : (1 / 16 : ℝ) ≤ Real.sqrt (1 / 128) := by
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 128 by norm_num)
        have hnn := Real.sqrt_nonneg (1 / 128 : ℝ)
        nlinarith [hsq, hnn]
      have hsqrt : (1 / 16 : ℝ) ≤ Real.sqrt ((value q.bits : Rat) : ℝ) := by
        have hmono := Real.sqrt_le_sqrt hlo
        linarith [h16, hmono]
      have hcoef : (1 / 2 : ℝ) ≤ 1 - u24 := by norm_num [u24]
      calc (1 / 32 : ℝ) = (1 / 2) * (1 / 16) := by norm_num
        _ ≤ (1 - u24) * Real.sqrt ((value q.bits : Rat) : ℝ) :=
            mul_le_mul hcoef hsqrt (by norm_num) (by norm_num)
        _ ≤ ((value (sqrt q.bits).bits : Rat) : ℝ) := hb
    exact_mod_cast hR
  · have hR : ((value (sqrt q.bits).bits : Rat) : ℝ) ≤ ((2 : Rat) : ℝ) := by
      norm_num
      have hb : ((value (sqrt q.bits).bits : Rat) : ℝ) ≤
          (1 + u24) * Real.sqrt ((value q.bits : Rat) : ℝ) :=
        (Fl_bounds hs.2 (Real.sqrt_nonneg _)).2
      have hhi : ((value q.bits : Rat) : ℝ) ≤ 3.0001 := by
        have h : ((30001 / 10000 : Rat) : ℝ) = 3.0001 := by norm_num
        rw [← h]
        exact_mod_cast hq_hi
      have hs2 : Real.sqrt ((value q.bits : Rat) : ℝ) ≤ 1.7331 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by nlinarith [hhi]⟩
      have hcoef : (1 + u24 : ℝ) ≤ 1.0000002 := by norm_num [u24]
      have hm : (1 + u24) * Real.sqrt ((value q.bits : Rat) : ℝ) ≤ 1.0000002 * 1.7331 :=
        mul_le_mul hcoef hs2 (by positivity) (by norm_num)
      calc ((value (sqrt q.bits).bits : Rat) : ℝ)
          ≤ (1 + u24) * Real.sqrt ((value q.bits : Rat) : ℝ) := hb
        _ ≤ 1.0000002 * 1.7331 := hm
        _ ≤ 2 := by norm_num
    exact_mod_cast hR

/-- The Smith radicand `a2 + (1−a2)·v·v` as a `Bits` value. -/
def maskQ (a2 v : Bits) : Bits :=
  (add a2 (mul (mul (sub oneBits a2).bits v).bits v).bits).bits

/-- The Smith `sqrt(a2 + (1−a2)v²)` result as a `Bits` value. -/
def maskLv (a2 v : Bits) : Bits := (sqrt (maskQ a2 v)).bits

/-- The mask `sqrt` range in the form `ConcreteG2Derived.ggxDenG2FlChainDerived`
consumes (`lv, ll ∈ [2⁻⁴⁸, 2]` with a finite exponent), so the denominator and
quotient chains run on `a2` and `v` alone. -/
theorem maskSqrtFeeds (a2 v : Bits)
    (ha2 : exponent a2 < 255) (hv : exponent v < 255)
    (ha2lo : pow2 (-6) ≤ value a2) (ha2hi : value a2 ≤ 1)
    (hv0 : (0 : Rat) ≤ value v) (hvhi : value v ≤ 1) :
    exponent (maskLv a2 v) < 255 ∧
    pow2 (-48) ≤ value (maskLv a2 v) ∧ value (maskLv a2 v) ≤ 2 := by
  have h := maskSqrtRange a2 v ha2 hv ha2lo ha2hi hv0 hvhi
  exact ⟨h.1, le_trans (by norm_num [pow2]) h.2.1, h.2.2⟩

/-- `G2` derived from `a2`, `v` and `l` alone: the two Smith `sqrt` ranges come
from `maskSqrtFeeds`, which discharges `ggxDenG2FlChainDerived`'s `lv`/`ll`
hypotheses, and `ggxGQuotDerived` then yields the quotient fact and
`2⁻⁸⁶ ≤ G2 ≤ 2⁹⁴`. -/
theorem ggxG2FromAlphaView (a2 v l : Bits)
    (ha2 : exponent a2 < 255) (hv : exponent v < 255) (hl : exponent l < 255)
    (ha2lo : pow2 (-6) ≤ value a2) (ha2hi : value a2 ≤ 1)
    (hvlo : pow2 (-40) ≤ value v) (hvhi : value v ≤ 1)
    (hllo : pow2 (-40) ≤ value l) (hlhi : value l ≤ 1) :
    exponent (gNum v l) < 255 ∧
    exponent (gDen v l (maskLv a2 v) (maskLv a2 l)) < 255 ∧
    exponent ((div (gNum v l) (gDen v l (maskLv a2 v) (maskLv a2 l))).bits) < 255 ∧
    Fl u24 ((value (gNum v l) : ℝ) / (value (gDen v l (maskLv a2 v) (maskLv a2 l)) : ℝ))
      ((value ((div (gNum v l) (gDen v l (maskLv a2 v) (maskLv a2 l))).bits) : Rat) : ℝ) ∧
    pow2 (-86) ≤ value ((div (gNum v l) (gDen v l (maskLv a2 v) (maskLv a2 l))).bits) ∧
    value ((div (gNum v l) (gDen v l (maskLv a2 v) (maskLv a2 l))).bits) ≤ pow2 94 := by
  have hv0 : (0 : Rat) ≤ value v := le_trans (by norm_num [pow2]) hvlo
  have hl0 : (0 : Rat) ≤ value l := le_trans (by norm_num [pow2]) hllo
  have hmv := maskSqrtFeeds a2 v ha2 hv ha2lo ha2hi hv0 hvhi
  have hml := maskSqrtFeeds a2 l ha2 hl ha2lo ha2hi hl0 hlhi
  have hnum := ggxNumFlChainDerived v l hv hl hvlo hvhi hllo hlhi
  have hden := ggxDenG2FlChainDerived v l (maskLv a2 v) (maskLv a2 l) hv hl
    hmv.1 hml.1 hvlo hvhi hllo hlhi hmv.2.1 hmv.2.2 hml.2.1 hml.2.2
  obtain ⟨_, hnumExp, _, _, _, _, hnumLo, hnumHi⟩ := hnum
  obtain ⟨_, _, hdenExp, _, _, _, _, _, _, _, hdenLo, hdenHi⟩ := hden
  have hq := ggxGQuotDerived (gNum v l) (gDen v l (maskLv a2 v) (maskLv a2 l))
    hnumExp hdenExp hnumLo hnumHi hdenLo hdenHi
  exact ⟨hnumExp, hdenExp, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩

end MtlxSpec.LobeError
