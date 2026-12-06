import Mathlib
import MtlxSpec.Extension.ConcreteGDerived

/-!
EXT-SUPPORT: EXT-001 — derived ranges for the `ggx_G` numerator, in `Rat`.

`ConcreteGChain.ggxNumeratorFlChain` takes each step's `hn`/`hf` side conditions
as hypotheses.  Those are `Rat` statements, so this module proves them in `Rat`
and never crosses into `ℝ`: the range facts come from
`Binary32.roundRat_relative`
(`|value (roundRat q) - q| ≤ 2⁻²⁴·|q|`), which is a `Rat` theorem, rather than
from `Fl_lower`/`Fl_upper` in `ℝ`.

Renderer order: `t1 = 2·v`, then `num = t1·l`.

Ranges: `2⁻⁴⁰ ≤ t1 ≤ 4`, `2⁻⁸¹ ≤ num ≤ 8`.

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 8000000

namespace MtlxSpec.LobeError

open Binary32

/-- `(2·v)·l`, the `ggx_G` numerator. -/
def gNum (v l : Bits) : Bits := (mul (mul twoBits v).bits l).bits

theorem ggxNumFlChainDerived (v l : Bits)
    (hv : exponent v < 255) (hl : exponent l < 255)
    (hvlo : pow2 (-40) ≤ value v) (hvhi : value v ≤ 1)
    (hllo : pow2 (-40) ≤ value l) (hlhi : value l ≤ 1) :
    exponent (mul twoBits v).bits < 255 ∧
    exponent (gNum v l) < 255 ∧
    Fl u24 ((value twoBits : ℝ) * (value v : ℝ))
      ((value (mul twoBits v).bits : Rat) : ℝ) ∧
    Fl u24 (((value (mul twoBits v).bits : Rat) : ℝ) * (value l : ℝ))
      ((value (gNum v l) : Rat) : ℝ) ∧
    pow2 (-40) ≤ value (mul twoBits v).bits ∧
    value (mul twoBits v).bits ≤ 4 ∧
    pow2 (-81) ≤ value (gNum v l) ∧
    value (gNum v l) ≤ 8 := by
  have hu24le : u24 ≤ 1 / 2 := by norm_num [u24]
  have hu24le1 : u24 ≤ 1 := by norm_num [u24]
  -- numeric `Rat` facts
  have m40 : (pow2 (-40) : Rat) = 1 / 1099511627776 := by norm_num [pow2]
  have m80 : (pow2 (-80) : Rat) = 1 / 1208925819614629174706176 := by norm_num [pow2]
  have m81 : (pow2 (-81) : Rat) = 1 / 2417851639229258349412352 := by norm_num [pow2]
  have m126 : (pow2 (-126) : Rat) = 1 / 85070591730234615865843651857942052864 := by
    norm_num [pow2]
  have hfin1 : 4 < magnitudeRat maxFinite + pow2 103 := by
    norm_num [magnitudeRat, maxFinite, pow2]
  have hfin8 : 8 < magnitudeRat maxFinite + pow2 103 := by
    norm_num [magnitudeRat, maxFinite, pow2]
  have hv0 : (0 : Rat) < value v := by rw [m40] at hvlo; linarith
  have hl0 : (0 : Rat) < value l := by rw [m40] at hllo; linarith
  -- t1 = 2 * v: the side conditions, in `Rat`
  have h1_n : value twoBits * value v = 0 ∨ pow2 (-126) ≤ |value twoBits * value v| := by
    right
    rw [twoBits_value, abs_of_pos (by linarith [hv0]), m126]
    nlinarith [hvlo, m40]
  have h1_f : |value twoBits * value v| < magnitudeRat maxFinite + pow2 103 := by
    rw [twoBits_value, abs_of_pos (by linarith [hv0])]
    have h : 2 * value v ≤ 4 := by linarith [hvhi]
    linarith [h, hfin1]
  have h1 := mul_Fl twoBits v (by decide +kernel) hv h1_n h1_f
  -- t1 range in `Rat`, from the executable rounding bound
  have h1_rel : |value (mul twoBits v).bits - (2 * value v)| ≤ pow2 (-24) * |2 * value v| := by
    rw [mul_of_finite twoBits v (by decide +kernel) hv, twoBits_value]
    exact roundRat_relative _ (by
      rw [abs_of_pos (by linarith [hv0])]
      have h2 : (0 : Rat) < 2 * value v := by linarith [hv0]
      rw [m126]; nlinarith [hvlo, m40]) (by
      rw [abs_of_pos (by linarith [hv0])]
      have h : 2 * value v ≤ 4 := by linarith [hvhi]
      linarith [h, hfin1]) _
  have hy1 : |(2 : Rat) * value v| = 2 * value v := abs_of_pos (by linarith [hv0])
  have h1b := abs_le.mp h1_rel
  rw [hy1] at h1b
  have hq1lo : (1 / 1099511627776 : Rat) ≤ 2 * value v := by rw [← m40]; linarith [hvlo]
  have hq1hi : 2 * value v ≤ 2 := by linarith [hvhi]
  have hu24half : (pow2 (-24) : Rat) ≤ 1 / 2 := by norm_num [pow2]
  have ht1_lo : pow2 (-40) ≤ value (mul twoBits v).bits := by
    rw [m40]
    nlinarith [h1b.1, hq1lo, hu24half]
  have ht1_hi : value (mul twoBits v).bits ≤ 4 := by
    nlinarith [h1b.2, hq1hi, hu24half]
  have ht1_posq : (0 : Rat) < value (mul twoBits v).bits := by linarith [ht1_lo, m40]
  have hprod_pos : (0 : Rat) < value (mul twoBits v).bits * value l := mul_pos ht1_posq hl0
  -- num = t1 * l
  have hn_n : value (mul twoBits v).bits * value l = 0 ∨
      pow2 (-126) ≤ |value (mul twoBits v).bits * value l| := by
    right
    rw [abs_of_pos hprod_pos, m126]
    nlinarith [ht1_lo, hllo, m40, m81]
  have hn_f : |value (mul twoBits v).bits * value l| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_pos hprod_pos]
    have h : value (mul twoBits v).bits * value l ≤ 4 := by
      have h2 : value (mul twoBits v).bits * value l ≤ 4 * 1 :=
        mul_le_mul ht1_hi hlhi (by positivity) (by norm_num)
      linarith [h2]
    linarith [h, hfin8]
  have hnum := mul_Fl (mul twoBits v).bits l h1.1 hl hn_n hn_f
  have h2_rel : |value (gNum v l) - value (mul twoBits v).bits * value l| ≤
      pow2 (-24) * |value (mul twoBits v).bits * value l| := by
    rw [gNum, mul_of_finite _ _ h1.1 hl]
    exact roundRat_relative _ (by
      rw [abs_of_pos hprod_pos]
      rw [m126]; nlinarith [ht1_lo, hllo, m40, m81]) (by
      rw [abs_of_pos hprod_pos]
      have h : value (mul twoBits v).bits * value l ≤ 4 := by
        have h2 : value (mul twoBits v).bits * value l ≤ 4 * 1 :=
          mul_le_mul ht1_hi hlhi (by positivity) (by norm_num)
        linarith [h2]
      linarith [h, hfin8]) _
  have hy2 : |value (mul twoBits v).bits * value l| = value (mul twoBits v).bits * value l :=
    abs_of_pos hprod_pos
  have h2b := abs_le.mp h2_rel
  rw [hy2] at h2b
  have hq2lo : (1 / 1208925819614629174706176 : Rat) ≤ value (mul twoBits v).bits * value l := by
    rw [← m80]; nlinarith [ht1_lo, hllo, m40]
  have hq2hi : value (mul twoBits v).bits * value l ≤ 4 := by
    have h2 : value (mul twoBits v).bits * value l ≤ 4 * 1 :=
      mul_le_mul ht1_hi hlhi (by positivity) (by norm_num)
    linarith [h2]
  have hnum_lo : pow2 (-81) ≤ value (gNum v l) := by
    rw [m81]
    nlinarith [h2b.1, hq2lo, hu24half]
  have hnum_hi : value (gNum v l) ≤ 8 := by
    nlinarith [h2b.2, hq2hi, hu24half]
  exact ⟨h1.1, hnum.1, h1.2, hnum.2, ht1_lo, ht1_hi, hnum_lo, hnum_hi⟩

/-- `v·ll + l·lv`, the `ggx_G` denominator. -/
def gDen (v l lv ll : Bits) : Bits :=
  (add (mul v ll).bits (mul l lv).bits).bits

/-- Denominator and quotient of `ggx_G` from input ranges, in `Rat`. -/
theorem ggxDenG2FlChainDerived (v l lv ll : Bits)
    (hv : exponent v < 255) (hl : exponent l < 255)
    (hlv : exponent lv < 255) (hll : exponent ll < 255)
    (hvlo : pow2 (-40) ≤ value v) (hvhi : value v ≤ 1)
    (hllo : pow2 (-40) ≤ value l) (hlhi : value l ≤ 1)
    (hlvlo : pow2 (-48) ≤ value lv) (hlvhi : value lv ≤ 2)
    (hlllo : pow2 (-48) ≤ value ll) (hllhi : value ll ≤ 2) :
    exponent (mul v ll).bits < 255 ∧
    exponent (mul l lv).bits < 255 ∧
    exponent (gDen v l lv ll) < 255 ∧
    Fl u24 ((value v : ℝ) * (value ll : ℝ)) ((value (mul v ll).bits : Rat) : ℝ) ∧
    Fl u24 ((value l : ℝ) * (value lv : ℝ)) ((value (mul l lv).bits : Rat) : ℝ) ∧
    Fl u24 (((value (mul v ll).bits : Rat) : ℝ) + ((value (mul l lv).bits : Rat) : ℝ))
      ((value (gDen v l lv ll) : Rat) : ℝ) ∧
    pow2 (-89) ≤ value (mul v ll).bits ∧ value (mul v ll).bits ≤ 4 ∧
    pow2 (-89) ≤ value (mul l lv).bits ∧ value (mul l lv).bits ≤ 4 ∧
    pow2 (-90) ≤ value (gDen v l lv ll) ∧ value (gDen v l lv ll) ≤ 16 := by
  have hu24le : u24 ≤ 1 / 2 := by norm_num [u24]
  have hu24le1 : u24 ≤ 1 := by norm_num [u24]
  have m40 : (pow2 (-40) : Rat) = 1 / 1099511627776 := by norm_num [pow2]
  have m48 : (pow2 (-48) : Rat) = 1 / 281474976710656 := by norm_num [pow2]
  have m88 : (pow2 (-88) : Rat) = 1 / 309485009821345068724781056 := by norm_num [pow2]
  have m89 : (pow2 (-89) : Rat) = 1 / 618970019642690137449562112 := by norm_num [pow2]
  have m126 : (pow2 (-126) : Rat) = 1 / 85070591730234615865843651857942052864 := by
    norm_num [pow2]
  have hfin2 : (2 : Rat) < magnitudeRat maxFinite + pow2 103 := by
    norm_num [magnitudeRat, maxFinite, pow2]
  have hfin4 : (4 : Rat) < magnitudeRat maxFinite + pow2 103 := by
    norm_num [magnitudeRat, maxFinite, pow2]
  have hfin8 : (8 : Rat) < magnitudeRat maxFinite + pow2 103 := by
    norm_num [magnitudeRat, maxFinite, pow2]
  have hv0 : (0 : Rat) < value v := by rw [m40] at hvlo; linarith
  have hl0 : (0 : Rat) < value l := by rw [m40] at hllo; linarith
  have hlv0 : (0 : Rat) < value lv := by rw [m48] at hlvlo; linarith
  have hll0 : (0 : Rat) < value ll := by rw [m48] at hlllo; linarith
  have hu24half : (pow2 (-24) : Rat) ≤ 1 / 2 := by norm_num [pow2]
  -- p1 = v * ll
  have hp1_n : value v * value ll = 0 ∨ pow2 (-126) ≤ |value v * value ll| := by
    right
    rw [abs_of_pos (mul_pos hv0 hll0), m126]
    nlinarith [hvlo, hlllo, m40, m48]
  have hp1_f : |value v * value ll| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_pos (by positivity)]
    have h : value v * value ll ≤ 2 := by
      have h2 : value v * value ll ≤ 1 * 2 := mul_le_mul hvhi hllhi (by positivity) (by norm_num)
      linarith [h2]
    linarith [h, hfin2]
  have hp1 := mul_Fl v ll hv hll hp1_n hp1_f
  have hp1_pos : (0 : Rat) < value v * value ll := mul_pos hv0 hll0
  have hp1_hyp : |value (mul v ll).bits - value v * value ll| ≤
      pow2 (-24) * |value v * value ll| := by
    rw [mul_of_finite v ll hv hll]
    exact roundRat_relative _ (by rw [abs_of_pos hp1_pos, m126]; nlinarith [hvlo, hlllo, m40, m48])
      (by
        rw [abs_of_pos hp1_pos]
        have h : value v * value ll ≤ 2 := by
          have h2 : value v * value ll ≤ 1 * 2 := mul_le_mul hvhi hllhi (by positivity) (by norm_num)
          linarith [h2]
        linarith [h, hfin2]) _
  have hp1b := abs_le.mp hp1_hyp
  rw [abs_of_pos hp1_pos] at hp1b
  have hp1q : (1 / 309485009821345068724781056 : Rat) ≤ value v * value ll := by
    rw [← m88]; nlinarith [hvlo, hlllo, m40, m48]
  have hp1_lo : pow2 (-89) ≤ value (mul v ll).bits := by
    rw [m89]; nlinarith [hp1b.1, hp1q, hu24half]
  have hp1_hi : value (mul v ll).bits ≤ 4 := by
    have h : value v * value ll ≤ 2 := by
      have h2 : value v * value ll ≤ 1 * 2 := mul_le_mul hvhi hllhi (by positivity) (by norm_num)
      linarith [h2]
    nlinarith [hp1b.2, h, hu24half]
  -- p2 = l * lv
  have hp2_n : value l * value lv = 0 ∨ pow2 (-126) ≤ |value l * value lv| := by
    right
    rw [abs_of_pos (mul_pos hl0 hlv0), m126]
    nlinarith [hllo, hlvlo, m40, m48]
  have hp2_f : |value l * value lv| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_pos (by positivity)]
    have h : value l * value lv ≤ 2 := by
      have h2 : value l * value lv ≤ 1 * 2 := mul_le_mul hlhi hlvhi (by positivity) (by norm_num)
      linarith [h2]
    linarith [h, hfin2]
  have hp2 := mul_Fl l lv hl hlv hp2_n hp2_f
  have hp2_pos : (0 : Rat) < value l * value lv := mul_pos hl0 hlv0
  have hp2_hyp : |value (mul l lv).bits - value l * value lv| ≤
      pow2 (-24) * |value l * value lv| := by
    rw [mul_of_finite l lv hl hlv]
    exact roundRat_relative _ (by rw [abs_of_pos hp2_pos, m126]; nlinarith [hllo, hlvlo, m40, m48])
      (by
        rw [abs_of_pos hp2_pos]
        have h : value l * value lv ≤ 2 := by
          have h2 : value l * value lv ≤ 1 * 2 := mul_le_mul hlhi hlvhi (by positivity) (by norm_num)
          linarith [h2]
        linarith [h, hfin2]) _
  have hp2b := abs_le.mp hp2_hyp
  rw [abs_of_pos hp2_pos] at hp2b
  have hp2q : (1 / 309485009821345068724781056 : Rat) ≤ value l * value lv := by
    rw [← m88]; nlinarith [hllo, hlvlo, m40, m48]
  have hp2_lo : pow2 (-89) ≤ value (mul l lv).bits := by
    rw [m89]; nlinarith [hp2b.1, hp2q, hu24half]
  have hp2_hi : value (mul l lv).bits ≤ 4 := by
    have h : value l * value lv ≤ 2 := by
      have h2 : value l * value lv ≤ 1 * 2 := mul_le_mul hlhi hlvhi (by positivity) (by norm_num)
      linarith [h2]
    nlinarith [hp2b.2, h, hu24half]
  -- den = p1 + p2
  have hden_pos : (0 : Rat) < value (mul v ll).bits + value (mul l lv).bits := by
    nlinarith [hp1_lo, m89]
  have hden_n : value (mul v ll).bits + value (mul l lv).bits = 0 ∨
      pow2 (-126) ≤ |value (mul v ll).bits + value (mul l lv).bits| := by
    right
    rw [abs_of_pos hden_pos, m126]
    nlinarith [hp1_lo, m89]
  have hden_f : |value (mul v ll).bits + value (mul l lv).bits| <
      magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_pos hden_pos]
    linarith [hp1_hi, hp2_hi, hfin8]
  have hden := add_Fl (mul v ll).bits (mul l lv).bits hp1.1 hp2.1 hden_n hden_f
  have hden_hyp : |value (add (mul v ll).bits (mul l lv).bits).bits -
      (value (mul v ll).bits + value (mul l lv).bits)| ≤
      pow2 (-24) * |value (mul v ll).bits + value (mul l lv).bits| := by
    rw [add_of_finite _ _ hp1.1 hp2.1]
    exact roundRat_relative _ (by rw [abs_of_pos hden_pos, m126]; nlinarith [hp1_lo, m89])
      (by rw [abs_of_pos hden_pos]; linarith [hp1_hi, hp2_hi, hfin8]) _
  have hdenb := abs_le.mp hden_hyp
  rw [abs_of_pos hden_pos] at hdenb
  have hdenq : (1 / 618970019642690137449562112 : Rat) ≤
      value (mul v ll).bits + value (mul l lv).bits := by
    rw [← m89]; linarith [hp1_lo]
  have hsum_hi : value (mul v ll).bits + value (mul l lv).bits ≤ 8 := by
    linarith [hp1_hi, hp2_hi]
  -- upper: den <= sum + (1/2) * sum <= 12 <= 16
  have hup : value (add (mul v ll).bits (mul l lv).bits).bits ≤ 16 := by
    have hstep : pow2 (-24) * (value (mul v ll).bits + value (mul l lv).bits) ≤
        (1 / 2 : Rat) * 8 := by
      have hm := mul_le_mul hu24half hsum_hi (by linarith [hp1_lo]) (by norm_num)
      linarith [hm]
    linarith [hdenb.2, hsum_hi, hstep]
  -- lower: den >= sum - (1/2) * sum = (1/2) * sum >= 2^-90
  have hlow : pow2 (-90) ≤ value (add (mul v ll).bits (mul l lv).bits).bits := by
    have hstep : pow2 (-24) * (value (mul v ll).bits + value (mul l lv).bits) ≤
        (1 / 2 : Rat) * (value (mul v ll).bits + value (mul l lv).bits) := by
      have hm := mul_le_mul hu24half (le_refl (value (mul v ll).bits + value (mul l lv).bits))
        (by linarith [hp1_lo]) (by norm_num)
      linarith [hm]
    have hhalf : (1 / 2 : Rat) * (value (mul v ll).bits + value (mul l lv).bits) ≥
        (1 / 2 : Rat) * (1 / 618970019642690137449562112 : Rat) := by
      have hm := mul_le_mul (le_refl (1 / 2 : Rat)) hdenq (by norm_num) (by norm_num)
      linarith [hm]
    have hgoal : (pow2 (-90) : Rat) = (1 / 2 : Rat) * (1 / 618970019642690137449562112 : Rat) := by
      norm_num [pow2]
    rw [hgoal]
    linarith [hdenb.1, hstep, hhalf]
  exact ⟨hp1.1, hp2.1, hden.1, hp1.2, hp2.2, hden.2,
    hp1_lo, hp1_hi, hp2_lo, hp2_hi, hlow, hup⟩

/-- `G2 = num/den` from the two ranges, in `Rat`. -/
theorem ggxGQuotDerived (n d : Bits)
    (hn : exponent n < 255) (hd : exponent d < 255)
    (hnlo : pow2 (-81) ≤ value n) (hnhi : value n ≤ 8)
    (hdlo : pow2 (-90) ≤ value d) (hdhi : value d ≤ 16) :
    exponent ((div n d).bits) < 255 ∧
    Fl u24 ((value n : ℝ) / (value d : ℝ)) ((value ((div n d).bits) : Rat) : ℝ) ∧
    pow2 (-86) ≤ value ((div n d).bits) ∧ value ((div n d).bits) ≤ pow2 94 := by
  have hu24le : u24 ≤ 1 / 2 := by norm_num [u24]
  have hu24le1 : u24 ≤ 1 := by norm_num [u24]
  have m81 : (pow2 (-81) : Rat) = 1 / 2417851639229258349412352 := by norm_num [pow2]
  have m85 : (pow2 (-85) : Rat) = 1 / 38685626227668133590597632 := by norm_num [pow2]
  have m86 : (pow2 (-86) : Rat) = 1 / 77371252455336267181195264 := by norm_num [pow2]
  have m90 : (pow2 (-90) : Rat) = 1 / 1237940039285380274899124224 := by norm_num [pow2]
  have m93 : (pow2 93 : Rat) = 9903520314283042199192993792 := by norm_num [pow2]
  have m94 : (pow2 94 : Rat) = 19807040628566084398385987584 := by norm_num [pow2]
  have m126 : (pow2 (-126) : Rat) = 1 / 85070591730234615865843651857942052864 := by
    norm_num [pow2]
  have hb93 : (pow2 94 : Rat) < magnitudeRat maxFinite + pow2 103 := by
    norm_num [magnitudeRat, maxFinite, pow2]
  have hdpos : (0 : Rat) < value d := by
    have h : (0 : Rat) < pow2 (-90) := by norm_num [pow2]
    linarith [hdlo]
  have hu24half : (pow2 (-24) : Rat) ≤ 1 / 2 := by norm_num [pow2]
  have hq_lo : pow2 (-85) ≤ value n / value d := by
    rw [le_div_iff₀ hdpos, m85]
    have hm : (1 / 38685626227668133590597632 : Rat) * value d ≤
        (1 / 38685626227668133590597632 : Rat) * 16 :=
      mul_le_mul_of_nonneg_left hdhi (by norm_num)
    have h16 : (1 / 38685626227668133590597632 : Rat) * 16 =
        1 / 2417851639229258349412352 := by norm_num
    have hn' : (1 / 2417851639229258349412352 : Rat) ≤ value n := by rw [← m81]; exact hnlo
    linarith [hm, h16, hn']
  have hq_hi : value n / value d ≤ pow2 93 := by
    rw [div_le_iff₀ hdpos, m93]
    have hdlo' : (1 / 1237940039285380274899124224 : Rat) ≤ value d := by
      rw [← m90]; exact hdlo
    have hm : (9903520314283042199192993792 : Rat) * (1 / 1237940039285380274899124224) ≤
        (9903520314283042199192993792 : Rat) * value d :=
      mul_le_mul_of_nonneg_left hdlo' (by norm_num)
    have hkey : (9903520314283042199192993792 : Rat) * (1 / 1237940039285380274899124224) = 8 := by
      norm_num
    linarith [hm, hkey, hnhi]
  have hq_n : value n / value d = 0 ∨ pow2 (-126) ≤ |value n / value d| := by
    right
    rw [abs_of_pos (div_pos (by linarith [hnlo, m81]) hdpos), m126]
    have hstep : (1 / 85070591730234615865843651857942052864 : Rat) ≤ (pow2 (-85) : Rat) := by
      rw [m85]; norm_num
    linarith [hstep, hq_lo]
  have hq_f : |value n / value d| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_pos (div_pos (by linarith [hnlo, m81]) hdpos)]
    linarith [hq_hi, m93, hb93]
  have hnz : isZero d = false := by
    by_contra h
    have hf : isZero d = true := by simpa using h
    have := value_of_isZero hf
    linarith [hdpos]
  have hq := div_Fl n d hn hd hnz hq_n hq_f
  have hqpos : (0 : Rat) < value n / value d := div_pos (by linarith [hnlo, m81]) hdpos
  have hhyp : |value ((div n d).bits) - value n / value d| ≤
      pow2 (-24) * |value n / value d| := by
    rw [div_of_finite_nonzero n d hn hd hnz]
    refine roundRat_relative _ ?_ hq_f _
    rw [abs_of_pos hqpos]
    have hstep : (pow2 (-126) : Rat) ≤ (pow2 (-85) : Rat) := by rw [m126, m85]; norm_num
    linarith [hstep, hq_lo]
  have hqb := abs_le.mp hhyp
  rw [abs_of_pos hqpos] at hqb
  refine ⟨hq.1, hq.2, ?_, ?_⟩
  · rw [m86]
    have hq' : (1 / 38685626227668133590597632 : Rat) ≤ value n / value d := by
      rw [← m85]; exact hq_lo
    nlinarith [hqb.1, hq', hu24half]
  · nlinarith [hqb.2, hq_hi, hu24half, m93, m94]

end MtlxSpec.LobeError
