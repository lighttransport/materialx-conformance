import Mathlib
import MtlxSpec.Extension.ConcreteGChain

/-!
EXT-SUPPORT: EXT-001 — derived ranges for the Smith `g1` helper.

`ConcreteGChain.ggxG1FlChain` takes each step's normal-range and finiteness side
conditions as hypotheses.  This module discharges them from input ranges alone
(`2⁻⁴⁰ ≤ v ≤ 1`, `2⁻⁴⁸ ≤ rt ≤ 2`), the way `ConcreteDChain.distributionFlChain`
does for `ggx_D`.

Ranges, in the renderer's order `t1 = 2·v`, `d = v + rt`, `g1 = t1/d`:

* `2⁻⁴⁰ ≤ t1 ≤ 4`   (exact `2v ∈ [2⁻³⁹, 2]`),
* `2⁻⁴¹ ≤ d ≤ 8`    (exact `v + rt ∈ [2⁻⁴⁰, 3]`),
* `2⁻⁴⁵ ≤ g1 ≤ 2⁴⁴` (exact quotient in `[2⁻⁴³, 2⁴³]`, widened by one rounding
  on each side).

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Binary32

theorem ggxG1FlChainDerived (v rt : Bits)
    (hv : exponent v < 255) (hrt : exponent rt < 255)
    (hvlo : pow2 (-40) ≤ value v) (hvhi : value v ≤ 1)
    (hrt0 : (0 : Rat) ≤ value rt)
    (hrtlo : pow2 (-48) ≤ value rt) (hrthi : value rt ≤ 2) :
    exponent (mul twoBits v).bits < 255 ∧
    exponent (add v rt).bits < 255 ∧
    exponent (div (mul twoBits v).bits (add v rt).bits).bits < 255 ∧
    Fl u24 ((value twoBits : ℝ) * (value v : ℝ))
      ((value (mul twoBits v).bits : Rat) : ℝ) ∧
    Fl u24 ((value v : ℝ) + (value rt : ℝ))
      ((value (add v rt).bits : Rat) : ℝ) ∧
    Fl u24 (((value (mul twoBits v).bits : Rat) : ℝ) / ((value (add v rt).bits : Rat) : ℝ))
      ((value (div (mul twoBits v).bits (add v rt).bits).bits : Rat) : ℝ) ∧
    pow2 (-45) ≤ value (div (mul twoBits v).bits (add v rt).bits).bits ∧
    value (div (mul twoBits v).bits (add v rt).bits).bits ≤ pow2 44 := by
  have hvRlo : (1 / 1099511627776 : ℝ) ≤ (value v : ℝ) := by
    have h4 : ((pow2 (-40) : Rat) : ℝ) ≤ ((value v : Rat) : ℝ) := by exact_mod_cast hvlo
    have h5 : ((pow2 (-40) : Rat) : ℝ) = (1 / 1099511627776 : ℝ) := by norm_num [pow2]
    linarith [h4, h5]
  have hvR0 : (0 : ℝ) < (value v : ℝ) := by
    have hp : (0 : ℝ) < (1 / 1099511627776 : ℝ) := by norm_num
    linarith [hvRlo]
  have hvR1 : (value v : ℝ) ≤ 1 := by exact_mod_cast hvhi
  have hrtR0 : (0 : ℝ) ≤ (value rt : ℝ) := by exact_mod_cast hrt0
  have hrtR2 : (value rt : ℝ) ≤ 2 := by exact_mod_cast hrthi
  have hu24le : u24 ≤ 1 / 2 := by norm_num [u24]
  have hu24le1 : u24 ≤ 1 := by norm_num [u24]
  -- reusable numeric facts
  have hB2 : (2 : ℝ) < ((magnitudeRat maxFinite + pow2 103 : Rat) : ℝ) := by
    have h : (2 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    exact_mod_cast h
  have hB3 : (3 : ℝ) < ((magnitudeRat maxFinite + pow2 103 : Rat) : ℝ) := by
    have h : (3 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    exact_mod_cast h
  have hBpow44 : ((pow2 44 : Rat) : ℝ) < ((magnitudeRat maxFinite + pow2 103 : Rat) : ℝ) := by
    have h : (pow2 44 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    exact_mod_cast h
  have h126 : ((pow2 (-126) : Rat) : ℝ) = (1 / 85070591730234615865843651857942052864 : ℝ) := by
    norm_num [pow2]
  -- t1 = 2 * v
  have h1_n : value twoBits * value v = 0 ∨ pow2 (-126) ≤ |value twoBits * value v| := by
    right
    rw [twoBits_value]
    have hR : ((pow2 (-126) : Rat) : ℝ) ≤ |(2 : ℝ) * (value v : ℝ)| := by
      rw [abs_of_pos (by linarith [hvR0])]
      have hstep : (1 / 85070591730234615865843651857942052864 : ℝ) ≤ 2 * (1 / 1099511627776 : ℝ) := by
        norm_num
      have hprod : 2 * (1 / 1099511627776 : ℝ) ≤ 2 * (value v : ℝ) := by linarith [hvRlo]
      rw [h126]
      linarith [hstep, hprod]
    exact_mod_cast hR
  have h1_f : |value twoBits * value v| < magnitudeRat maxFinite + pow2 103 := by
    rw [twoBits_value]
    have hR : |(2 : ℝ) * (value v : ℝ)| < ((magnitudeRat maxFinite + pow2 103 : Rat) : ℝ) := by
      rw [abs_of_pos (by linarith [hvR0])]
      have hle : 2 * (value v : ℝ) ≤ 2 := by linarith [hvR1]
      linarith [hle, hB2]
    exact_mod_cast hR
  have h1 := mul_Fl twoBits v (by decide +kernel) hv h1_n h1_f
  have h1_r0 : (0 : ℝ) ≤ (value twoBits : ℝ) * (value v : ℝ) := by
    have h3 : (0 : ℝ) < (value twoBits : ℝ) := by rw [twoBits_value]; norm_num
    positivity
  have h2vR : (value twoBits : ℝ) * (value v : ℝ) = 2 * (value v : ℝ) := by
    rw [twoBits_value]; norm_num
  have ht1_lo : (1 / 1099511627776 : ℝ) ≤ ((value (mul twoBits v).bits : Rat) : ℝ) := by
    have hm : (1 / 549755813888 : ℝ) ≤ (value twoBits : ℝ) * (value v : ℝ) := by
      rw [h2vR]
      have hstep : (1 / 549755813888 : ℝ) ≤ 2 * (1 / 1099511627776 : ℝ) := by norm_num
      linarith [hstep, hvRlo]
    have h := Fl_lower (L := (1 / 549755813888 : ℝ)) h1.2 hm hu24le (by norm_num)
    have hc : (1 / 549755813888 : ℝ) / 2 = (1 / 1099511627776 : ℝ) := by norm_num
    linarith [h, hc]
  have ht1_hi : ((value (mul twoBits v).bits : Rat) : ℝ) ≤ 4 := by
    have hm : (value twoBits : ℝ) * (value v : ℝ) ≤ 2 := by
      rw [h2vR]; linarith [hvR1]
    have h := Fl_upper (B := (2 : ℝ)) h1.2 h1_r0 hm hu24le1
    linarith [h]
  have ht1_pos : (0 : Rat) < value (mul twoBits v).bits := by
    have hq : (0 : ℝ) < ((value (mul twoBits v).bits : Rat) : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 1099511627776) ht1_lo
    exact_mod_cast hq
  -- d = v + rt
  have hd_n : value v + value rt = 0 ∨ pow2 (-126) ≤ |value v + value rt| := by
    right
    have hR : ((pow2 (-126) : Rat) : ℝ) ≤ |(value v : ℝ) + (value rt : ℝ)| := by
      rw [abs_of_pos (by linarith [hvR0, hrtR0])]
      have hstep : (1 / 85070591730234615865843651857942052864 : ℝ) ≤ 1 / 1099511627776 := by
        norm_num
      rw [h126]
      linarith [hstep, hvRlo, hrtR0]
    exact_mod_cast hR
  have hd_f : |value v + value rt| < magnitudeRat maxFinite + pow2 103 := by
    have hR : |(value v : ℝ) + (value rt : ℝ)| <
        ((magnitudeRat maxFinite + pow2 103 : Rat) : ℝ) := by
      rw [abs_of_pos (by linarith [hvR0, hrtR0])]
      have hle : (value v : ℝ) + (value rt : ℝ) ≤ 3 := by linarith [hvR1, hrtR2]
      linarith [hle, hB3]
    exact_mod_cast hR
  have hd := add_Fl v rt hv hrt hd_n hd_f
  have hd_r0 : (0 : ℝ) ≤ (value v : ℝ) + (value rt : ℝ) := by linarith [hvR0, hrtR0]
  have hd_lo : (1 / 2199023255552 : ℝ) ≤ ((value (add v rt).bits : Rat) : ℝ) := by
    have hm : (1 / 1099511627776 : ℝ) ≤ (value v : ℝ) + (value rt : ℝ) := by linarith [hvRlo, hrtR0]
    have h := Fl_lower (L := (1 / 1099511627776 : ℝ)) hd.2 hm hu24le (by norm_num)
    have hc : (1 / 1099511627776 : ℝ) / 2 = (1 / 2199023255552 : ℝ) := by norm_num
    linarith [h, hc]
  have hd_hi : ((value (add v rt).bits : Rat) : ℝ) ≤ 8 := by
    have hm : (value v : ℝ) + (value rt : ℝ) ≤ 3 := by linarith [hvR1, hrtR2]
    have h := Fl_upper (B := (3 : ℝ)) hd.2 hd_r0 hm hu24le1
    linarith [h]
  have hd_pos : (0 : Rat) < value (add v rt).bits := by
    have hq : (0 : ℝ) < ((value (add v rt).bits : Rat) : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2199023255552) hd_lo
    exact_mod_cast hq
  -- g1 = t1 / d
  have hdposR : (0 : ℝ) < ((value (add v rt).bits : Rat) : ℝ) := by exact_mod_cast hd_pos
  have ht1posR : (0 : ℝ) < ((value (mul twoBits v).bits : Rat) : ℝ) := by exact_mod_cast ht1_pos
  have hq_n : value (mul twoBits v).bits / value (add v rt).bits = 0 ∨
      pow2 (-126) ≤ |value (mul twoBits v).bits / value (add v rt).bits| := by
    right
    have hR : ((pow2 (-126) : Rat) : ℝ) ≤
        |((value (mul twoBits v).bits : Rat) : ℝ) / ((value (add v rt).bits : Rat) : ℝ)| := by
      rw [abs_of_pos (div_pos ht1posR hdposR)]
      have hstep : ((pow2 (-126) : Rat) : ℝ) ≤ (1 / 1099511627776 : ℝ) / 8 := by
        norm_num [pow2]
      have hlow : (1 / 1099511627776 : ℝ) / 8 ≤
          ((value (mul twoBits v).bits : Rat) : ℝ) / ((value (add v rt).bits : Rat) : ℝ) :=
        div_le_div₀ (le_of_lt ht1posR) ht1_lo hdposR hd_hi
      linarith [hstep, hlow]
    exact_mod_cast hR
  have hq_f : |value (mul twoBits v).bits / value (add v rt).bits| <
      magnitudeRat maxFinite + pow2 103 := by
    have hR : |((value (mul twoBits v).bits : Rat) : ℝ) / ((value (add v rt).bits : Rat) : ℝ)|
        < ((magnitudeRat maxFinite + pow2 103 : Rat) : ℝ) := by
      rw [abs_of_pos (div_pos ht1posR hdposR)]
      have hqle : ((value (mul twoBits v).bits : Rat) : ℝ) /
          ((value (add v rt).bits : Rat) : ℝ) ≤ (pow2 43 : ℝ) := by
        rw [div_le_iff₀ hdposR]
        have hnum : ((value (mul twoBits v).bits : Rat) : ℝ) ≤ 4 := ht1_hi
        have hkey : (pow2 43 : ℝ) * (1 / 2199023255552 : ℝ) = 4 := by norm_num [pow2]
        have hmul : (pow2 43 : ℝ) * (1 / 2199023255552 : ℝ) ≤
            (pow2 43 : ℝ) * ((value (add v rt).bits : Rat) : ℝ) :=
          mul_le_mul_of_nonneg_left hd_lo (by norm_num [pow2])
        linarith [hnum, hmul, hkey]
      have h44 : (pow2 43 : ℝ) ≤ (pow2 44 : ℝ) := by norm_num [pow2]
      linarith [hqle, h44, hBpow44]
    exact_mod_cast hR
  have hnz : isZero (add v rt).bits = false := by
    by_contra h
    have hf : isZero (add v rt).bits = true := by simpa using h
    have := value_of_isZero hf
    linarith [hd_pos]
  have hq := div_Fl (mul twoBits v).bits (add v rt).bits h1.1 hd.1 hnz hq_n hq_f
  have hq_r0 : (0 : ℝ) ≤ ((value (mul twoBits v).bits : Rat) : ℝ) /
      ((value (add v rt).bits : Rat) : ℝ) := by positivity
  refine ⟨h1.1, hd.1, hq.1, h1.2, hd.2, hq.2, ?_, ?_⟩
  · have hpw : ((pow2 (-45) : Rat) : ℝ) = (1 / 35184372088832 : ℝ) := by norm_num [pow2]
    have hm : (1 / 1099511627776 : ℝ) / 8 ≤
        ((value (mul twoBits v).bits : Rat) : ℝ) / ((value (add v rt).bits : Rat) : ℝ) :=
      div_le_div₀ (le_of_lt ht1posR) ht1_lo hdposR hd_hi
    have h := Fl_lower (L := (1 / 1099511627776 : ℝ) / 8) hq.2 hm hu24le (by norm_num)
    have hc : ((1 / 1099511627776 : ℝ) / 8) / 2 = (1 / 17592186044416 : ℝ) := by norm_num
    have hR : ((pow2 (-45) : Rat) : ℝ) ≤
        ((value (div (mul twoBits v).bits (add v rt).bits).bits : Rat) : ℝ) := by
      have hstep : ((pow2 (-45) : Rat) : ℝ) ≤ (1 / 17592186044416 : ℝ) := by norm_num [pow2]
      linarith [h, hc, hstep]
    exact_mod_cast hR
  · have hqle : ((value (mul twoBits v).bits : Rat) : ℝ) /
        ((value (add v rt).bits : Rat) : ℝ) ≤ (pow2 43 : ℝ) := by
      rw [div_le_iff₀ hdposR]
      have hnum : ((value (mul twoBits v).bits : Rat) : ℝ) ≤ 4 := ht1_hi
      have hkey : (pow2 43 : ℝ) * (1 / 2199023255552 : ℝ) = 4 := by norm_num [pow2]
      have hmul : (pow2 43 : ℝ) * (1 / 2199023255552 : ℝ) ≤
          (pow2 43 : ℝ) * ((value (add v rt).bits : Rat) : ℝ) :=
        mul_le_mul_of_nonneg_left hd_lo (by norm_num [pow2])
      linarith [hnum, hmul, hkey]
    have h := Fl_upper (B := (pow2 43 : ℝ)) hq.2 hq_r0 hqle hu24le1
    have hpw : ((pow2 44 : Rat) : ℝ) = 2 * (pow2 43 : ℝ) := by norm_num [pow2]
    have hR : ((value (div (mul twoBits v).bits (add v rt).bits).bits : Rat) : ℝ) ≤ (pow2 44 : ℝ) := by
      rw [hpw]; linarith [h]
    exact_mod_cast hR

end MtlxSpec.LobeError
