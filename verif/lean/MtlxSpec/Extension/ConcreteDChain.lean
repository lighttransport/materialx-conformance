import Mathlib
import MtlxSpec.Extension.ConcreteMaskFl
import MtlxSpec.Binary32Granularity
import MtlxSpec.GenericFlFacts

/-!
EXT-SUPPORT: EXT-001 — concrete binary32 GGX distribution chain.

Mirrors `ggx_D` in lightrt `examples/mtlxrender/bsdf.c`:

```
float a2 = a * a;
float h2 = clampf(NdotH * NdotH, 0.0f, 1.0f);
float d  = (1.0f - h2) + a2 * h2;
return a2 / (MTLX_PI * d * d);
```

`alphaSquaredFlChain`, `nhSquaredFlChain`, `distributionDenomFlChain` and
`distributionFlChain` discharge every `Fl u24` premise from input ranges and the
executable `Binary32` operations, and prove the normal/finite side conditions
that the next step needs.  The surviving hypotheses are the input ranges
(`a2 ≥ 2⁻⁶`, `h2 ≥ 2⁻⁴⁰`).  The two underflow corners are recorded rather than
assumed away:

* `nhSquaredFlChain` takes `value nh = 0 ∨ 2⁻⁶³ ≤ |value nh|`; the excluded
  sub-`2⁻⁶³` branch underflows `nh * nh` and belongs to an absolute-error
  treatment (the `2⁻¹⁵⁰` term of `Binary32.*_global_error`), not this one.
* `distributionDenomFlChain` needs `2⁻⁴⁰ ≤ value h2`; below that `a2 * h2` can
  underflow and `d` reduces to `1 - h2`, where the distribution is already below
  the certified-response floor.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Binary32

/-! ## Rounding-model utilities -/

/-- Two-sided range of a relative-error result. -/
theorem Fl_bounds {u r rh : ℝ} (h : Fl u r rh) (hr : 0 ≤ r) :
    (1 - u) * r ≤ rh ∧ rh ≤ (1 + u) * r := by
  rcases h with ⟨δ, hδ, rfl⟩
  have h1 : 1 - u ≤ 1 + δ := by linarith [(abs_le.mp hδ).1]
  have h2 : 1 + δ ≤ 1 + u := by linarith [(abs_le.mp hδ).2]
  refine ⟨?_, ?_⟩
  · calc (1 - u) * r = r * (1 - u) := by ring
      _ ≤ r * (1 + δ) := mul_le_mul_of_nonneg_left h1 hr
  · calc r * (1 + δ) ≤ r * (1 + u) := mul_le_mul_of_nonneg_left h2 hr
      _ = (1 + u) * r := by ring

/-- A relative-error result of a nonnegative quantity is nonnegative. -/
theorem Fl_nonneg {u r rh : ℝ} (h : Fl u r rh) (hr : 0 ≤ r) (hu : u ≤ 1) : 0 ≤ rh := by
  have hb := Fl_bounds h hr
  have h1 : (0 : ℝ) ≤ 1 - u := by linarith
  exact le_trans (mul_nonneg h1 hr) hb.1

/-- A relative-error result of a quantity bounded by `B` is bounded by `2B`. -/
theorem Fl_upper {u r rh B : ℝ} (h : Fl u r rh) (hr0 : 0 ≤ r) (hrB : r ≤ B) (hu : u ≤ 1) :
    rh ≤ 2 * B := by
  have hb := Fl_bounds h hr0
  have h2 : (1 : ℝ) + u ≤ 2 := by linarith
  calc rh ≤ (1 + u) * r := hb.2
    _ ≤ 2 * r := mul_le_mul_of_nonneg_right h2 hr0
    _ ≤ 2 * B := by linarith

/-- A relative-error result of a quantity bounded below by `L ≥ 0` is at least `L/2`. -/
theorem Fl_lower {u r rh L : ℝ} (h : Fl u r rh) (hr : L ≤ r) (hu : u ≤ 1 / 2) (hL : 0 ≤ L) :
    L / 2 ≤ rh := by
  have hr0 : 0 ≤ r := le_trans hL hr
  have hb := (Fl_bounds h hr0).1
  have h2 : (1 : ℝ) - u ≥ 1 / 2 := by linarith
  have hm : (1 / 2 : ℝ) * L ≤ (1 - u) * r :=
    mul_le_mul h2 hr hL (by linarith)
  linarith

/-- A rounded nonnegative quantity is nonnegative. -/
theorem roundRat_value_nonneg (q : Rat) (hq : 0 ≤ q)
    (hfin : q < magnitudeRat maxFinite + pow2 103) (nz : Bool) :
    0 ≤ value (roundRat q nz).bits := by
  rcases eq_or_lt_of_le hq with h0 | hpos
  · subst h0
    simp [roundRat_value_zero]
  · rw [roundRat_value_positive q hpos hfin nz]
    exact magnitudeRat_nonneg _

/-- Nonnegativity of a rounded product of finite nonnegative values. -/
theorem mul_value_nonneg (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hq : 0 ≤ value x * value y)
    (hfin : value x * value y < magnitudeRat maxFinite + pow2 103) :
    0 ≤ value (mul x y).bits := by
  rw [mul_of_finite x y hx hy]
  exact roundRat_value_nonneg _ hq hfin _

/-! ## Range helpers for products -/

/-- Product monotonicity from lower-confidence bounds. -/
theorem rat_mul_le_mul {a b c d : ℚ} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d :=
  mul_le_mul h1 h2 hc (le_trans ha h1)

/-- A zero encoding has value zero. -/
theorem value_of_isZero {x : Bits} (h : isZero x = true) : value x = 0 := by
  have hm : magnitude x = 0 := by
    simpa [isZero] using h
  simp only [value, toRat, hm, magnitudeRat_zero]
  split_ifs <;> rfl

/-- `MTLX_PI` (`3.14159265358979323846f`) as a binary32 pattern. -/
def piBits : Bits := 0x40490FDB

theorem piBits_finite : exponent piBits < 255 := by decide +kernel

theorem piBits_pos : (0 : Rat) < value piBits := by decide +kernel

theorem piBits_lower : (3 : Rat) ≤ value piBits := by decide +kernel

theorem piBits_upper : value piBits ≤ (4 : Rat) := by decide +kernel

/-! ## `1 - h2` -/

/-- `1 - h2` is either zero or in the normal range for a finite `h2 ∈ [0,1]`.
Distinct binary32 values above `1/4` are at least `2⁻²⁶` apart; below `1/4` the
difference exceeds `3/4`. -/
theorem oneSubHn (h2 : Bits) (hh2 : exponent h2 < 255)
    (h0 : 0 ≤ value h2) (h1 : value h2 ≤ 1) :
    value oneBits - value h2 = 0 ∨ pow2 (-126) ≤ |value oneBits - value h2| := by
  rcases eq_or_lt_of_le h1 with he | hlt
  · left
    rw [oneBits_value, ← he]
    ring
  · right
    rcases le_or_gt (1 / 4 : Rat) (value h2) with hq | hq
    · have hx : exponent oneBits < 255 := by decide +kernel
      have hlo : (1 / 4 : Rat) ≤ |value oneBits| := by
        rw [oneBits_value]
        norm_num
      have hq' : (1 / 4 : Rat) ≤ |value h2| := by rwa [abs_of_nonneg h0]
      have hne : value oneBits ≠ value h2 := by
        rw [oneBits_value]
        linarith
      exact finite_value_diff_ge hx hh2 hlo hq' hne
    · rw [oneBits_value, abs_of_pos (by linarith)]
      have h34 : (3 / 4 : Rat) ≤ 1 - value h2 := by linarith
      have hp : pow2 (-126) ≤ (3 / 4 : Rat) := by norm_num [pow2]
      linarith

/-- The `1 - h2` step of `ggx_D`. -/
theorem distributionOneSubFlChain (h2 : Bits) (hh2 : exponent h2 < 255)
    (h0 : 0 ≤ value h2) (h1 : value h2 ≤ 1) :
    exponent (sub oneBits h2).bits < 255 ∧
      Fl u24 ((1 : ℝ) - (value h2 : ℝ))
        ((value (sub oneBits h2).bits : Rat) : ℝ) := by
  have hfin : |value oneBits - value h2| < magnitudeRat maxFinite + pow2 103 := by
    rw [oneBits_value, abs_of_nonneg (by linarith)]
    have hb : (1 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith
  have h := sub_Fl oneBits h2 (by decide +kernel) hh2 (oneSubHn h2 hh2 h0 h1) hfin
  simpa only [oneBits_value, Rat.cast_one] using h

/-! ## `a2 = alpha * alpha` and `h2 = nh * nh` -/

/-- `a2 = alpha * alpha` for `alpha ∈ [2⁻⁷, 1]`. -/
theorem alphaSquaredFlChain (alpha : Bits) (halpha : exponent alpha < 255)
    (hlo : (1 / 128 : Rat) ≤ value alpha) (hhi : value alpha ≤ 1) :
    exponent (mul alpha alpha).bits < 255 ∧
      Fl u24 ((value alpha : ℝ) * (value alpha : ℝ))
        ((value (mul alpha alpha).bits : Rat) : ℝ) := by
  have h0 : (0 : Rat) ≤ value alpha := by linarith
  have hsq_lo : (1 / 16384 : Rat) ≤ value alpha * value alpha := by
    have := mul_le_mul hlo hlo (by norm_num) h0
    norm_num at this
    exact this
  have hsq_hi : value alpha * value alpha ≤ 1 := by
    have := mul_le_mul hhi hhi h0 (by norm_num)
    simpa using this
  apply mul_Fl alpha alpha halpha halpha
  · right
    rw [abs_of_nonneg (by positivity)]
    have hp : pow2 (-126) ≤ (1 / 16384 : Rat) := by norm_num [pow2]
    linarith
  · rw [abs_of_nonneg (by positivity)]
    have hb : (1 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith

/-- `h2 = nh * nh` on the normal branch: `nh = 0` or `|nh| ≥ 2⁻⁶³`. -/
theorem nhSquaredFlChain (nh : Bits) (hnh : exponent nh < 255)
    (hlo : value nh = 0 ∨ pow2 (-63) ≤ |value nh|)
    (hhi : |value nh| ≤ 1) :
    exponent (mul nh nh).bits < 255 ∧
      Fl u24 ((value nh : ℝ) * (value nh : ℝ))
        ((value (mul nh nh).bits : Rat) : ℝ) := by
  apply mul_Fl nh nh hnh hnh
  · rcases hlo with hzero | hge
    · left
      rw [hzero]
      ring
    · right
      rw [abs_mul]
      have hm := mul_le_mul hge hge (by norm_num [pow2]) (abs_nonneg _)
      have hp : pow2 (-126) = pow2 (-63) * pow2 (-63) := by norm_num [pow2]
      rw [hp]
      exact hm
  · rw [abs_mul]
    have h2 : |value nh| * |value nh| ≤ 1 := by
      have := mul_le_mul hhi hhi (abs_nonneg _) (by norm_num)
      simpa using this
    have hb : (1 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith

/-! ## `d = (1 - h2) + a2 * h2` -/

/-- The `d` step of `ggx_D` with derived side conditions, plus the range facts
`2⁻⁴⁷ ≤ d` and `d ≤ 8` that the division step consumes. -/
theorem distributionDenomFlChain (a2 h2 : Bits)
    (ha2 : exponent a2 < 255) (hh2 : exponent h2 < 255)
    (ha2lo : pow2 (-6) ≤ value a2) (ha2hi : value a2 ≤ 1)
    (hh2lo : pow2 (-40) ≤ value h2) (hh2hi : value h2 ≤ 1) :
    exponent (sub oneBits h2).bits < 255 ∧
    exponent (mul a2 h2).bits < 255 ∧
    exponent (add (sub oneBits h2).bits (mul a2 h2).bits).bits < 255 ∧
    Fl u24 ((1 : ℝ) - (value h2 : ℝ))
      ((value (sub oneBits h2).bits : Rat) : ℝ) ∧
    Fl u24 ((value a2 : ℝ) * (value h2 : ℝ))
      ((value (mul a2 h2).bits : Rat) : ℝ) ∧
    Fl u24 ((value (sub oneBits h2).bits : ℝ)
        + (value (mul a2 h2).bits : ℝ))
      ((value (add (sub oneBits h2).bits (mul a2 h2).bits).bits : Rat) : ℝ) ∧
    pow2 (-48) ≤ value (add (sub oneBits h2).bits (mul a2 h2).bits).bits ∧
    value (add (sub oneBits h2).bits (mul a2 h2).bits).bits ≤ 8 := by
  have hh2_0 : (0 : Rat) ≤ value h2 := by
    have hp : (0 : Rat) < pow2 (-40) := by norm_num [pow2]
    linarith
  have ha2_0 : (0 : Rat) ≤ value a2 := by
    have hp : (0 : Rat) < pow2 (-6) := by norm_num [pow2]
    linarith
  -- step 1: 1 - h2
  have hw := distributionOneSubFlChain h2 hh2 hh2_0 hh2hi
  have hw_r0 : (0 : ℝ) ≤ (1 : ℝ) - (value h2 : ℝ) := by
    have hh : (value h2 : ℝ) ≤ 1 := by exact_mod_cast hh2hi
    linarith
  have hw_nn : (0 : ℝ) ≤ ((value (sub oneBits h2).bits : Rat) : ℝ) :=
    Fl_nonneg hw.2 hw_r0 (by norm_num [u24])
  -- step 2: a2 * h2
  have hprod_lo : ((pow2 (-46) : Rat) : ℝ) ≤ (value a2 : ℝ) * (value h2 : ℝ) := by
    have hq : pow2 (-46) ≤ value a2 * value h2 := by
      have hm := mul_le_mul ha2lo hh2lo (by norm_num [pow2]) ha2_0
      norm_num [pow2] at hm ⊢
      exact hm
    exact_mod_cast hq
  have hprod_hi : (value a2 : ℝ) * (value h2 : ℝ) ≤ 1 := by
    have hq : value a2 * value h2 ≤ 1 := by
      have hm := mul_le_mul ha2hi hh2hi hh2_0 (by norm_num)
      simpa using hm
    exact_mod_cast hq
  have hprod_r0 : (0 : ℝ) ≤ (value a2 : ℝ) * (value h2 : ℝ) := by
    have h1 : (0 : ℝ) ≤ (value a2 : ℝ) := by exact_mod_cast ha2_0
    have h2 : (0 : ℝ) ≤ (value h2 : ℝ) := by exact_mod_cast hh2_0
    positivity
  have hp_n : value a2 * value h2 = 0 ∨ pow2 (-126) ≤ |value a2 * value h2| := by
    right
    rw [abs_of_nonneg (by positivity)]
    have hp : pow2 (-126) ≤ pow2 (-46) := by norm_num [pow2]
    have hq : pow2 (-46) ≤ value a2 * value h2 := by
      have hm := mul_le_mul ha2lo hh2lo (by norm_num [pow2]) ha2_0
      norm_num [pow2] at hm ⊢
      exact hm
    linarith
  have hp_f : |value a2 * value h2| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_nonneg (by positivity)]
    have hq : value a2 * value h2 ≤ 1 := by
      have hm := mul_le_mul ha2hi hh2hi hh2_0 (by norm_num)
      simpa using hm
    have hb : (1 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith
  have hp := mul_Fl a2 h2 ha2 hh2 hp_n hp_f
  have hp_nn : (0 : ℝ) ≤ ((value (mul a2 h2).bits : Rat) : ℝ) :=
    Fl_nonneg hp.2 hprod_r0 (by norm_num [u24])
  have hp_low : ((pow2 (-47) : Rat) : ℝ) ≤ ((value (mul a2 h2).bits : Rat) : ℝ) := by
    have h := Fl_lower hp.2 hprod_lo (by norm_num [u24]) (by norm_num [pow2])
    have hc : (((pow2 (-46) : Rat) : ℝ)) / 2 = ((pow2 (-47) : Rat) : ℝ) := by norm_num [pow2]
    linarith [h, hc]
  have hp_upp : ((value (mul a2 h2).bits : Rat) : ℝ) ≤ 2 := by
    simpa using Fl_upper hp.2 hprod_r0 hprod_hi (by norm_num [u24])
  -- step 3: w + p
  have hw'_nonneg : (0 : Rat) ≤ value (sub oneBits h2).bits := by exact_mod_cast hw_nn
  have hp'_nonneg : (0 : Rat) ≤ value (mul a2 h2).bits := by exact_mod_cast hp_nn
  have hsum_nonneg : (0 : Rat) ≤ value (sub oneBits h2).bits + value (mul a2 h2).bits := by
    linarith
  have hsum_r0 : (0 : ℝ) ≤ ((value (sub oneBits h2).bits : Rat) : ℝ)
      + ((value (mul a2 h2).bits : Rat) : ℝ) := by
    have h1 : (0 : ℝ) ≤ ((value (sub oneBits h2).bits : Rat) : ℝ) := hw_nn
    have h2 : (0 : ℝ) ≤ ((value (mul a2 h2).bits : Rat) : ℝ) := hp_nn
    linarith
  have hd_n : value (sub oneBits h2).bits + value (mul a2 h2).bits = 0 ∨
      pow2 (-126) ≤ |value (sub oneBits h2).bits + value (mul a2 h2).bits| := by
    right
    rw [abs_of_nonneg hsum_nonneg]
    have hlow : ((pow2 (-126) : Rat) : ℝ) ≤
        ((value (sub oneBits h2).bits : Rat) : ℝ)
          + ((value (mul a2 h2).bits : Rat) : ℝ) := by
      have h1 : ((pow2 (-126) : Rat) : ℝ) ≤ ((pow2 (-47) : Rat) : ℝ) := by norm_num [pow2]
      linarith [hp_low]
    exact_mod_cast hlow
  have hd_f : |value (sub oneBits h2).bits + value (mul a2 h2).bits| <
      magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_nonneg hsum_nonneg]
    have hw_le : ((value (sub oneBits h2).bits : Rat) : ℝ) ≤ 2 := by
      simpa using Fl_upper (B := 1) hw.2 hw_r0 (by
        have hh : (value h2 : ℝ) ≤ 1 := by exact_mod_cast hh2hi
        have hh0 : (0 : ℝ) ≤ (value h2 : ℝ) := by exact_mod_cast hh2_0
        linarith) (by norm_num [u24])
    have hsum_le : ((value (sub oneBits h2).bits : Rat) : ℝ)
        + ((value (mul a2 h2).bits : Rat) : ℝ) ≤ 4 := by linarith [hp_upp]
    have hR : ((value (sub oneBits h2).bits : Rat) : ℝ)
        + ((value (mul a2 h2).bits : Rat) : ℝ) < ((magnitudeRat maxFinite + pow2 103 : Rat) : ℝ) := by
      have hb : (4 : Rat) < magnitudeRat maxFinite + pow2 103 := by
        norm_num [magnitudeRat, maxFinite, pow2]
      have hbR : (4 : ℝ) < ((magnitudeRat maxFinite + pow2 103 : Rat) : ℝ) := by
        exact_mod_cast hb
      linarith
    exact_mod_cast hR
  have hd := add_Fl (sub oneBits h2).bits (mul a2 h2).bits hw.1 hp.1 hd_n hd_f
  refine ⟨hw.1, hp.1, hd.1, hw.2, hp.2, hd.2, ?_, ?_⟩
  · -- d ≥ 2⁻⁴⁸
    have hlow : ((pow2 (-47) : Rat) : ℝ) ≤ ((value (sub oneBits h2).bits : Rat) : ℝ)
        + ((value (mul a2 h2).bits : Rat) : ℝ) := by linarith [hp_low]
    have h1 : (((pow2 (-47) : Rat) : ℝ)) / 2 ≤
        ((value (add (sub oneBits h2).bits (mul a2 h2).bits).bits : Rat) : ℝ) :=
      Fl_lower hd.2 hlow (by norm_num [u24]) (by norm_num [pow2])
    have hc : ((pow2 (-48) : Rat) : ℝ) = (((pow2 (-47) : Rat) : ℝ)) / 2 := by norm_num [pow2]
    have h2' : ((pow2 (-48) : Rat) : ℝ) ≤
        ((value (add (sub oneBits h2).bits (mul a2 h2).bits).bits : Rat) : ℝ) := by
      rw [hc]
      exact h1
    exact_mod_cast h2'
  · -- d ≤ 8
    have hw_le : ((value (sub oneBits h2).bits : Rat) : ℝ) ≤ 2 := by
      simpa using Fl_upper (B := 1) hw.2 hw_r0 (by
        have hh : (value h2 : ℝ) ≤ 1 := by exact_mod_cast hh2hi
        have hh0 : (0 : ℝ) ≤ (value h2 : ℝ) := by exact_mod_cast hh2_0
        linarith) (by norm_num [u24])
    have hsum_le : ((value (sub oneBits h2).bits : Rat) : ℝ)
        + ((value (mul a2 h2).bits : Rat) : ℝ) ≤ 4 := by linarith [hp_upp]
    have h1 : ((value (add (sub oneBits h2).bits (mul a2 h2).bits).bits : Rat) : ℝ) ≤ 2 * 4 :=
      Fl_upper hd.2 hsum_r0 hsum_le (by norm_num [u24])
    have h2' : ((value (add (sub oneBits h2).bits (mul a2 h2).bits).bits : Rat) : ℝ) ≤ 8 := by
      norm_num at h1 ⊢
      exact h1
    exact_mod_cast h2'

/-! ## `D = a2 / (pi * d * d)` -/

/-- The final division of `ggx_D`: `t1 = pi*d`, `t2 = t1*d`, `D = a2/t2`, all in
the renderer's order.  Discharges the three `Fl u24` facts and the range facts
`2⁻¹⁸ ≤ D ≤ 2¹⁰¹` the lobe-weight step consumes. -/
theorem distributionFlChain (a2 d : Bits)
    (ha2 : exponent a2 < 255) (hd : exponent d < 255)
    (ha2lo : pow2 (-6) ≤ value a2) (ha2hi : value a2 ≤ 1)
    (hd0 : (0 : Rat) ≤ value d) (hdlo : pow2 (-48) ≤ value d) (hdhi : value d ≤ 8) :
    exponent (mul piBits d).bits < 255 ∧
    exponent (mul (mul piBits d).bits d).bits < 255 ∧
    exponent (div a2 (mul (mul piBits d).bits d).bits).bits < 255 ∧
    Fl u24 ((value piBits : ℝ) * (value d : ℝ))
      ((value (mul piBits d).bits : Rat) : ℝ) ∧
    Fl u24 (((value (mul piBits d).bits : Rat) : ℝ) * (value d : ℝ))
      ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ) ∧
    Fl u24 ((value a2 : ℝ) / ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ))
      ((value (div a2 (mul (mul piBits d).bits d).bits).bits : Rat) : ℝ) ∧
    pow2 (-18) ≤ value (div a2 (mul (mul piBits d).bits d).bits).bits ∧
    value (div a2 (mul (mul piBits d).bits d).bits).bits ≤ pow2 101 := by
  have hpi_pos : (0 : Rat) < value piBits := piBits_pos
  have hd_pos : (0 : Rat) < value d := lt_of_lt_of_le (by norm_num [pow2]) hdlo
  -- t1 = pi * d
  have h1_n : value piBits * value d = 0 ∨ pow2 (-126) ≤ |value piBits * value d| := by
    right
    rw [abs_of_pos (mul_pos hpi_pos hd_pos)]
    have hm := rat_mul_le_mul piBits_lower hdlo (by norm_num) (by norm_num [pow2])
    have hp : pow2 (-126) ≤ (3 : Rat) * pow2 (-48) := by norm_num [pow2]
    linarith
  have h1_f : |value piBits * value d| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_pos (mul_pos hpi_pos hd_pos)]
    have hm := rat_mul_le_mul piBits_upper hdhi hpi_pos.le hd0
    norm_num at hm
    have hb : (32 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith
  have h1 := mul_Fl piBits d (by decide +kernel) hd h1_n h1_f
  have h1_r0 : (0 : ℝ) ≤ (value piBits : ℝ) * (value d : ℝ) := by
    have h1' : (0 : ℝ) < (value piBits : ℝ) := by exact_mod_cast hpi_pos
    have h2' : (0 : ℝ) < (value d : ℝ) := by exact_mod_cast hd_pos
    positivity
  have t1_lo : ((pow2 (-50) : Rat) : ℝ) ≤ ((value (mul piBits d).bits : Rat) : ℝ) := by
    have hm : (((3 : Rat) * pow2 (-48) : Rat) : ℝ)
        ≤ ((value piBits : Rat) : ℝ) * ((value d : Rat) : ℝ) := by
      have := rat_mul_le_mul piBits_lower hdlo (by norm_num) (by norm_num [pow2])
      exact_mod_cast this
    have h := Fl_lower h1.2 hm (by norm_num [u24]) (by norm_num [pow2])
    have hc : (((3 : Rat) * pow2 (-48) : Rat) : ℝ) / 2
        = (((3 : Rat) * pow2 (-49) : Rat) : ℝ) := by norm_num [pow2]
    have h2' : ((pow2 (-50) : Rat) : ℝ) ≤ (((3 : Rat) * pow2 (-49) : Rat) : ℝ) := by
      norm_num [pow2]
    linarith [h, hc, h2']
  have t1_hi : ((value (mul piBits d).bits : Rat) : ℝ) ≤ 64 := by
    have hm : ((value piBits : Rat) : ℝ) * ((value d : Rat) : ℝ) ≤ 32 := by
      have := rat_mul_le_mul piBits_upper hdhi hpi_pos.le hd0
      norm_num at this ⊢
      exact_mod_cast this
    have h := Fl_upper (B := 32) h1.2 h1_r0 hm (by norm_num [u24])
    norm_num at h ⊢
    exact h
  -- t2 = (pi*d) * d
  have ht1_pos : (0 : Rat) < value (mul piBits d).bits := by
    have hp : (0 : Rat) < pow2 (-50) := by norm_num [pow2]
    have : ((pow2 (-50) : Rat) : ℝ) ≤ ((value (mul piBits d).bits : Rat) : ℝ) := t1_lo
    have hq : pow2 (-50) ≤ value (mul piBits d).bits := by exact_mod_cast this
    linarith
  have h2_n : value (mul piBits d).bits * value d = 0 ∨
      pow2 (-126) ≤ |value (mul piBits d).bits * value d| := by
    right
    rw [abs_of_pos (mul_pos ht1_pos hd_pos)]
    have hq : pow2 (-50) ≤ value (mul piBits d).bits := by
      have : ((pow2 (-50) : Rat) : ℝ) ≤ ((value (mul piBits d).bits : Rat) : ℝ) := t1_lo
      exact_mod_cast this
    have hm := rat_mul_le_mul hq hdlo (by norm_num [pow2]) (by norm_num [pow2])
    have hp : pow2 (-126) ≤ pow2 (-50) * pow2 (-48) := by norm_num [pow2]
    linarith
  have h2_f : |value (mul piBits d).bits * value d| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_pos (mul_pos ht1_pos hd_pos)]
    have hq : value (mul piBits d).bits ≤ 64 := by
      have : ((value (mul piBits d).bits : Rat) : ℝ) ≤ 64 := t1_hi
      exact_mod_cast this
    have hm := rat_mul_le_mul hq hdhi ht1_pos.le hd0
    norm_num at hm
    have hb : (512 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith
  have h2 := mul_Fl (mul piBits d).bits d h1.1 hd h2_n h2_f
  have h2_r0 : (0 : ℝ) ≤ ((value (mul piBits d).bits : Rat) : ℝ) * (value d : ℝ) := by
    have h1' : (0 : ℝ) < ((value (mul piBits d).bits : Rat) : ℝ) := by exact_mod_cast ht1_pos
    have h2' : (0 : ℝ) < (value d : ℝ) := by exact_mod_cast hd_pos
    positivity
  have t2_lo : ((pow2 (-100) : Rat) : ℝ)
      ≤ ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ) := by
    have hm : (((pow2 (-50) * pow2 (-48) : Rat)) : ℝ)
        ≤ ((value (mul piBits d).bits : Rat) : ℝ) * ((value d : Rat) : ℝ) := by
      have hq : pow2 (-50) ≤ value (mul piBits d).bits := by
        have : ((pow2 (-50) : Rat) : ℝ) ≤ ((value (mul piBits d).bits : Rat) : ℝ) := t1_lo
        exact_mod_cast this
      have := rat_mul_le_mul hq hdlo (by norm_num [pow2]) (by norm_num [pow2])
      exact_mod_cast this
    have h := Fl_lower h2.2 hm (by norm_num [u24]) (by norm_num [pow2])
    have hc : (((pow2 (-50) * pow2 (-48) : Rat)) : ℝ) / 2
        = (((pow2 (-99) : Rat)) : ℝ) := by norm_num [pow2]
    have h2' : ((pow2 (-100) : Rat) : ℝ) ≤ ((pow2 (-99) : Rat) : ℝ) := by norm_num [pow2]
    linarith [h, hc, h2']
  have t2_hi : ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ) ≤ 1024 := by
    have hm : ((value (mul piBits d).bits : Rat) : ℝ) * ((value d : Rat) : ℝ) ≤ 512 := by
      have hq : value (mul piBits d).bits ≤ 64 := by
        have : ((value (mul piBits d).bits : Rat) : ℝ) ≤ 64 := t1_hi
        exact_mod_cast this
      have := rat_mul_le_mul hq hdhi ht1_pos.le hd0
      norm_num at this ⊢
      exact_mod_cast this
    have h := Fl_upper (B := 512) h2.2 h2_r0 hm (by norm_num [u24])
    norm_num at h ⊢
    exact h
  -- D = a2 / t2
  have ht2_pos : (0 : Rat) < value (mul (mul piBits d).bits d).bits := by
    have : ((pow2 (-100) : Rat) : ℝ)
        ≤ ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ) := t2_lo
    have hq : pow2 (-100) ≤ value (mul (mul piBits d).bits d).bits := by exact_mod_cast this
    have hp : (0 : Rat) < pow2 (-100) := by norm_num [pow2]
    linarith
  have ht2_le : value (mul (mul piBits d).bits d).bits ≤ 1024 := by
    have : ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ) ≤ 1024 := t2_hi
    exact_mod_cast this
  have ha2_pos : (0 : Rat) < value a2 := lt_of_lt_of_le (by norm_num [pow2]) ha2lo
  have hq_lo_rat : pow2 (-16) ≤ value a2 / value (mul (mul piBits d).bits d).bits := by
    rw [le_div_iff₀ ht2_pos]
    have hm := rat_mul_le_mul ha2lo ht2_le (by norm_num [pow2]) ht2_pos.le
    have hc : pow2 (-16) * 1024 = pow2 (-6) := by norm_num [pow2]
    nlinarith [hm, hc, ha2lo]
  have hq_hi_rat : value a2 / value (mul (mul piBits d).bits d).bits ≤ pow2 100 := by
    rw [div_le_iff₀ ht2_pos]
    have ht2' : pow2 (-100) ≤ value (mul (mul piBits d).bits d).bits := by
      have : ((pow2 (-100) : Rat) : ℝ) ≤
          ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ) := t2_lo
      exact_mod_cast this
    have h1 : (1 : Rat) ≤ (pow2 100) * pow2 (-100) := by norm_num [pow2]
    have h2' : (pow2 100) * pow2 (-100)
        ≤ (pow2 100) * value (mul (mul piBits d).bits d).bits :=
      mul_le_mul_of_nonneg_left ht2' (by norm_num [pow2])
    nlinarith [ha2hi]
  have hq_lo_R : ((pow2 (-16) : Rat) : ℝ)
      ≤ (value a2 : ℝ) / ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ) := by
    exact_mod_cast hq_lo_rat
  have hq_hi_R : (value a2 : ℝ) / ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ)
      ≤ ((pow2 100 : Rat) : ℝ) := by
    exact_mod_cast hq_hi_rat
  have hqpos_R : (0 : ℝ) ≤ (value a2 : ℝ) / ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ) := by
    have h1 : (0 : ℝ) < (value a2 : ℝ) := by exact_mod_cast ha2_pos
    have h2 : (0 : ℝ) < ((value (mul (mul piBits d).bits d).bits : Rat) : ℝ) := by
      exact_mod_cast ht2_pos
    positivity
  have hq_n : value a2 / value (mul (mul piBits d).bits d).bits = 0 ∨
      pow2 (-126) ≤ |value a2 / value (mul (mul piBits d).bits d).bits| := by
    right
    rw [abs_of_pos (div_pos ha2_pos ht2_pos)]
    have hp : pow2 (-126) ≤ pow2 (-16) := by norm_num [pow2]
    linarith
  have hq_f : |value a2 / value (mul (mul piBits d).bits d).bits| <
      magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_pos (div_pos ha2_pos ht2_pos)]
    have hb : pow2 100 < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith
  have hnz : isZero (mul (mul piBits d).bits d).bits = false := by
    by_contra h
    have hf : isZero (mul (mul piBits d).bits d).bits = true := by simpa using h
    have := value_of_isZero hf
    linarith
  have hq := div_Fl a2 (mul (mul piBits d).bits d).bits ha2 h2.1 hnz hq_n hq_f
  refine ⟨h1.1, h2.1, hq.1, h1.2, h2.2, hq.2, ?_, ?_⟩
  · -- D ≥ 2⁻¹⁸
    have h := Fl_lower hq.2 hq_lo_R (by norm_num [u24]) (by norm_num [pow2])
    have hc : (((pow2 (-16) : Rat)) : ℝ) / 2 = ((pow2 (-17) : Rat) : ℝ) := by norm_num [pow2]
    have h2' : ((pow2 (-18) : Rat) : ℝ) ≤ ((pow2 (-17) : Rat) : ℝ) := by norm_num [pow2]
    have hR : ((pow2 (-18) : Rat) : ℝ)
        ≤ ((value (div a2 (mul (mul piBits d).bits d).bits).bits : Rat) : ℝ) := by
      linarith [h, hc, h2']
    exact_mod_cast hR
  · -- D ≤ 2¹⁰¹
    have h := Fl_upper (B := (pow2 100 : Rat)) hq.2 hqpos_R hq_hi_R (by norm_num [u24])
    have hc : (2 : ℝ) * ((pow2 100 : Rat) : ℝ) = ((pow2 101 : Rat) : ℝ) := by norm_num [pow2]
    have hR : ((value (div a2 (mul (mul piBits d).bits d).bits).bits : Rat) : ℝ)
        ≤ ((pow2 101 : Rat) : ℝ) := by
      linarith [h, hc]
    exact_mod_cast hR

end MtlxSpec.LobeError
