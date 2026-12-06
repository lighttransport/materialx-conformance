import Mathlib
import MtlxSpec.Extension.ConcreteDChain

/-!
EXT-SUPPORT: EXT-001 — concrete binary32 Smith mask and lobe-weight chains.

This module *assembles* the `Fl u24` facts of the executable binary32 expressions
in lightrt `examples/mtlxrender/bsdf.c`, in the renderer's operation order.  It
follows the established two-tier idiom of `Extension/ConcreteFlChain.lean` vs
`MtlxSpec/FresnelFlChain.lean`: the assembly theorems take the normal-range and
finiteness side conditions of each step as explicit hypotheses, and a separate
derived module discharges them from input ranges.

```
float root = sqrtf(a2 + (1 - a2) * mu * mu);          /* lv from maskViewFlChain */
float g1   = 2.0f * mu / (mu + root);
float ll   = sqrtf(a2 + (1 - a2) * NdotL * NdotL);
float num  = 2.0f * NdotV * NdotL;
float den  = NdotV * ll + NdotL * lv;
float G2   = num / den;
sum += fr * G2 / g1;                                  /* lobe weight */
```

What is pinned here and cannot drift silently:

* the parse order `(2·v)` then `·l`, and `(v·ll) + (l·lv)` — not the algebraically
  equivalent `v(l+lv)/(v·ll + l·lv)`;
* the division `num/den` before the weight, and `(fr·G2)/g1` rather than
  `fr·(G2/g1)`;
* one `Fl u24` fact per executable operation, so the weight's relative error is
  the sum of the per-operation roundings rather than an unstated bound.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Binary32

/-- `2.0f` as a binary32 pattern. -/
def twoBits : Bits := 0x40000000

theorem twoBits_finite : exponent twoBits < 255 := by decide +kernel

theorem twoBits_value : value twoBits = 2 := by decide +kernel

/-! ## `g1 = (2·v) / (v + root)` -/

/-- The g1 helper of `ms_interface_albedo_sample`: `(2·v)` then `/(v + root)`. -/
theorem ggxG1FlChain (v rt : Bits)
    (hv : exponent v < 255) (hrt : exponent rt < 255)
    (hn_t1 : value twoBits * value v = 0 ∨ pow2 (-126) ≤ |value twoBits * value v|)
    (hf_t1 : |value twoBits * value v| < magnitudeRat maxFinite + pow2 103)
    (hn_d : value v + value rt = 0 ∨ pow2 (-126) ≤ |value v + value rt|)
    (hf_d : |value v + value rt| < magnitudeRat maxFinite + pow2 103)
    (hn_q : value (mul twoBits v).bits / value (add v rt).bits = 0 ∨
      pow2 (-126) ≤ |value (mul twoBits v).bits / value (add v rt).bits|)
    (hf_q : |value (mul twoBits v).bits / value (add v rt).bits| <
      magnitudeRat maxFinite + pow2 103)
    (hnz : isZero (add v rt).bits = false) :
    exponent (mul twoBits v).bits < 255 ∧
    exponent (add v rt).bits < 255 ∧
    exponent (div (mul twoBits v).bits (add v rt).bits).bits < 255 ∧
    Fl u24 ((value twoBits : ℝ) * (value v : ℝ))
      ((value (mul twoBits v).bits : Rat) : ℝ) ∧
    Fl u24 ((value v : ℝ) + (value rt : ℝ))
      ((value (add v rt).bits : Rat) : ℝ) ∧
    Fl u24 (((value (mul twoBits v).bits : Rat) : ℝ) / ((value (add v rt).bits : Rat) : ℝ))
      ((value (div (mul twoBits v).bits (add v rt).bits).bits : Rat) : ℝ) := by
  have h1 := mul_Fl twoBits v (by decide +kernel) hv hn_t1 hf_t1
  have hd := add_Fl v rt hv hrt hn_d hf_d
  have hq := div_Fl (mul twoBits v).bits (add v rt).bits h1.1 hd.1 hnz hn_q hf_q
  exact ⟨h1.1, hd.1, hq.1, h1.2, hd.2, hq.2⟩

/-! ## `ggx_G` numerator and denominator -/

/-- `num = (2·v)·l`: the renderer multiplies `2.0f * NdotV` first. -/
theorem ggxNumeratorFlChain (v l : Bits)
    (hv : exponent v < 255) (hl : exponent l < 255)
    (hn_t1 : value twoBits * value v = 0 ∨ pow2 (-126) ≤ |value twoBits * value v|)
    (hf_t1 : |value twoBits * value v| < magnitudeRat maxFinite + pow2 103)
    (hn_n : value (mul twoBits v).bits * value l = 0 ∨
      pow2 (-126) ≤ |value (mul twoBits v).bits * value l|)
    (hf_n : |value (mul twoBits v).bits * value l| < magnitudeRat maxFinite + pow2 103) :
    exponent (mul twoBits v).bits < 255 ∧
    exponent (mul (mul twoBits v).bits l).bits < 255 ∧
    Fl u24 ((value twoBits : ℝ) * (value v : ℝ))
      ((value (mul twoBits v).bits : Rat) : ℝ) ∧
    Fl u24 (((value (mul twoBits v).bits : Rat) : ℝ) * (value l : ℝ))
      ((value (mul (mul twoBits v).bits l).bits : Rat) : ℝ) := by
  have h1 := mul_Fl twoBits v (by decide +kernel) hv hn_t1 hf_t1
  have h2 := mul_Fl (mul twoBits v).bits l h1.1 hl hn_n hf_n
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-- `den = v·ll + l·lv`: the renderer's `NdotV * ll + NdotL * lv`. -/
theorem ggxDenomFlChain (v l lv ll : Bits)
    (hv : exponent v < 255) (hl : exponent l < 255)
    (hlv : exponent lv < 255) (hll : exponent ll < 255)
    (hn_p : value v * value ll = 0 ∨ pow2 (-126) ≤ |value v * value ll|)
    (hf_p : |value v * value ll| < magnitudeRat maxFinite + pow2 103)
    (hn_q : value l * value lv = 0 ∨ pow2 (-126) ≤ |value l * value lv|)
    (hf_q : |value l * value lv| < magnitudeRat maxFinite + pow2 103)
    (hn_s : value (mul v ll).bits + value (mul l lv).bits = 0 ∨
      pow2 (-126) ≤ |value (mul v ll).bits + value (mul l lv).bits|)
    (hf_s : |value (mul v ll).bits + value (mul l lv).bits| <
      magnitudeRat maxFinite + pow2 103) :
    exponent (mul v ll).bits < 255 ∧
    exponent (mul l lv).bits < 255 ∧
    exponent (add (mul v ll).bits (mul l lv).bits).bits < 255 ∧
    Fl u24 ((value v : ℝ) * (value ll : ℝ)) ((value (mul v ll).bits : Rat) : ℝ) ∧
    Fl u24 ((value l : ℝ) * (value lv : ℝ)) ((value (mul l lv).bits : Rat) : ℝ) ∧
    Fl u24 (((value (mul v ll).bits : Rat) : ℝ) + ((value (mul l lv).bits : Rat) : ℝ))
      ((value (add (mul v ll).bits (mul l lv).bits).bits : Rat) : ℝ) := by
  have hp := mul_Fl v ll hv hll hn_p hf_p
  have hq := mul_Fl l lv hl hlv hn_q hf_q
  have hs := add_Fl (mul v ll).bits (mul l lv).bits hp.1 hq.1 hn_s hf_s
  exact ⟨hp.1, hq.1, hs.1, hp.2, hq.2, hs.2⟩

/-- `G2 = num / den`. -/
theorem ggxG2FlChain (num den : Bits)
    (hnum : exponent num < 255) (hden : exponent den < 255)
    (hn : value num / value den = 0 ∨ pow2 (-126) ≤ |value num / value den|)
    (hf : |value num / value den| < magnitudeRat maxFinite + pow2 103)
    (hnz : isZero den = false) :
    exponent (div num den).bits < 255 ∧
    Fl u24 ((value num : ℝ) / (value den : ℝ))
      ((value (div num den).bits : Rat) : ℝ) :=
  div_Fl num den hnum hden hnz hn hf

/-! ## Lobe weight `W = (fr·G2)/g1` -/

/-- The lobe weight exactly as the renderer accumulates it: `fr * G2 / g1`
parses as `(fr·G2)/g1`.  `W_T` uses `(1−fr)` in place of `fr` with the same
three operations, so its `Fl` fact follows from this theorem at
`fr' = 1−fr`. -/
theorem lobeWeightFlChain (fr g2 g1 : Bits)
    (hfr : exponent fr < 255) (hg2 : exponent g2 < 255) (hg1 : exponent g1 < 255)
    (hn_t : value fr * value g2 = 0 ∨ pow2 (-126) ≤ |value fr * value g2|)
    (hf_t : |value fr * value g2| < magnitudeRat maxFinite + pow2 103)
    (hn_w : value (mul fr g2).bits / value g1 = 0 ∨
      pow2 (-126) ≤ |value (mul fr g2).bits / value g1|)
    (hf_w : |value (mul fr g2).bits / value g1| < magnitudeRat maxFinite + pow2 103)
    (hnz : isZero g1 = false) :
    exponent (mul fr g2).bits < 255 ∧
    exponent (div (mul fr g2).bits g1).bits < 255 ∧
    Fl u24 ((value fr : ℝ) * (value g2 : ℝ))
      ((value (mul fr g2).bits : Rat) : ℝ) ∧
    Fl u24 (((value (mul fr g2).bits : Rat) : ℝ) / (value g1 : ℝ))
      ((value (div (mul fr g2).bits g1).bits : Rat) : ℝ) := by
  have ht := mul_Fl fr g2 hfr hg2 hn_t hf_t
  have hw := div_Fl (mul fr g2).bits g1 ht.1 hg1 hnz hn_w hf_w
  exact ⟨ht.1, hw.1, ht.2, hw.2⟩

/-! ## Transmissive lobe weight `W_T = ((1−fr)·G2)/g1` -/

/-- The transmission weight uses the same three operations with the complement
of the Fresnel factor. -/
theorem lobeWeightTransmitFlChain (oneMinusFr g2 g1 : Bits)
    (hfr : exponent oneMinusFr < 255) (hg2 : exponent g2 < 255) (hg1 : exponent g1 < 255)
    (hn_t : value oneMinusFr * value g2 = 0 ∨ pow2 (-126) ≤ |value oneMinusFr * value g2|)
    (hf_t : |value oneMinusFr * value g2| < magnitudeRat maxFinite + pow2 103)
    (hn_w : value (mul oneMinusFr g2).bits / value g1 = 0 ∨
      pow2 (-126) ≤ |value (mul oneMinusFr g2).bits / value g1|)
    (hf_w : |value (mul oneMinusFr g2).bits / value g1| < magnitudeRat maxFinite + pow2 103)
    (hnz : isZero g1 = false) :
    exponent (mul oneMinusFr g2).bits < 255 ∧
    exponent (div (mul oneMinusFr g2).bits g1).bits < 255 ∧
    Fl u24 ((value oneMinusFr : ℝ) * (value g2 : ℝ))
      ((value (mul oneMinusFr g2).bits : Rat) : ℝ) ∧
    Fl u24 (((value (mul oneMinusFr g2).bits : Rat) : ℝ) / (value g1 : ℝ))
      ((value (div (mul oneMinusFr g2).bits g1).bits : Rat) : ℝ) := by
  have ht := mul_Fl oneMinusFr g2 hfr hg2 hn_t hf_t
  have hw := div_Fl (mul oneMinusFr g2).bits g1 ht.1 hg1 hnz hn_w hf_w
  exact ⟨ht.1, hw.1, ht.2, hw.2⟩

end MtlxSpec.LobeError
