import Mathlib
import MtlxSpec.LobeErrorBridge

/-!
EXT-SUPPORT: EXT-001 — concrete binary32 Fl facts for the Fresnel rs chain.

`fresnelAbs_grazing` needs `Fl` premises for `eta*c`, `eta*c - t`, `eta*c + t`,
`rs = num/den` and `rs²`.  This module discharges them directly from the executable
binary32 operations in `Binary32` (`mul_Fl`, `sub_Fl`, `add_Fl`, `div_Fl`), leaving only
the normal-range and nonzero side conditions.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Binary32

/-- The executable binary32 rs² chain satisfies the Fl premises of `rs2_rel_variable`. -/
theorem fresnelRsFlChain (eta c t : Bits)
    (heta : exponent eta < 255) (hc : exponent c < 255) (ht : exponent t < 255)
    (hn_eta_c : value eta * value c = 0 ∨ pow2 (-126) ≤ |value eta * value c|)
    (hf_eta_c : |value eta * value c| < magnitudeRat maxFinite + pow2 103)
    (hn_num : value (mul eta c).bits - value t = 0 ∨
      pow2 (-126) ≤ |value (mul eta c).bits - value t|)
    (hf_num : |value (mul eta c).bits - value t| < magnitudeRat maxFinite + pow2 103)
    (hn_den : value (mul eta c).bits + value t = 0 ∨
      pow2 (-126) ≤ |value (mul eta c).bits + value t|)
    (hf_den : |value (mul eta c).bits + value t| < magnitudeRat maxFinite + pow2 103)
    (hden_nz : isZero (add (mul eta c).bits t).bits = false)
    (hn_rs : value (sub (mul eta c).bits t).bits /
              value (add (mul eta c).bits t).bits = 0 ∨
      pow2 (-126) ≤ |value (sub (mul eta c).bits t).bits /
              value (add (mul eta c).bits t).bits|)
    (hf_rs : |value (sub (mul eta c).bits t).bits /
              value (add (mul eta c).bits t).bits| <
      magnitudeRat maxFinite + pow2 103)
    (hn_rs2 : value (div (sub (mul eta c).bits t).bits
                        (add (mul eta c).bits t).bits).bits *
              value (div (sub (mul eta c).bits t).bits
                        (add (mul eta c).bits t).bits).bits = 0 ∨
      pow2 (-126) ≤ |value (div (sub (mul eta c).bits t).bits
                        (add (mul eta c).bits t).bits).bits *
                     value (div (sub (mul eta c).bits t).bits
                        (add (mul eta c).bits t).bits).bits|)
    (hf_rs2 : |value (div (sub (mul eta c).bits t).bits
                        (add (mul eta c).bits t).bits).bits *
              value (div (sub (mul eta c).bits t).bits
                        (add (mul eta c).bits t).bits).bits| <
      magnitudeRat maxFinite + pow2 103) :
    Fl u24 ((value eta : ℝ) * (value c : ℝ)) ((value (mul eta c).bits : Rat) : ℝ) ∧
    Fl u24 ((value (mul eta c).bits : ℝ) - (value t : ℝ))
      ((value (sub (mul eta c).bits t).bits : Rat) : ℝ) ∧
    Fl u24 ((value (mul eta c).bits : ℝ) + (value t : ℝ))
      ((value (add (mul eta c).bits t).bits : Rat) : ℝ) ∧
    Fl u24 ((value (sub (mul eta c).bits t).bits : ℝ) /
            (value (add (mul eta c).bits t).bits : ℝ))
      ((value (div (sub (mul eta c).bits t).bits
        (add (mul eta c).bits t).bits).bits : Rat) : ℝ) ∧
    Fl u24 (((value (div (sub (mul eta c).bits t).bits
        (add (mul eta c).bits t).bits).bits : ℝ)) *
            ((value (div (sub (mul eta c).bits t).bits
        (add (mul eta c).bits t).bits).bits : ℝ)))
      ((value (mul (div (sub (mul eta c).bits t).bits
        (add (mul eta c).bits t).bits).bits
              (div (sub (mul eta c).bits t).bits
        (add (mul eta c).bits t).bits).bits).bits : Rat) : ℝ) := by
  have hmul := mul_Fl eta c heta hc hn_eta_c hf_eta_c
  have hsub := sub_Fl (mul eta c).bits t hmul.1 ht hn_num hf_num
  have hadd := add_Fl (mul eta c).bits t hmul.1 ht hn_den hf_den
  have hdiv := div_Fl (sub (mul eta c).bits t).bits (add (mul eta c).bits t).bits
    hsub.1 hadd.1 hden_nz hn_rs hf_rs
  have hmul2 := mul_Fl (div (sub (mul eta c).bits t).bits
      (add (mul eta c).bits t).bits).bits
    (div (sub (mul eta c).bits t).bits (add (mul eta c).bits t).bits).bits
    hdiv.1 hdiv.1 hn_rs2 hf_rs2
  exact ⟨hmul.2, hsub.2, hadd.2, hdiv.2, hmul2.2⟩

end MtlxSpec.LobeError
