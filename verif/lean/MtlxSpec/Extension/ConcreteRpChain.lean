import Mathlib
import MtlxSpec.Extension.ConcreteFlChain

/-!
EXT-SUPPORT: EXT-001 — concrete binary32 Fl facts for the Fresnel rp chain.

Complements `fresnelRsFlChain`: the executable chain
`et = η·t`, `num = c − et`, `den = c + et`, `rp = num/den`, `rp²`
satisfies the `Fl` premises used by `errRp_le_grazing_u24` and `sharp_F_abs`.
Only normal-range/nonzero side conditions remain.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Binary32

/-- The executable binary32 rp² chain satisfies the Fl premises. -/
theorem fresnelRpFlChain (eta c t : Bits)
    (heta : exponent eta < 255) (hc : exponent c < 255) (ht : exponent t < 255)
    (hn_et : value eta * value t = 0 ∨ pow2 (-126) ≤ |value eta * value t|)
    (hf_et : |value eta * value t| < magnitudeRat maxFinite + pow2 103)
    (hn_num : value c - value (mul eta t).bits = 0 ∨
      pow2 (-126) ≤ |value c - value (mul eta t).bits|)
    (hf_num : |value c - value (mul eta t).bits| < magnitudeRat maxFinite + pow2 103)
    (hn_den : value c + value (mul eta t).bits = 0 ∨
      pow2 (-126) ≤ |value c + value (mul eta t).bits|)
    (hf_den : |value c + value (mul eta t).bits| < magnitudeRat maxFinite + pow2 103)
    (hden_nz : isZero (add c (mul eta t).bits).bits = false)
    (hn_rp : value (sub c (mul eta t).bits).bits /
              value (add c (mul eta t).bits).bits = 0 ∨
      pow2 (-126) ≤ |value (sub c (mul eta t).bits).bits /
              value (add c (mul eta t).bits).bits|)
    (hf_rp : |value (sub c (mul eta t).bits).bits /
              value (add c (mul eta t).bits).bits| < magnitudeRat maxFinite + pow2 103)
    (hn_rp2 : value (div (sub c (mul eta t).bits).bits
                        (add c (mul eta t).bits).bits).bits *
              value (div (sub c (mul eta t).bits).bits
                        (add c (mul eta t).bits).bits).bits = 0 ∨
      pow2 (-126) ≤ |value (div (sub c (mul eta t).bits).bits
                        (add c (mul eta t).bits).bits).bits *
                     value (div (sub c (mul eta t).bits).bits
                        (add c (mul eta t).bits).bits).bits|)
    (hf_rp2 : |value (div (sub c (mul eta t).bits).bits
                        (add c (mul eta t).bits).bits).bits *
              value (div (sub c (mul eta t).bits).bits
                        (add c (mul eta t).bits).bits).bits| <
      magnitudeRat maxFinite + pow2 103) :
    Fl u24 ((value eta : ℝ) * (value t : ℝ)) ((value (mul eta t).bits : Rat) : ℝ) ∧
    Fl u24 ((value c : ℝ) - (value (mul eta t).bits : ℝ))
      ((value (sub c (mul eta t).bits).bits : Rat) : ℝ) ∧
    Fl u24 ((value c : ℝ) + (value (mul eta t).bits : ℝ))
      ((value (add c (mul eta t).bits).bits : Rat) : ℝ) ∧
    Fl u24 ((value (sub c (mul eta t).bits).bits : ℝ) /
            (value (add c (mul eta t).bits).bits : ℝ))
      ((value (div (sub c (mul eta t).bits).bits
        (add c (mul eta t).bits).bits).bits : Rat) : ℝ) ∧
    Fl u24 (((value (div (sub c (mul eta t).bits).bits
        (add c (mul eta t).bits).bits).bits : ℝ)) *
            ((value (div (sub c (mul eta t).bits).bits
        (add c (mul eta t).bits).bits).bits : ℝ)))
      ((value (mul (div (sub c (mul eta t).bits).bits
        (add c (mul eta t).bits).bits).bits
              (div (sub c (mul eta t).bits).bits
        (add c (mul eta t).bits).bits).bits).bits : Rat) : ℝ) := by
  have het := mul_Fl eta t heta ht hn_et hf_et
  have hsub := sub_Fl c (mul eta t).bits hc het.1 hn_num hf_num
  have hadd := add_Fl c (mul eta t).bits hc het.1 hn_den hf_den
  have hdiv := div_Fl (sub c (mul eta t).bits).bits (add c (mul eta t).bits).bits
    hsub.1 hadd.1 hden_nz hn_rp hf_rp
  have hmul2 := mul_Fl (div (sub c (mul eta t).bits).bits
      (add c (mul eta t).bits).bits).bits
    (div (sub c (mul eta t).bits).bits (add c (mul eta t).bits).bits).bits
    hdiv.1 hdiv.1 hn_rp2 hf_rp2
  exact ⟨het.2, hsub.2, hadd.2, hdiv.2, hmul2.2⟩

end MtlxSpec.LobeError
