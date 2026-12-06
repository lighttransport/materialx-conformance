import Mathlib
import MtlxSpec.Extension.ConcreteRpChain

/-!
EXT-SUPPORT: EXT-001 — first half of the concrete Smith-mask Fl chain.

Discharges `Fl u24` for `w = 1-a2`, `w·v`, `(w·v)·v`, `a2+(w·v)·v` and
`sqrt(a2+(w·v)·v)` using the executable Binary32 operations.  These are the
first five premises of `LobeErrorG.rel_G`; the symmetric l-side and final
division chain remain separate obligations.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Binary32

theorem maskViewFlChain (a2 v : Bits)
    (ha2 : exponent a2 < 255) (hv : exponent v < 255)
    (hwFl : Fl u24 ((1 : ℝ) - (value a2 : ℝ)) ((value (sub oneBits a2).bits : Rat) : ℝ))
    (hwExp : exponent (sub oneBits a2).bits < 255)
    (hn_pv1 : value (sub oneBits a2).bits * value v = 0 ∨
      pow2 (-126) ≤ |value (sub oneBits a2).bits * value v|)
    (hf_pv1 : |value (sub oneBits a2).bits * value v| < magnitudeRat maxFinite + pow2 103)
    (hn_pv2 : value (mul (sub oneBits a2).bits v).bits * value v = 0 ∨
      pow2 (-126) ≤ |value (mul (sub oneBits a2).bits v).bits * value v|)
    (hf_pv2 : |value (mul (sub oneBits a2).bits v).bits * value v| <
      magnitudeRat maxFinite + pow2 103)
    (hn_qv : value a2 + value (mul (mul (sub oneBits a2).bits v).bits v).bits = 0 ∨
      pow2 (-126) ≤ |value a2 + value (mul (mul (sub oneBits a2).bits v).bits v).bits|)
    (hf_qv : |value a2 + value (mul (mul (sub oneBits a2).bits v).bits v).bits| <
      magnitudeRat maxFinite + pow2 103)
    (hqv_nz : isZero (add a2 (mul (mul (sub oneBits a2).bits v).bits v).bits).bits = false)
    (hqv_sign : sign (add a2 (mul (mul (sub oneBits a2).bits v).bits v).bits).bits = false) :
    Fl u24 ((value (sub oneBits a2).bits : ℝ) * (value v : ℝ))
      ((value (mul (sub oneBits a2).bits v).bits : Rat) : ℝ) ∧
    Fl u24 ((value (mul (sub oneBits a2).bits v).bits : ℝ) * (value v : ℝ))
      ((value (mul (mul (sub oneBits a2).bits v).bits v).bits : Rat) : ℝ) ∧
    Fl u24 ((value a2 : ℝ) + (value (mul (mul (sub oneBits a2).bits v).bits v).bits : ℝ))
      ((value (add a2 (mul (mul (sub oneBits a2).bits v).bits v).bits).bits : Rat) : ℝ) ∧
    Fl u24 (Real.sqrt ((value (add a2 (mul (mul (sub oneBits a2).bits v).bits v).bits).bits : Rat) : ℝ))
      ((value (sqrt (add a2 (mul (mul (sub oneBits a2).bits v).bits v).bits).bits).bits : Rat) : ℝ) := by
  have hpv1 := mul_Fl (sub oneBits a2).bits v hwExp hv hn_pv1 hf_pv1
  have hpv2 := mul_Fl (mul (sub oneBits a2).bits v).bits v hpv1.1 hv hn_pv2 hf_pv2
  have hqv := add_Fl a2 (mul (mul (sub oneBits a2).bits v).bits v).bits ha2 hpv2.1 hn_qv hf_qv
  have hs := sqrt_Fl (add a2 (mul (mul (sub oneBits a2).bits v).bits v).bits).bits
    hqv.1 hqv_sign hqv_nz
  exact ⟨hpv1.2, hpv2.2, hqv.2, by simpa using hs.2⟩

end MtlxSpec.LobeError
