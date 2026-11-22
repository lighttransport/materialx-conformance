import MtlxSpec.Binary32Error
import MtlxSpec.Binary32Projection

/-
# Binary32 value granularity

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

A finite binary32 value of magnitude at least 1/4 has ulp at least 2^-26 (proved by bounding the
encoded exponent from the magnitude).  Hence two distinct such values differ by at least 2^-26,
and therefore by more than 2^-126.  This discharges the normal-range side condition of
`sub_Fl` for the rp numerator `ĉ − ηt̂` in a symbolic `fres_F` instantiation: even though the
*exact* `c − ηt` cancels near `c = 2/sqrt(13)`, the rounded binary32 difference is either zero or
at least 2^-26, so no domain split around the cancellation point is needed.
-/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace MtlxSpec.Binary32

lemma pow2_mono {e1 e2 : Int} (h : e1 ≤ e2) : pow2 e1 ≤ pow2 e2 := by
  unfold pow2
  exact zpow_le_zpow_right₀ (by norm_num : (1 : Rat) ≤ 2) h

/-- The ulp of a finite magnitude at least 1/4 is at least 2^-26. -/
theorem ulp_ge_of_magnitude_ge_quarter {m : Nat} (hm : (1 / 4 : Rat) ≤ magnitudeRat m) :
    pow2 (-26) ≤ ulp m := by
  unfold ulp magnitudeRat at *
  dsimp only at *
  split_ifs at hm ⊢ with he
  · exfalso
    have hfNat : m % 8388608 < 8388608 := Nat.mod_lt _ (by norm_num)
    have hfR : ((m % 8388608 : Nat) : Rat) < (8388608 : Rat) := by exact_mod_cast hfNat
    have hp : (0 : Rat) < pow2 (-149) := by norm_num [pow2]
    have hlt1 : ((m % 8388608 : Nat) : Rat) * pow2 (-149) < 8388608 * pow2 (-149) :=
      mul_lt_mul_of_pos_right hfR hp
    have hpow : (8388608 : Rat) * pow2 (-149) = pow2 (-126) := by norm_num [pow2]
    have hsmall : pow2 (-126) ≤ (1 / 4 : Rat) := by norm_num [pow2]
    rw [hpow] at hlt1
    linarith
  · have hepos : 0 < m / 8388608 := by omega
    have hfNat : m % 8388608 < 8388608 := Nat.mod_lt _ (by norm_num)
    have hfR : ((m % 8388608 : Nat) : Rat) < (8388608 : Rat) := by exact_mod_cast hfNat
    have hcoef : ((8388608 + m % 8388608 : Nat) : Rat) < (16777216 : Rat) := by
      norm_num
      linarith
    have hp : (0 : Rat) < pow2 (((m / 8388608 : Nat) : Int) - 150) := by
      unfold pow2; positivity
    have hupper : magnitudeRat m < pow2 (((m / 8388608 : Nat) : Int) - 126) := by
      rw [show magnitudeRat m = ((8388608 + m % 8388608 : Nat) : Rat) *
          pow2 (((m / 8388608 : Nat) : Int) - 150) by simp [magnitudeRat, he]]
      calc ((8388608 + m % 8388608 : Nat) : Rat) * pow2 (((m / 8388608 : Nat) : Int) - 150)
          < 16777216 * pow2 (((m / 8388608 : Nat) : Int) - 150) :=
            mul_lt_mul_of_pos_right hcoef hp
        _ = pow2 (((m / 8388608 : Nat) : Int) - 126) := by
          unfold pow2
          rw [show (16777216 : Rat) = 2 ^ (24 : Int) by norm_num]
          rw [← zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
          congr 1
          omega
    have he125 : 125 ≤ m / 8388608 := by
      by_contra hlt
      have he124 : (m / 8388608 : Nat) ≤ 124 := by omega
      have hle : (((m / 8388608 : Nat) : Int) - 126) ≤ -2 := by omega
      have hsmall : pow2 (((m / 8388608 : Nat) : Int) - 126) ≤ (1 / 4 : Rat) := by
        have hh := pow2_mono hle
        norm_num [pow2] at hh ⊢
        exact hh
      have hupper' : ((8388608 + m % 8388608 : Nat) : Rat) *
          pow2 (((m / 8388608 : Nat) : Int) - 150) <
          pow2 (((m / 8388608 : Nat) : Int) - 126) := by
        simpa [magnitudeRat, he] using hupper
      linarith
    have hle : (-26 : Int) ≤ ((m / 8388608 : Nat) : Int) - 150 := by omega
    exact pow2_mono hle

end MtlxSpec.Binary32

namespace MtlxSpec.Binary32

/-- Distinct finite binary32 values of magnitude at least 1/4 differ by at least 2^-26,
    hence are normal (2^-126 ≤ |difference|).  This discharges the `sub_Fl` side condition
    for the rp numerator without any cancellation-domain split. -/
theorem finite_value_diff_ge {x y : Bits}
    (hx : exponent x < 255) (hy : exponent y < 255)
    (hxlo : (1 / 4 : Rat) ≤ |value x|) (hylo : (1 / 4 : Rat) ≤ |value y|)
    (hne : value x ≠ value y) :
    pow2 (-126) ≤ |value x - value y| := by
  have hmagx : (1 / 4 : Rat) ≤ magnitudeRat (magnitude x) := by
    rw [← finite_abs_value x hx]
    norm_num
    exact hxlo
  have hmagy : (1 / 4 : Rat) ≤ magnitudeRat (magnitude y) := by
    rw [← finite_abs_value y hy]
    norm_num
    exact hylo
  have hux := ulp_ge_of_magnitude_ge_quarter hmagx
  have huy := ulp_ge_of_magnitude_ge_quarter hmagy
  have hpow : pow2 (-126) ≤ pow2 (-26) := by
    unfold pow2
    exact zpow_le_zpow_right₀ (by norm_num : (1 : Rat) ≤ 2) (by norm_num : (-126 : Int) ≤ -26)
  rw [finite_value_sign x hx, finite_value_sign y hy]
  cases hsx : sign x <;> cases hsy : sign y <;> simp only [hsx, hsy, Bool.false_eq_true,
    Bool.true_eq_false, neg_sub, ite_false, ite_true, sub_neg_eq_add, neg_neg]
  · -- both positive
    have hmxne : magnitude x ≠ magnitude y := by
      intro h
      apply hne
      simp [finite_value_sign x hx, finite_value_sign y hy, hsx, hsy, h]
    rcases lt_or_gt_of_ne hmxne with hlt | hgt
    · have hxy : magnitudeRat (magnitude x) < magnitudeRat (magnitude y) := magnitudeRat_strictMono hlt
      have hstep : magnitudeRat (magnitude x + 1) ≤ magnitudeRat (magnitude y) :=
        magnitudeRat_strictMono.monotone (by omega)
      rw [magnitudeRat_succ] at hstep
      have hle : magnitudeRat (magnitude x) + pow2 (-26) ≤ magnitudeRat (magnitude y) := by
        have hux' : pow2 (-26) ≤ (if magnitude x / 8388608 = 0 then pow2 (-149)
            else pow2 (((magnitude x / 8388608 : Nat) : Int) - 150)) := by
          simpa [ulp] using hux
        nlinarith [hstep, hux']
      rw [abs_of_nonpos (by linarith [hxy] : magnitudeRat (magnitude x) - magnitudeRat (magnitude y) ≤ 0)]
      nlinarith [hpow, hle]
    · have hyx : magnitudeRat (magnitude y) < magnitudeRat (magnitude x) := magnitudeRat_strictMono hgt
      have hstep : magnitudeRat (magnitude y + 1) ≤ magnitudeRat (magnitude x) :=
        magnitudeRat_strictMono.monotone (by omega)
      rw [magnitudeRat_succ] at hstep
      have hle : magnitudeRat (magnitude y) + pow2 (-26) ≤ magnitudeRat (magnitude x) := by
        have huy' : pow2 (-26) ≤ (if magnitude y / 8388608 = 0 then pow2 (-149)
            else pow2 (((magnitude y / 8388608 : Nat) : Int) - 150)) := by
          simpa [ulp] using huy
        nlinarith [hstep, huy']
      rw [abs_of_nonneg (by linarith [hyx] : (0 : Rat) ≤ magnitudeRat (magnitude x) - magnitudeRat (magnitude y))]
      nlinarith [hpow, hle]
  · -- opposite signs: sum of magnitudes
    rw [abs_of_nonneg (by have hx0 := magnitudeRat_nonneg (magnitude x); have hy0 := magnitudeRat_nonneg (magnitude y); linarith)]
    have hhalf : (1 / 2 : Rat) ≤ magnitudeRat (magnitude x) + magnitudeRat (magnitude y) := by linarith [hmagx, hmagy]
    have hsmall : pow2 (-126) ≤ (1 / 2 : Rat) := by norm_num [pow2]
    nlinarith [hhalf, hsmall]
  · -- opposite signs, other order
    rw [abs_of_nonpos (by have hx0 := magnitudeRat_nonneg (magnitude x); have hy0 := magnitudeRat_nonneg (magnitude y); linarith)]
    have hhalf : (1 / 2 : Rat) ≤ magnitudeRat (magnitude x) + magnitudeRat (magnitude y) := by linarith [hmagx, hmagy]
    have hsmall : pow2 (-126) ≤ (1 / 2 : Rat) := by norm_num [pow2]
    nlinarith [hhalf, hsmall]
  · -- both negative
    have hmxne : magnitude x ≠ magnitude y := by
      intro h
      apply hne
      simp [finite_value_sign x hx, finite_value_sign y hy, hsx, hsy, h]
    rcases lt_or_gt_of_ne hmxne with hlt | hgt
    · have hxy : magnitudeRat (magnitude x) < magnitudeRat (magnitude y) := magnitudeRat_strictMono hlt
      have hstep : magnitudeRat (magnitude x + 1) ≤ magnitudeRat (magnitude y) :=
        magnitudeRat_strictMono.monotone (by omega)
      rw [magnitudeRat_succ] at hstep
      have hle : magnitudeRat (magnitude x) + pow2 (-26) ≤ magnitudeRat (magnitude y) := by
        have hux' : pow2 (-26) ≤ (if magnitude x / 8388608 = 0 then pow2 (-149)
            else pow2 (((magnitude x / 8388608 : Nat) : Int) - 150)) := by
          simpa [ulp] using hux
        nlinarith [hstep, hux']
      rw [abs_of_nonneg (by linarith : (0 : Rat) ≤ -magnitudeRat (magnitude x) + magnitudeRat (magnitude y))]
      nlinarith
    · have hyx : magnitudeRat (magnitude y) < magnitudeRat (magnitude x) := magnitudeRat_strictMono hgt
      have hstep : magnitudeRat (magnitude y + 1) ≤ magnitudeRat (magnitude x) :=
        magnitudeRat_strictMono.monotone (by omega)
      rw [magnitudeRat_succ] at hstep
      have hle : magnitudeRat (magnitude y) + pow2 (-26) ≤ magnitudeRat (magnitude x) := by
        have huy' : pow2 (-26) ≤ (if magnitude y / 8388608 = 0 then pow2 (-149)
            else pow2 (((magnitude y / 8388608 : Nat) : Int) - 150)) := by
          simpa [ulp] using huy
        nlinarith [hstep, huy']
      rw [abs_of_nonpos (by linarith : -magnitudeRat (magnitude x) + magnitudeRat (magnitude y) ≤ 0)]
      nlinarith

end MtlxSpec.Binary32

namespace MtlxSpec.LobeError
open Binary32 Real

/-- Both exact-difference normal conditions of `sub_Fl` in the symbolic Fresnel chain.
    The rs margin is supplied by `fresnel_float_num_margin` (lifted through the product rounding);
    the rp condition follows from binary32 value granularity, so no cancellation-domain split is
    needed. -/
theorem fresnel_sub_conditions
    (etaB chB thB : Bits)
    (hch : exponent chB < 255)
    (heta_run : exponent (mul etaB thB).bits < 255)
    (hnum_margin : (1 / 4 : Rat) ≤ |value (mul etaB chB).bits - value thB|)
    (hcmargin : (1 / 4 : Rat) ≤ |value chB|)
    (hetmargin : (1 / 4 : Rat) ≤ |value (mul etaB thB).bits|) :
    (value (mul etaB chB).bits - value thB = 0 ∨
      pow2 (-126) ≤ |value (mul etaB chB).bits - value thB|) ∧
    (value chB - value (mul etaB thB).bits = 0 ∨
      pow2 (-126) ≤ |value chB - value (mul etaB thB).bits|) := by
  constructor
  · exact Or.inr ((by norm_num [pow2] : pow2 (-126) ≤ (1 / 4 : Rat)).trans hnum_margin)
  · by_cases hne : value chB = value (mul etaB thB).bits
    · exact Or.inl (sub_eq_zero.mpr hne)
    · exact Or.inr (finite_value_diff_ge hch heta_run hcmargin hetmargin hne)

end MtlxSpec.LobeError
