import MtlxSpec.VerifiedSinCos
import MtlxSpec.VerifiedReduction

/-!
# Bit-level Payne-Hanek reduction

`reduceMagnitude` is specified with exact rationals and floors. The native
implementation (`reduce()` in lightrt `verified_math.c`) instead forms the
integer product `mantissa * twoOverPi256` and reads bits out of it:

* `up`       = bit `D-1` (rounds the phase to the nearest integer),
* quadrant   = `(bits D, D+1) + up` mod 4,
* fraction   = the 64 bits below bit `D`, negated (two's complement) when `up`,

where `D = 406 - exponent`. This file defines that bit schedule on `Nat` and
proves it denotes exactly the quadrant and fixed-point phase of
`reduceMagnitude` for every normal binary32 magnitude.
-/
namespace MtlxSpec.VerifiedTrig
open Binary32

/-- Bit schedule of the native reduction for a normal magnitude with
significand `mant` (hidden bit included) and biased exponent `e`. -/
def reduceBitsQuadrant (mant e : Nat) : Nat :=
  let P := mant * twoOverPi256
  let D := 406 - e
  (P / 2^D % 4 + P / 2^(D-1) % 2) % 4

def reduceBitsFixed (mant e : Nat) : Int :=
  let P := mant * twoOverPi256
  let D := 406 - e
  let frac : Nat := P / 2^(D-64) % 2^64
  if P / 2^(D-1) % 2 = 1 then (frac : Int) - 2^64 else (frac : Int)

private theorem floor_nat_div_pow (r k : Nat) :
    ⌊(r : Rat) / (2:Rat)^k⌋ = ((r / 2^k : Nat) : Int) := by
  have h := Rat.floor_intCast_div_natCast (r : Int) (2^k)
  push_cast at h
  rw [h]; norm_cast

/-- Generic fixed-point phase rounding: for `phase = P / 2^D` with `D ≥ 64`,
the nearest integer and the 64-bit signed remainder are bit extractions. -/
theorem phase_bits (P D : Nat) (hD : 64 ≤ D) :
    ⌊(P : Rat) / (2:Rat)^D + 1/2⌋ = ((P / 2^D + P / 2^(D-1) % 2 : Nat) : Int) ∧
    ⌊((P : Rat) / (2:Rat)^D - (((P / 2^D + P / 2^(D-1) % 2 : Nat) : Int) : Rat)) * (2:Rat)^64⌋ =
      (if P / 2^(D-1) % 2 = 1 then ((P / 2^(D-64) % 2^64 : Nat) : Int) - 2^64
       else ((P / 2^(D-64) % 2^64 : Nat) : Int)) := by
  have hpowD : (2:Nat)^D = 2^(D-1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have hpowD' : (2:Nat)^D = 2^(D-64) * 2^64 := by
    rw [← pow_add]; congr 1; omega
  set q := P / 2^D
  set r := P % 2^D
  have hP : P = 2^D * q + r := (Nat.div_add_mod P (2^D)).symm
  have hr : r < 2^D := Nat.mod_lt _ (by positivity)
  have hup : P / 2^(D-1) % 2 = r / 2^(D-1) := by
    rw [show r = P % (2^(D-1) * 2) by rw [← hpowD], Nat.mod_mul_right_div_self]
  have hfrac : P / 2^(D-64) % 2^64 = r / 2^(D-64) := by
    rw [show r = P % (2^(D-64) * 2^64) by rw [← hpowD'], Nat.mod_mul_right_div_self]
  rw [hup, hfrac]
  have hN : (0:Rat) < (2:Rat)^(D-1) := by positivity
  have hDR : (2:Rat)^D = (2:Rat)^(D-1) * 2 := by exact_mod_cast hpowD
  have hDR' : (2:Rat)^D = (2:Rat)^(D-64) * (2:Rat)^64 := by exact_mod_cast hpowD'
  have hrR : (r:Rat) < (2:Rat)^D := by exact_mod_cast hr
  have hphase : (P:Rat)/(2:Rat)^D = (q:Rat) + (r:Rat)/(2:Rat)^D := by
    rw [hP]; push_cast; field_simp
  have hu2 : r / 2^(D-1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpowD]; exact hr
  rcases (show r / 2^(D-1) = 0 ∨ r / 2^(D-1) = 1 by omega) with hu | hu
  · have hlt : r < 2^(D-1) := by
      rcases Nat.lt_or_ge r (2^(D-1)) with h | h
      · exact h
      · exact absurd hu (by rw [Nat.div_eq_zero_iff_lt (by positivity)]; omega)
    have hltR : (r:Rat) < (2:Rat)^(D-1) := by exact_mod_cast hlt
    simp only [hu, add_zero, Nat.zero_ne_one, ↓reduceIte]
    constructor
    · rw [hphase, Int.floor_eq_iff]
      have h0 : (0:Rat) ≤ (r:Rat)/(2:Rat)^D := by positivity
      have h1 : (r:Rat)/(2:Rat)^D < 1/2 := by
        rw [div_lt_iff₀ (by positivity), hDR]; linarith
      push_cast; constructor <;> linarith
    · rw [hphase]
      have : ((q:Rat) + (r:Rat)/(2:Rat)^D - ((q:Int):Rat)) * (2:Rat)^64 =
          (r:Rat)/(2:Rat)^(D-64) := by
        rw [hDR']; push_cast; field_simp; ring
      rw [this, floor_nat_div_pow]
  · have hge : 2^(D-1) ≤ r := by
      by_contra h
      have : r / 2^(D-1) = 0 := (Nat.div_eq_zero_iff_lt (by positivity)).mpr (by omega)
      omega
    have hgeR : (2:Rat)^(D-1) ≤ (r:Rat) := by exact_mod_cast hge
    simp only [hu, ↓reduceIte]
    constructor
    · rw [hphase, Int.floor_eq_iff]
      have h0 : (1/2:Rat) ≤ (r:Rat)/(2:Rat)^D := by
        rw [le_div_iff₀ (by positivity), hDR]; linarith
      have h1 : (r:Rat)/(2:Rat)^D < 1 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      push_cast; constructor <;> linarith
    · rw [hphase]
      have : ((q:Rat) + (r:Rat)/(2:Rat)^D - (((q + 1 : Nat) : Int):Rat)) * (2:Rat)^64 =
          (r:Rat)/(2:Rat)^(D-64) + ((-(2:Int)^64 : Int) : Rat) := by
        rw [hDR']; push_cast; field_simp; ring
      rw [this, Int.floor_add_intCast, floor_nat_div_pow]
      ring

/-- For every normal binary32 magnitude, the native bit schedule computes the
quadrant and fixed-point phase of the rational specification `reduceMagnitude`. -/
theorem reduceMagnitude_bits (m : Nat) (he1 : 1 ≤ m / 8388608) (he : m / 8388608 ≤ 254) :
    let e := m / 8388608
    let mant := 8388608 + m % 8388608
    (reduceMagnitude (magnitudeRat m)).quadrant = reduceBitsQuadrant mant e ∧
    (reduceMagnitude (magnitudeRat m)).fixedPhase = reduceBitsFixed mant e := by
  intro e mant
  have hD : 64 ≤ 406 - e := by omega
  have hphase : magnitudeRat m * (twoOverPi256 : Rat) / (2:Rat)^256 =
      ((mant * twoOverPi256 : Nat) : Rat) / (2:Rat)^(406 - e) := by
    have hne : e ≠ 0 := by omega
    simp only [magnitudeRat, pow2, show m / 8388608 = e from rfl, hne, ↓reduceIte]
    have hz : (2:Rat)^((e:Int) - 150) * (2:Rat)^(406 - e) = (2:Rat)^256 := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; push_cast [show e ≤ 406 by omega]; ring
    change ((mant:Nat):Rat) * (2:Rat)^((e:Int)-150) * (twoOverPi256:Rat) / (2:Rat)^256 = _
    rw [Nat.cast_mul, div_eq_div_iff (by positivity) (by positivity), ← hz]
    ring
  obtain ⟨hk, hf⟩ := phase_bits (mant * twoOverPi256) (406 - e) hD
  have hk' : ⌊magnitudeRat m * (twoOverPi256 : Rat) / (2:Rat)^256 + 1/2⌋ =
      (((mant * twoOverPi256) / 2^(406-e) + (mant * twoOverPi256) / 2^(406-e-1) % 2 : Nat) : Int) := by
    rw [hphase]; exact hk
  constructor
  · simp only [reduceMagnitude, reduceBitsQuadrant]
    rw [hk', Int.toNat_natCast]
    omega
  · simp only [reduceMagnitude, reduceBitsFixed]
    rw [hk', hphase]
    exact hf

end MtlxSpec.VerifiedTrig
