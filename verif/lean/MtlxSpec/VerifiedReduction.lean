import MtlxSpec.VerifiedSinCos
import Mathlib.Tactic

namespace MtlxSpec.VerifiedTrig
open Real
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2048

def approximatePhase (a : Rat) : Rat := a*(twoOverPi256:Rat)/(2:Rat)^256
def phaseInteger (a : Rat) : Int := ⌊approximatePhase a+1/2⌋
def phaseFixed (a : Rat) : Int := ⌊(approximatePhase a-(phaseInteger a:Rat))*(2:Rat)^64⌋
def phaseFraction (a : Rat) : Rat := (phaseFixed a:Rat)/(2:Rat)^64

theorem phaseInteger_bounds (a : Rat) :
    -1/2 ≤ approximatePhase a-(phaseInteger a:Rat) ∧
      approximatePhase a-(phaseInteger a:Rat) < 1/2 := by
  have hl := Int.floor_le (approximatePhase a+1/2)
  have hu := Int.lt_floor_add_one (approximatePhase a+1/2)
  unfold phaseInteger
  constructor <;> linarith

theorem phaseFraction_error (a : Rat) :
    0 ≤ (approximatePhase a-(phaseInteger a:Rat))-phaseFraction a ∧
      (approximatePhase a-(phaseInteger a:Rat))-phaseFraction a < 1/(2:Rat)^64 := by
  have hl : (phaseFixed a:Rat) ≤ (approximatePhase a-(phaseInteger a:Rat))*(2:Rat)^64 :=
    Int.floor_le _
  have hu : (approximatePhase a-(phaseInteger a:Rat))*(2:Rat)^64 < (phaseFixed a:Rat)+1 :=
    Int.lt_floor_add_one _
  unfold phaseFraction
  norm_num at hl hu ⊢
  constructor <;> linarith

theorem phaseFixed_bounds (a : Rat) : -(2^63:Int) ≤ phaseFixed a ∧ phaseFixed a < (2^63:Int) := by
  have hb := phaseInteger_bounds a
  have hlow : -(2^63:Rat) ≤ (approximatePhase a-(phaseInteger a:Rat))*(2:Rat)^64 := by
    norm_num at hb ⊢
    linarith
  have hhigh : (approximatePhase a-(phaseInteger a:Rat))*(2:Rat)^64 < (2^63:Rat) := by
    norm_num at hb ⊢
    linarith
  have hl := Int.floor_mono hlow
  have hu := (Int.floor_le ((approximatePhase a-(phaseInteger a:Rat))*(2:Rat)^64)).trans_lt hhigh
  constructor
  · have hl' : ⌊-(2^63:Rat)⌋ ≤ phaseFixed a := hl
    norm_num at hl' ⊢
    exact hl'
  · change ((phaseFixed a:Int):Rat) < (2^63:Rat) at hu
    exact_mod_cast hu

theorem phaseFraction_abs (a : Rat) : |phaseFraction a| ≤ 1/2 := by
  obtain ⟨hl,hu⟩ := phaseFixed_bounds a
  have hl' : -(2^63:Rat) ≤ (phaseFixed a:Rat) := by exact_mod_cast hl
  have hu' : (phaseFixed a:Rat) < (2^63:Rat) := by exact_mod_cast hu
  unfold phaseFraction
  rw [abs_le]
  norm_num at hl' hu' ⊢
  constructor <;> linarith

theorem phaseInteger_nonneg (a : Rat) (ha : 0 ≤ a) : 0 ≤ phaseInteger a := by
  apply Int.floor_nonneg.mpr
  unfold approximatePhase
  positivity

/-- The exact fixed-point coefficient incurs less than 2^-128 phase error even
at the largest possible finite binary32 magnitude. -/
theorem approximatePhase_error (a : ℝ) (ha : 0 ≤ a) (hmax : a ≤ (2:ℝ)^128) :
    |a*((twoOverPi256:ℝ)/2^256)-a*(2/π)| ≤ (2:ℝ)^(-128:Int) := by
  obtain ⟨hl,hu⟩ := twoOverPi256_bounds
  have hg : (((twoOverPi256+1:Nat):ℝ)/2^256)-((twoOverPi256:ℝ)/2^256)=(2:ℝ)^(-256:Int) := by
    push_cast
    norm_num
    ring
  have he : |((twoOverPi256:ℝ)/2^256)-(2/π)| ≤ (2:ℝ)^(-256:Int) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  rw [show a*((twoOverPi256:ℝ)/2^256)-a*(2/π)=
    a*(((twoOverPi256:ℝ)/2^256)-(2/π)) by ring,abs_mul,abs_of_nonneg ha]
  calc a*|((twoOverPi256:ℝ)/2^256)-(2/π)| ≤ a*(2:ℝ)^(-256:Int) :=
         mul_le_mul_of_nonneg_left he ha
       _ ≤ (2:ℝ)^128*(2:ℝ)^(-256:Int) := mul_le_mul_of_nonneg_right hmax (by positivity)
       _ = (2:ℝ)^(-128:Int) := by norm_num

theorem halfPiBits_value : Binary32.value halfPiBits=13176795/8388608 := by
  norm_num [halfPiBits,Binary32.value,Binary32.toRat,Binary32.exponent,Binary32.magnitude,
    Binary32.sign,Binary32.magnitudeRat,Binary32.pow2]

theorem halfPiBits_finite : Binary32.exponent halfPiBits < 255 := by
  norm_num [halfPiBits,Binary32.exponent,Binary32.magnitude]

theorem halfPiBits_error : |(Binary32.value halfPiBits:ℝ)-π/2| ≤ (2:ℝ)^(-24:Int) := by
  rw [halfPiBits_value]
  obtain ⟨hl,hu⟩ := halfPi256_bounds
  norm_num [halfPi256] at hl hu ⊢
  rw [abs_le]
  constructor <;> linarith


def reducedFractionBits (a : Rat) : UInt32 := (Binary32.roundRat (phaseFraction a)).bits

theorem reduceMagnitude_remainder (a : Rat) :
    (reduceMagnitude a).remainder=(Binary32.mul (reducedFractionBits a) halfPiBits).bits := rfl

theorem reduceMagnitude_quadrant (a : Rat) : (reduceMagnitude a).quadrant=(phaseInteger a).toNat%4 := rfl

theorem reducedFraction_properties (a : Rat) :
    Binary32.exponent (reducedFractionBits a) < 255 ∧
      |Binary32.value (reducedFractionBits a)| ≤ 1/2+Binary32.pow2 (-24) ∧
      |Binary32.value (reducedFractionBits a)-phaseFraction a| ≤ Binary32.pow2 (-24) := by
  have hf := phaseFraction_abs a
  have hs : |phaseFraction a| < 2 := by linarith
  have he := Binary32.roundRat_small_error (phaseFraction a) hs
  change |Binary32.value (reducedFractionBits a)-phaseFraction a| ≤ Binary32.pow2 (-24) at he
  have hab := abs_sub_abs_le_abs_sub (Binary32.value (reducedFractionBits a)) (phaseFraction a)
  exact ⟨Binary32.roundRat_finite_of_small _ hs,by linarith,he⟩

theorem reduction_product_small (a : Rat) :
    |Binary32.value (reducedFractionBits a)*Binary32.value halfPiBits| < 2 := by
  obtain ⟨_,hf,_⟩ := reducedFraction_properties a
  have hp : |Binary32.value halfPiBits| ≤ 63/40 := by rw [halfPiBits_value]; norm_num
  have hb := mul_le_mul hf hp (abs_nonneg (Binary32.value halfPiBits))
    (by norm_num [Binary32.pow2] : (0:Rat) ≤ 1/2+Binary32.pow2 (-24))
  rw [← abs_mul] at hb
  exact hb.trans_lt (by norm_num [Binary32.pow2])

theorem reduceMagnitude_radius (a : Rat) :
    Binary32.exponent (reduceMagnitude a).remainder < 255 ∧
      |Binary32.value (reduceMagnitude a).remainder| ≤ 4/5 := by
  obtain ⟨hf,hfa,_⟩ := reducedFraction_properties a
  have hs := reduction_product_small a
  have hme := Binary32.mul_small_error (reducedFractionBits a) halfPiBits hf halfPiBits_finite hs
  have hmf := Binary32.mul_small_finite (reducedFractionBits a) halfPiBits hf halfPiBits_finite hs
  have hp : |Binary32.value halfPiBits| ≤ 63/40 := by rw [halfPiBits_value]; norm_num
  have hb := mul_le_mul hfa hp (abs_nonneg (Binary32.value halfPiBits))
    (by norm_num [Binary32.pow2] : (0:Rat) ≤ 1/2+Binary32.pow2 (-24))
  rw [← abs_mul] at hb
  have h := abs_sub_abs_le_abs_sub
    (Binary32.value (Binary32.mul (reducedFractionBits a) halfPiBits).bits)
    (Binary32.value (reducedFractionBits a)*Binary32.value halfPiBits)
  have hbound : (1/2+Binary32.pow2 (-24))*(63/40)+Binary32.pow2 (-24) ≤ (4/5:Rat) := by
    norm_num [Binary32.pow2]
  rw [reduceMagnitude_remainder]
  exact ⟨hmf,by linarith⟩

/-- Complete reduction error: fixed-point coefficient, 64-bit fractional phase,
float conversion, rounded pi/2 and the final multiplication are all included. -/
theorem reduceMagnitude_error (a : Rat) (ha : 0 ≤ a) (hmax : (a:ℝ) ≤ (2:ℝ)^128) :
    |(Binary32.value (reduceMagnitude a).remainder:ℝ)-((a:ℝ)-(phaseInteger a:ℝ)*(π/2))| ≤
      4*(2:ℝ)^(-24:Int) := by
  have hpc : (approximatePhase a:ℝ)=(a:ℝ)*((twoOverPi256:ℝ)/2^256) := by
    unfold approximatePhase
    push_cast
    ring
  have hphase := approximatePhase_error (a:ℝ) (by exact_mod_cast ha) hmax
  rw [← hpc] at hphase
  have hquant : |(phaseFraction a:ℝ)-((approximatePhase a:ℝ)-(phaseInteger a:ℝ))| ≤ (2:ℝ)^(-64:Int) := by
    have hq := phaseFraction_error a
    have he : |phaseFraction a-(approximatePhase a-(phaseInteger a:Rat))| ≤ 1/(2:Rat)^64 := by
      rw [abs_sub_comm,abs_of_nonneg hq.1]
      exact hq.2.le
    norm_num at he ⊢
    have hc := (Rat.cast_le (K := ℝ)).2 he
    norm_num [Rat.cast_abs, Rat.cast_sub] at hc
    exact hc

  have htotal : |(phaseFraction a:ℝ)-((a:ℝ)*(2/π)-(phaseInteger a:ℝ))| ≤
      (2:ℝ)^(-64:Int)+(2:ℝ)^(-128:Int) := by
    calc _ = |((phaseFraction a:ℝ)-((approximatePhase a:ℝ)-(phaseInteger a:ℝ)))+
          ((approximatePhase a:ℝ)-(a:ℝ)*(2/π))| := by congr 1; ring
         _ ≤ _ := (abs_add_le _ _).trans (add_le_add hquant hphase)
  obtain ⟨hf,hfa,hfe⟩ := reducedFraction_properties a
  have hs := reduction_product_small a
  have hme := Binary32.mul_small_error (reducedFractionBits a) halfPiBits hf halfPiBits_finite hs
  have hfr : |(Binary32.value (reducedFractionBits a):ℝ)-(phaseFraction a:ℝ)| ≤ (2:ℝ)^(-24:Int) := by
    norm_num [Binary32.pow2] at hfe ⊢
    have hc := (Rat.cast_le (K := ℝ)).2 hfe
    norm_num [Rat.cast_abs, Rat.cast_sub] at hc
    exact hc
  have hmr : |(Binary32.value (reduceMagnitude a).remainder:ℝ)-
      (Binary32.value (reducedFractionBits a):ℝ)*(Binary32.value halfPiBits:ℝ)| ≤ (2:ℝ)^(-24:Int) := by
    rw [reduceMagnitude_remainder]
    norm_num [Binary32.pow2] at hme ⊢
    have hc := (Rat.cast_le (K := ℝ)).2 hme
    norm_num [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul] at hc
    exact hc
  have hfrac : |(phaseFraction a:ℝ)| ≤ 1/2 := by
    have hc := (Rat.cast_le (K := ℝ)).2 (phaseFraction_abs a)
    norm_num [Rat.cast_abs] at hc
    exact hc
  have hp : |(Binary32.value halfPiBits:ℝ)| ≤ 63/40 := by rw [halfPiBits_value]; norm_num
  have hpi : |π/2| ≤ 63/40 := by
    rw [abs_of_pos (div_pos pi_pos (by norm_num))]
    linarith [pi_lt_d2]
  have h1 := mul_le_mul hfr hp (abs_nonneg (Binary32.value halfPiBits:ℝ)) (by positivity : (0:ℝ) ≤ (2:ℝ)^(-24:Int))
  have h2 := mul_le_mul hfrac halfPiBits_error (abs_nonneg ((Binary32.value halfPiBits:ℝ)-π/2)) (by norm_num : (0:ℝ) ≤ 1/2)
  have h3 := mul_le_mul htotal hpi (abs_nonneg (π/2)) (by positivity : (0:ℝ) ≤ (2:ℝ)^(-64:Int)+(2:ℝ)^(-128:Int))
  have hid : (a:ℝ)-(phaseInteger a:ℝ)*(π/2)=((a:ℝ)*(2/π)-(phaseInteger a:ℝ))*(π/2) := by
    have hπ := pi_ne_zero
    field_simp
  rw [hid]
  have hsplit : (Binary32.value (reduceMagnitude a).remainder:ℝ)-
      ((a:ℝ)*(2/π)-(phaseInteger a:ℝ))*(π/2) =
      ((Binary32.value (reduceMagnitude a).remainder:ℝ)-(Binary32.value (reducedFractionBits a):ℝ)*(Binary32.value halfPiBits:ℝ))+
      ((Binary32.value (reducedFractionBits a):ℝ)-(phaseFraction a:ℝ))*(Binary32.value halfPiBits:ℝ)+
      (phaseFraction a:ℝ)*((Binary32.value halfPiBits:ℝ)-π/2)+
      ((phaseFraction a:ℝ)-((a:ℝ)*(2/π)-(phaseInteger a:ℝ)))*(π/2) := by ring
  rw [hsplit]
  have hadd1 := abs_add_le
    ((Binary32.value (reduceMagnitude a).remainder:ℝ)-(Binary32.value (reducedFractionBits a):ℝ)*(Binary32.value halfPiBits:ℝ))
    (((Binary32.value (reducedFractionBits a):ℝ)-(phaseFraction a:ℝ))*(Binary32.value halfPiBits:ℝ))
  have hadd2 := abs_add_le
    (((Binary32.value (reduceMagnitude a).remainder:ℝ)-(Binary32.value (reducedFractionBits a):ℝ)*(Binary32.value halfPiBits:ℝ))+
      ((Binary32.value (reducedFractionBits a):ℝ)-(phaseFraction a:ℝ))*(Binary32.value halfPiBits:ℝ))
    ((phaseFraction a:ℝ)*((Binary32.value halfPiBits:ℝ)-π/2))
  have hadd3 := abs_add_le
    (((Binary32.value (reduceMagnitude a).remainder:ℝ)-(Binary32.value (reducedFractionBits a):ℝ)*(Binary32.value halfPiBits:ℝ))+
      ((Binary32.value (reducedFractionBits a):ℝ)-(phaseFraction a:ℝ))*(Binary32.value halfPiBits:ℝ)+
      (phaseFraction a:ℝ)*((Binary32.value halfPiBits:ℝ)-π/2))
    (((phaseFraction a:ℝ)-((a:ℝ)*(2/π)-(phaseInteger a:ℝ)))*(π/2))
  simp only [abs_mul] at hadd1 hadd2 hadd3
  norm_num at h1 h2 h3 hmr ⊢
  linarith

end MtlxSpec.VerifiedTrig
