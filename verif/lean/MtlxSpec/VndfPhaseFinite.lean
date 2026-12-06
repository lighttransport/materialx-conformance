import MtlxSpec.VndfRadialError

/-! Rounded native two-pi phase and verified trigonometric transfer.
SPEC: MaterialX.PBRSpec.md L319-350
The sin/cos theorem concerns the verified backend, not arbitrary libm calls.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def nativeTwoPiBits : Bits := 0x40c90fdb

theorem nativeTwoPi_value : value nativeTwoPiBits=13176795/2097152 := by
  norm_num [nativeTwoPiBits,value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

theorem nativeTwoPi_finite : exponent nativeTwoPiBits<255 := by norm_num [nativeTwoPiBits,exponent,magnitude]

theorem nativeTwoPi_error : |(value nativeTwoPiBits:ℝ)-2*π|≤1/4194304 := by
  rw [nativeTwoPi_value]
  push_cast
  apply abs_le.mpr
  constructor <;> linarith [pi_gt_d20,pi_lt_d20]

def capPhaseF32 (u : Bits) : Bits := (mul nativeTwoPiBits u).bits

theorem capPhaseF32_grid (index : Nat) (_hi : index<16777216) :
    exponent (capPhaseF32 (uniform24Bits index))<255 ∧
    0≤value (capPhaseF32 (uniform24Bits index)) ∧ value (capPhaseF32 (uniform24Bits index))≤7 ∧
    |(value (capPhaseF32 (uniform24Bits index)):ℝ)-2*π*(value (uniform24Bits index):ℝ)|≤3/4194304 := by
  have hu := uniform24Bits_range index
  have hf := (uniform24Bits_spec index).1
  have htwo : 0≤value nativeTwoPiBits ∧ value nativeTwoPiBits≤7 := by rw [nativeTwoPi_value];norm_num
  have hprod : |value nativeTwoPiBits*value (uniform24Bits index)|≤7 := by
    rw [abs_of_nonneg (mul_nonneg htwo.1 hu.1)]
    nlinarith [htwo.1,htwo.2,hu.1,hu.2]
  have he := mul_small_error nativeTwoPiBits (uniform24Bits index) 7 nativeTwoPi_finite hf
    (by norm_num) (by norm_num) hprod
  have hv0 : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
  have hv7 : value (0x40e00000:Bits)=7 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
  have hq : exponent (capPhaseF32 (uniform24Bits index))<255 ∧
      0≤value (capPhaseF32 (uniform24Bits index)) ∧ value (capPhaseF32 (uniform24Bits index))≤7 := by
    unfold capPhaseF32
    rw [mul_of_finite _ _ nativeTwoPi_finite hf]
    have h := roundRat_between (value nativeTwoPiBits*value (uniform24Bits index))
      (sign nativeTwoPiBits != sign (uniform24Bits index)) 0 0x40e00000
      (by norm_num [exponent,magnitude]) (by norm_num [exponent,magnitude])
      (by rw [hv0];exact mul_nonneg htwo.1 hu.1)
      (by rw [hv7];exact (le_abs_self _).trans hprod)
    simpa only [hv0,hv7] using h
  have her : |(value (capPhaseF32 (uniform24Bits index)):ℝ)-
      (value nativeTwoPiBits:ℝ)*(value (uniform24Bits index):ℝ)|≤8/16777216 := by
    have h : |value (capPhaseF32 (uniform24Bits index))-value nativeTwoPiBits*value (uniform24Bits index)|≤(8:Rat)/16777216 := he.2.trans (by norm_num)
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hr
  have hu0 : (0:ℝ)≤(value (uniform24Bits index):ℝ) := by exact_mod_cast hu.1
  have hu1 : (value (uniform24Bits index):ℝ)≤1 := by exact_mod_cast hu.2.le
  have hc : |(value nativeTwoPiBits:ℝ)*(value (uniform24Bits index):ℝ)-2*π*(value (uniform24Bits index):ℝ)|≤1/4194304 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hu0]
    have h := mul_le_mul nativeTwoPi_error hu1 hu0 (by norm_num : (0:ℝ)≤1/4194304)
    simpa using h
  refine ⟨hq.1,hq.2.1,hq.2.2,?_⟩
  have h := abs_sub_le (value (capPhaseF32 (uniform24Bits index)):ℝ)
    ((value nativeTwoPiBits:ℝ)*(value (uniform24Bits index):ℝ)) (2*π*(value (uniform24Bits index):ℝ))
  linarith

theorem capPhase_verified_trig (index : Nat) (hi : index<16777216) :
    exponent (VerifiedTrig.sincos (capPhaseF32 (uniform24Bits index))).sinBits<255 ∧
    exponent (VerifiedTrig.sincos (capPhaseF32 (uniform24Bits index))).cosBits<255 ∧
    |(value (VerifiedTrig.sincos (capPhaseF32 (uniform24Bits index))).sinBits:ℝ)-
      sin (2*π*(value (uniform24Bits index):ℝ))|≤7/4194304 ∧
    |(value (VerifiedTrig.sincos (capPhaseF32 (uniform24Bits index))).cosBits:ℝ)-
      cos (2*π*(value (uniform24Bits index):ℝ))|≤7/4194304 := by
  have hp := capPhaseF32_grid index hi
  have hf := VerifiedTrig.sincos_finite _ hp.1
  have he := VerifiedTrig.sincos_finite_error _ hp.1
  rw [show (2:ℝ)^(-20:Int)=1/1048576 by norm_num] at he
  refine ⟨hf.1,hf.2,?_,?_⟩
  · have hl := (abs_sin_sub_sin_le (value (capPhaseF32 (uniform24Bits index)):ℝ) _).trans hp.2.2.2
    have ht := abs_sub_le (value (VerifiedTrig.sincos (capPhaseF32 (uniform24Bits index))).sinBits:ℝ)
      (sin (value (capPhaseF32 (uniform24Bits index)):ℝ)) (sin (2*π*(value (uniform24Bits index):ℝ)))
    linarith [he.1]
  · have hl := (abs_cos_sub_cos_le (value (capPhaseF32 (uniform24Bits index)):ℝ) _).trans hp.2.2.2
    have ht := abs_sub_le (value (VerifiedTrig.sincos (capPhaseF32 (uniform24Bits index))).cosBits:ℝ)
      (cos (value (capPhaseF32 (uniform24Bits index)):ℝ)) (cos (2*π*(value (uniform24Bits index):ℝ)))
    linarith [he.2]
end MtlxSpec.Certified
