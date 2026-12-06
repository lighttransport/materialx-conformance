import MtlxSpec.VerifiedQuadrant

namespace MtlxSpec.VerifiedTrig
open Real Binary32
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem small_trig_error (x : ℝ) (hx : |x| ≤ 1/(2:ℝ)^12) :
    |x-sin x| ≤ (2:ℝ)^(-20:Int) ∧ |1-cos x| ≤ (2:ℝ)^(-20:Int) := by
  have hs := abs_sub_sin_le x
  have hp : |x|^3 ≤ (1/(2:ℝ)^12)^3 := by gcongr
  have hsq : x^2 ≤ (1/(2:ℝ)^12)^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hc := one_sub_sq_div_two_le_cos (x := x)
  have hc1 := cos_le_one x
  rw [abs_of_nonneg (sub_nonneg.mpr hc1)]
  norm_num at hp hsq ⊢
  constructor <;> linarith

/-- All finite binary32 inputs satisfy the advertised absolute error bound.
This proves the executable bit model. Native replay and strict compilation are
separate obligations; no C compiler correctness is assumed by this theorem. -/
theorem sincos_finite_error (x : UInt32) (hf : exponent x < 255) :
    |(value (sincos x).sinBits:ℝ)-sin (value x:ℝ)| ≤ (2:ℝ)^(-20:Int) ∧
      |(value (sincos x).cosBits:ℝ)-cos (value x:ℝ)| ≤ (2:ℝ)^(-20:Int) := by
  have hn : isNaN x=false := by simp [isNaN,show exponent x ≠ 255 by omega]
  have hi : isInf x=false := by simp [isInf,show exponent x ≠ 255 by omega]
  let a := magnitudeRat (magnitude x)
  obtain ⟨ha,hmax⟩ := finite_magnitude_value x hf
  change 0 ≤ a at ha
  have hvs : value x=if sign x then -a else a := by
    simp [value,toRat,show exponent x ≠ 255 by omega,a]
  have habs : |value x|=a := by rw [hvs]; cases sign x <;> simp [abs_of_nonneg ha]
  by_cases hsmall : a ≤ 1/(2:Rat)^12
  · have hxr : |(value x:ℝ)| ≤ 1/(2:ℝ)^12 := by
      have h := (Rat.cast_le (K := ℝ)).2 hsmall
      rw [← habs] at h
      norm_num [Rat.cast_abs] at h
      norm_num at ⊢
      exact h
    have ht := small_trig_error (value x:ℝ) hxr
    have hone : value (0x3f800000:UInt32)=1 := by
      norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
    simpa only [sincos,hn,hi,Bool.false_eq_true,if_false,show magnitudeRat (magnitude x)=a from rfl,
      hsmall,if_pos,hone,Rat.cast_one] using ht
  · let red := reduceMagnitude a
    let z := (Binary32.mul red.remainder red.remainder).bits
    let s := (Binary32.mul red.remainder (horner (roundedCoefficients sineCoefficients) z)).bits
    let c := horner (roundedCoefficients cosineCoefficients) z
    let out := reconstruct red.quadrant s c
    have ht := magnitude_path_error a ha hmax.le
    obtain ⟨hrf,hra⟩ := reduceMagnitude_radius a
    obtain ⟨hzf,hza,_⟩ := square_properties red.remainder hrf hra
    have hsf := (sine_machine_error red.remainder hrf hra).1
    have hcf := (cosine_horner_properties z hzf hza).1
    have houtf := (reconstruct_finite red.quadrant s c hsf hcf).1
    change |(value (sincos x).sinBits:ℝ)-sin (value x:ℝ)| ≤ _ ∧
      |(value (sincos x).cosBits:ℝ)-cos (value x:ℝ)| ≤ _
    simp only [sincos,hn,hi,Bool.false_eq_true,if_false,show magnitudeRat (magnitude x)=a from rfl,
      hsmall,if_neg]
    change |(value (if sign x then negate out.sinBits else out.sinBits):ℝ)-sin (value x:ℝ)| ≤ _ ∧
      |(value out.cosBits:ℝ)-cos (value x:ℝ)| ≤ _
    change |(value out.sinBits:ℝ)-sin (a:ℝ)| ≤ _ ∧ |(value out.cosBits:ℝ)-cos (a:ℝ)| ≤ _ at ht
    rw [hvs]
    cases hx : sign x
    · simpa only [hx,Bool.false_eq_true,if_false] using ht
    · simpa only [hx,if_true,value_negate out.sinBits houtf,Rat.cast_neg,sin_neg,cos_neg,
        neg_sub_neg,abs_sub_comm] using ht

end MtlxSpec.VerifiedTrig
