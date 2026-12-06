import MtlxSpec.VerifiedSinCosCorrect

/-! Correlated unit-circle bounds for the verified trigonometric backend. They
retain sin²+cos²≈1 instead of treating sine and cosine as unrelated intervals. -/
namespace MtlxSpec.VerifiedTrig
open Real Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem sincos_finite (x : Bits) (hf : exponent x<255) :
    exponent (sincos x).sinBits<255 ∧ exponent (sincos x).cosBits<255 := by
  have hn : isNaN x=false := by simp [isNaN,show exponent x≠255 by omega]
  have hi : isInf x=false := by simp [isInf,show exponent x≠255 by omega]
  let a := magnitudeRat (magnitude x)
  by_cases hsmall : a≤1/(2:Rat)^12
  · simp only [sincos,hn,hi,Bool.false_eq_true,if_false,show magnitudeRat (magnitude x)=a from rfl,hsmall,if_pos]
    exact ⟨hf,by norm_num [exponent,magnitude]⟩
  · let red := reduceMagnitude a
    let z := (Binary32.mul red.remainder red.remainder).bits
    let s := (Binary32.mul red.remainder (horner (roundedCoefficients sineCoefficients) z)).bits
    let c := horner (roundedCoefficients cosineCoefficients) z
    let out := reconstruct red.quadrant s c
    obtain ⟨hrf,hra⟩ := reduceMagnitude_radius a
    obtain ⟨hzf,hza,_⟩ := square_properties red.remainder hrf hra
    have hsf := (sine_machine_error red.remainder hrf hra).1
    have hcf := (cosine_horner_properties z hzf hza).1
    have hout := reconstruct_finite red.quadrant s c hsf hcf
    simp only [sincos,hn,hi,Bool.false_eq_true,if_false,show magnitudeRat (magnitude x)=a from rfl,hsmall,if_neg]
    change exponent (if sign x then negate out.sinBits else out.sinBits)<255 ∧ exponent out.cosBits<255
    split_ifs <;> simpa only [exponent_negate] using hout

theorem perturbed_square_error (x reference error bound : ℝ) (he : 0≤error)
    (hb : 0≤bound) (hx : |x-reference|≤error) (hr : |reference|≤bound) :
    |x^2-reference^2|≤error*(2*bound+error) := by
  have hxAbs : |x|≤bound+error := by
    calc
      _ = |(x-reference)+reference| := by congr 1;ring
      _ ≤ |x-reference|+|reference| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hsum : |x+reference|≤2*bound+error := (abs_add_le _ _).trans (by linarith)
  calc
    _ = |x-reference| * |x+reference| := by rw [← abs_mul];congr 1;ring
    _ ≤ error*(2*bound+error) := mul_le_mul hx hsum (abs_nonneg _) he

theorem approximate_circle (s c theta error : ℝ) (he : 0≤error)
    (hs : |s-sin theta|≤error) (hc : |c-cos theta|≤error) :
    |s^2+c^2-1|≤4*error+2*error^2 := by
  have hsquare := perturbed_square_error s (sin theta) error 1 he (by norm_num) hs (abs_sin_le_one theta)
  have csquare := perturbed_square_error c (cos theta) error 1 he (by norm_num) hc (abs_cos_le_one theta)
  have hid := sin_sq_add_cos_sq theta
  calc
    _ = |(s^2-(sin theta)^2)+(c^2-(cos theta)^2)| := by congr 1;nlinarith
    _ ≤ |s^2-(sin theta)^2|+|c^2-(cos theta)^2| := abs_add_le _ _
    _ ≤ _ := by nlinarith

theorem sincos_circle (x : Bits) (hf : exponent x<255) :
    |(value (sincos x).sinBits:ℝ)^2+(value (sincos x).cosBits:ℝ)^2-1|≤
      4/(1048576:ℝ)+2/(1048576:ℝ)^2 := by
  have he := sincos_finite_error x hf
  rw [show (2:ℝ)^(-20:Int)=1/1048576 by norm_num] at he
  have h := approximate_circle (value (sincos x).sinBits:ℝ) (value (sincos x).cosBits:ℝ)
    (value x:ℝ) (1/1048576) (by norm_num)
    he.1 he.2
  convert h using 1 <;> ring

theorem sincos_component_bound (x : Bits) (hf : exponent x<255) :
    |(value (sincos x).sinBits:ℝ)|≤1+1/(1048576:ℝ) ∧
    |(value (sincos x).cosBits:ℝ)|≤1+1/(1048576:ℝ) := by
  have he := sincos_finite_error x hf
  rw [show (2:ℝ)^(-20:Int)=1/1048576 by norm_num] at he
  constructor
  · calc
      _ = |((value (sincos x).sinBits:ℝ)-sin (value x:ℝ))+sin (value x:ℝ)| := by congr 1;ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith [abs_sin_le_one (value x:ℝ),he.1]
  · calc
      _ = |((value (sincos x).cosBits:ℝ)-cos (value x:ℝ))+cos (value x:ℝ)| := by congr 1;ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith [abs_cos_le_one (value x:ℝ),he.2]

end MtlxSpec.VerifiedTrig
