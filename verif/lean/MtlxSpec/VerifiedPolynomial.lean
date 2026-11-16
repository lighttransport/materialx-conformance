import MtlxSpec.VerifiedHorner
import MtlxSpec.VerifiedTrigAnalysis

namespace MtlxSpec.VerifiedTrig
open Binary32
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Exact squaring remains in the radius used by the Horner certificate. -/
theorem square_properties (r : UInt32) (hf : exponent r < 255) (hr : |value r| ≤ 4/5) :
    exponent (Binary32.mul r r).bits < 255 ∧
      |value (Binary32.mul r r).bits| ≤ 13/20 ∧
      |value (Binary32.mul r r).bits-value r*value r| ≤ pow2 (-24) := by
  have hb : |value r*value r| ≤ 16/25 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (value r)]
  have hs : |value r*value r| < 2 := by linarith
  have he := mul_small_error r r hf hf hs
  have ha := abs_sub_abs_le_abs_sub (value (Binary32.mul r r).bits) (value r*value r)
  have hu : pow2 (-24) ≤ 1/1000 := by norm_num [pow2]
  exact ⟨mul_small_finite r r hf hf hs, by linarith, he⟩

private theorem tail_sine : ∀ c ∈ sineCoefficients.tail, |c| ≤ (1/2:Rat) := by
  norm_num [sineCoefficients]
private theorem tail_cosine : ∀ c ∈ cosineCoefficients.tail, |c| ≤ (1/2:Rat) := by
  norm_num [cosineCoefficients]

theorem sine_horner_properties (z : UInt32) (hf : exponent z < 255) (hz : |value z| ≤ 13/20) :
    exponent (horner (roundedCoefficients sineCoefficients) z) < 255 ∧
      |value (horner (roundedCoefficients sineCoefficients) z)| < 2 ∧
      |value (horner (roundedCoefficients sineCoefficients) z)-hornerQ sineCoefficients (value z)| ≤ 9*pow2 (-24) := by
  apply horner_front_rounding
  · norm_num
  · exact tail_sine
  · simp [sineCoefficients]
  · exact hf
  · exact hz

theorem cosine_horner_properties (z : UInt32) (hf : exponent z < 255) (hz : |value z| ≤ 13/20) :
    exponent (horner (roundedCoefficients cosineCoefficients) z) < 255 ∧
      |value (horner (roundedCoefficients cosineCoefficients) z)| < 2 ∧
      |value (horner (roundedCoefficients cosineCoefficients) z)-hornerQ cosineCoefficients (value z)| ≤ 9*pow2 (-24) := by
  apply horner_front_rounding
  · norm_num
  · exact tail_cosine
  · simp [cosineCoefficients]
  · exact hf
  · exact hz

theorem hornerQ_cast (cs : List Rat) (z : Rat) :
    (hornerQ cs z:ℝ)=hornerReal cs (z:ℝ) := by
  induction cs with
  | nil => simp [hornerQ,hornerReal]
  | cons c cs ih => simp [hornerQ,hornerReal,ih]

/-- Full rounded cosine polynomial, including the rounded square. -/
theorem cosine_machine_error (r : UInt32) (hf : exponent r < 255) (hr : |value r| ≤ 4/5) :
    let z := (Binary32.mul r r).bits
    |value (horner (roundedCoefficients cosineCoefficients) z)-hornerQ cosineCoefficients (value r*value r)| ≤ 10*pow2 (-24) := by
  obtain ⟨hzf,hza,hze⟩ := square_properties r hf hr
  obtain ⟨_,_,hhe⟩ := cosine_horner_properties _ hzf hza
  have hs : |value r*value r| ≤ 13/20 := by rw [abs_mul]; nlinarith [abs_nonneg (value r)]
  have hl := cosine_polynomial_lipschitz _ _ hza hs
  have ht := abs_add_le
    (value (horner (roundedCoefficients cosineCoefficients) (Binary32.mul r r).bits)-hornerQ cosineCoefficients (value (Binary32.mul r r).bits))
    (hornerQ cosineCoefficients (value (Binary32.mul r r).bits)-hornerQ cosineCoefficients (value r*value r))
  dsimp
  rw [sub_add_sub_cancel] at ht
  linarith

/-- Full rounded sine polynomial, including the rounded square and final product. -/
theorem sine_machine_error (r : UInt32) (hf : exponent r < 255) (hr : |value r| ≤ 4/5) :
    let z := (Binary32.mul r r).bits
    let h := horner (roundedCoefficients sineCoefficients) z
    exponent (Binary32.mul r h).bits < 255 ∧
      |value (Binary32.mul r h).bits-value r*hornerQ sineCoefficients (value r*value r)| ≤ 9*pow2 (-24) := by
  obtain ⟨hzf,hza,hze⟩ := square_properties r hf hr
  obtain ⟨hhf,hha,hhe⟩ := sine_horner_properties _ hzf hza
  have hs : |value r*value r| ≤ 13/20 := by rw [abs_mul]; nlinarith [abs_nonneg (value r)]
  have hl := sine_polynomial_lipschitz _ _ hza hs
  let h := horner (roundedCoefficients sineCoefficients) (Binary32.mul r r).bits
  have hsmall : |value r*value h| < 2 := by
    rw [abs_mul]
    have hp := mul_le_mul hr hha.le (abs_nonneg (value h)) (by norm_num : (0:Rat) ≤ 4/5)
    linarith
  have hme := mul_small_error r h hf hhf hsmall
  have hmf := mul_small_finite r h hf hhf hsmall
  have hpoly : |value h-hornerQ sineCoefficients (value r*value r)| ≤ 10*pow2 (-24) := by
    have ht := abs_add_le
      (value h-hornerQ sineCoefficients (value (Binary32.mul r r).bits))
      (hornerQ sineCoefficients (value (Binary32.mul r r).bits)-hornerQ sineCoefficients (value r*value r))
    rw [sub_add_sub_cancel] at ht
    linarith
  have hp := mul_le_mul hr hpoly (abs_nonneg (value h-hornerQ sineCoefficients (value r*value r)))
    (by norm_num : (0:Rat) ≤ 4/5)
  rw [← abs_mul] at hp
  have ht := abs_add_le
    (value (Binary32.mul r h).bits-value r*value h)
    (value r*(value h-hornerQ sineCoefficients (value r*value r)))
  have hid : value (Binary32.mul r h).bits-value r*value h+
      value r*(value h-hornerQ sineCoefficients (value r*value r)) =
      value (Binary32.mul r h).bits-value r*hornerQ sineCoefficients (value r*value r) := by ring
  rw [hid] at ht
  exact ⟨hmf, by linarith⟩

/-- Analytic error of the complete cosine machine schedule on its reduced interval. -/
theorem cosine_reduced_error (r : UInt32) (hf : exponent r < 255) (hr : |value r| ≤ 4/5) :
    |(value (horner (roundedCoefficients cosineCoefficients) (Binary32.mul r r).bits):ℝ)-Real.cos (value r:ℝ)| ≤
      (10+1/1024)*(2:ℝ)^(-24:Int) := by
  have hm := cosine_machine_error r hf hr
  dsimp at hm
  have hc := (Rat.cast_le (K := ℝ)).2 hm
  norm_num [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,pow2] at hc
  rw [hornerQ_cast] at hc
  push_cast at hc
  have hrr : |(value r:ℝ)| ≤ 4/5 := by
    have h := (Rat.cast_le (K := ℝ)).2 hr
    norm_num [Rat.cast_abs] at h
    exact h
  have ht := cosine_polynomial_error (value r:ℝ) hrr
  have ha := abs_add_le
    ((value (horner (roundedCoefficients cosineCoefficients) (Binary32.mul r r).bits):ℝ)-hornerReal cosineCoefficients ((value r:ℝ)*(value r:ℝ)))
    (hornerReal cosineCoefficients ((value r:ℝ)*(value r:ℝ))-Real.cos (value r:ℝ))
  rw [sub_add_sub_cancel] at ha
  norm_num at ht ⊢
  linarith

/-- Analytic error of the complete sine machine schedule on its reduced interval. -/
theorem sine_reduced_error (r : UInt32) (hf : exponent r < 255) (hr : |value r| ≤ 4/5) :
    |(value (Binary32.mul r (horner (roundedCoefficients sineCoefficients) (Binary32.mul r r).bits)).bits:ℝ)-Real.sin (value r:ℝ)| ≤
      (9+1/1024)*(2:ℝ)^(-24:Int) := by
  have hm := (sine_machine_error r hf hr).2
  have hc := (Rat.cast_le (K := ℝ)).2 hm
  norm_num [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,pow2] at hc
  rw [hornerQ_cast] at hc
  push_cast at hc
  have hrr : |(value r:ℝ)| ≤ 4/5 := by
    have h := (Rat.cast_le (K := ℝ)).2 hr
    norm_num [Rat.cast_abs] at h
    exact h
  have ht := sine_polynomial_error (value r:ℝ) hrr
  have ha := abs_add_le
    ((value (Binary32.mul r (horner (roundedCoefficients sineCoefficients) (Binary32.mul r r).bits)).bits:ℝ)-(value r:ℝ)*hornerReal sineCoefficients ((value r:ℝ)*(value r:ℝ)))
    ((value r:ℝ)*hornerReal sineCoefficients ((value r:ℝ)*(value r:ℝ))-Real.sin (value r:ℝ))
  rw [sub_add_sub_cancel] at ha
  norm_num at ht ⊢
  linarith

end MtlxSpec.VerifiedTrig
