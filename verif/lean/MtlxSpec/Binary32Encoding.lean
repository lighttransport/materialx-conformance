import MtlxSpec.Binary32Finite

namespace MtlxSpec.Binary32

theorem magnitude_lt (x : Bits) : magnitude x < 2147483648 := by
  exact Nat.mod_lt _ (by norm_num)

theorem exponent_negate (x : Bits) : exponent (negate x)=exponent x := by
  simp only [negate,exponent,magnitude_pack _ _ (magnitude_lt x)]

theorem value_negate (x : Bits) (hf : exponent x < 255) : value (negate x)= -value x := by
  have he : exponent x ≠ 255 := by omega
  simp only [value,toRat,exponent_negate,he,ite_false,Option.getD_some]
  simp only [negate,magnitude_pack _ _ (magnitude_lt x),sign_pack _ _ (magnitude_lt x)]
  cases hs : sign x <;> simp

theorem finite_magnitude_le (x : Bits) (hf : exponent x < 255) : magnitude x ≤ maxFinite := by
  unfold exponent at hf
  norm_num [maxFinite]
  omega

theorem finite_magnitude_value (x : Bits) (hf : exponent x < 255) :
    0 ≤ magnitudeRat (magnitude x) ∧ (magnitudeRat (magnitude x):ℝ) < (2:ℝ)^128 := by
  have hm := finite_magnitude_le x hf
  have hu := magnitudeRat_strictMono.monotone hm
  rw [maxFinite_value] at hu
  constructor
  · exact magnitudeRat_nonneg _
  · have hc := (Rat.cast_le (K := ℝ)).2 hu
    norm_num [pow2] at hc ⊢
    linarith

end MtlxSpec.Binary32
