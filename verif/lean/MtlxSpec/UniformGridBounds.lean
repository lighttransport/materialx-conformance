import MtlxSpec.UniformGridLaw

namespace MtlxSpec.Certified
open Binary32 MeasureTheory
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem uniformGridIndex_bounds (count : Nat) (hc : 0<count) (u : ℝ)
    (hu0 : 0≤u) (hu1 : u≤1) :
    u-1/(count:ℝ)≤(uniformGridIndex count u:ℝ)/(count:ℝ) ∧
      (uniformGridIndex count u:ℝ)/(count:ℝ)≤u := by
  have hcr : (0:ℝ)<count := by exact_mod_cast hc
  have hf := Nat.floor_le (mul_nonneg hu0 hcr.le)
  have hl := Nat.lt_floor_add_one (u*(count:ℝ))
  have hcast : ((count-1:Nat):ℝ)=(count:ℝ)-1 := by
    rw [Nat.cast_sub (show 1≤count by omega),Nat.cast_one]
  have hi : (uniformGridIndex count u:ℝ)=min ((count:ℝ)-1) (⌊u*(count:ℝ)⌋₊:ℝ) := by
    simp only [uniformGridIndex,max_eq_right hu0,Nat.cast_min,hcast]
  constructor
  · rw [le_div_iff₀ hcr,hi]
    apply le_min
    · nlinarith [mul_le_mul_of_nonneg_right hu1 hcr.le,show 1/(count:ℝ)*(count:ℝ)=1 by field_simp]
    · nlinarith [show 1/(count:ℝ)*(count:ℝ)=1 by field_simp]
  · rw [div_le_iff₀ hcr,hi]
    exact (min_le_right _ _).trans hf

theorem uniform24Input_spec (u : ℝ) :
    exponent (uniform24Input u)<255 ∧
    value (uniform24Input u)=((uniformGridIndex 16777216 u:Nat):Rat)/16777216 := by
  have hi := uniformGridIndex_lt 16777216 (by norm_num) u
  simpa only [uniform24Input,Nat.mod_eq_of_lt hi] using uniform24Bits_spec (uniformGridIndex 16777216 u)

theorem uniform24Input_bounds (u : ℝ) (hu0 : 0≤u) (hu1 : u≤1) :
    u-(1:ℝ)/16777216≤(value (uniform24Input u):ℝ) ∧ (value (uniform24Input u):ℝ)≤u := by
  have h := uniformGridIndex_bounds 16777216 (by norm_num) u hu0 hu1
  rw [(uniform24Input_spec u).2]
  push_cast
  exact h

theorem uniform24Input_response_measurable (response : Bits → ℝ) :
    Measurable (fun u => response (uniform24Input u)) :=
  (measurable_of_countable (fun k => response (uniform24Bits k))).comp
    (uniformGridIndex_measurable 16777216)

end MtlxSpec.Certified
