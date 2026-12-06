import MtlxSpec.Binary32Projection

namespace MtlxSpec.Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem rangeAdd_float (a b out : Enclosure) (x y : Bits)
    (hx : exponent x<255) (hy : exponent y<255)
    (ha : a.Contains (value x:ℝ)) (hb : b.Contains (value y:ℝ))
    (he : rangeAdd a b=some out) :
    exponent (add x y).bits<255 ∧ out.Contains (value (add x y).bits:ℝ) := by
  have hr : out.Contains ((value x+value y:Rat):ℝ) := by
    simpa only [Rat.cast_add] using rangeAdd_sound a b out _ _ ha hb he
  rw [add_of_finite x y hx hy]
  exact out.roundRat_contains _ _ hr

theorem rangeSub_float (a b out : Enclosure) (x y : Bits)
    (hx : exponent x<255) (hy : exponent y<255)
    (ha : a.Contains (value x:ℝ)) (hb : b.Contains (value y:ℝ))
    (he : rangeSub a b=some out) :
    exponent (sub x y).bits<255 ∧ out.Contains (value (sub x y).bits:ℝ) := by
  have hr : out.Contains ((value x-value y:Rat):ℝ) := by
    simpa only [Rat.cast_sub] using rangeSub_sound a b out _ _ ha hb he
  rw [sub,add_of_finite x (negate y) hx (by simpa [exponent_negate] using hy),value_negate y hy]
  apply out.roundRat_contains
  simpa only [sub_eq_add_neg] using hr

theorem rangeMul_float (a b out : Enclosure) (x y : Bits)
    (hx : exponent x<255) (hy : exponent y<255)
    (ha : a.Contains (value x:ℝ)) (hb : b.Contains (value y:ℝ))
    (he : rangeMul a b=some out) :
    exponent (mul x y).bits<255 ∧ out.Contains (value (mul x y).bits:ℝ) := by
  have hr : out.Contains ((value x*value y:Rat):ℝ) := by
    simpa only [Rat.cast_mul] using rangeMul_sound a b out _ _ ha hb he
  rw [mul_of_finite x y hx hy]
  exact out.roundRat_contains _ _ hr

theorem finite_isZero_false_of_value_ne (y : Bits) (hy : exponent y<255) (h : value y≠0) :
    isZero y=false := by
  cases hz : isZero y
  · rfl
  · exact False.elim (h ((finite_value_zero_iff y hy).mpr hz))

theorem rangeDiv_float (a b out : Enclosure) (x y : Bits)
    (hx : exponent x<255) (hy : exponent y<255)
    (ha : a.Contains (value x:ℝ)) (hb : b.Contains (value y:ℝ))
    (he : rangeDiv a b=some out) :
    exponent (div x y).bits<255 ∧ out.Contains (value (div x y).bits:ℝ) := by
  have hr := rangeDiv_sound a b out _ _ ha hb he
  have hy0 : value y≠0 := by exact_mod_cast hr.1
  rw [div_of_finite_nonzero x y hx hy (finite_isZero_false_of_value_ne y hy hy0)]
  apply out.roundRat_contains
  simpa only [Rat.cast_div] using hr.2

theorem rangeInv_float (a out : Enclosure) (x : Bits) (hx : exponent x<255)
    (ha : a.Contains (value x:ℝ)) (he : rangeInv a=some out) :
    exponent (div oneBits x).bits<255 ∧ out.Contains (value (div oneBits x).bits:ℝ) := by
  have hr := rangeInv_sound a out _ ha he
  have hx0 : value x≠0 := by exact_mod_cast hr.1
  have hone : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]
  rw [div_of_finite_nonzero oneBits x hone hx (finite_isZero_false_of_value_ne x hx hx0),oneBits_value]
  apply out.roundRat_contains
  simpa only [Rat.cast_div,Rat.cast_one] using hr.2

theorem rangeSqrt_float (a out : Enclosure) (x : Bits) (hx : exponent x<255)
    (ha : a.Contains (value x:ℝ)) (he : rangeSqrt a=some out) :
    exponent (sqrt x).bits<255 ∧ out.Contains (value (sqrt x).bits:ℝ) := by
  have hr := rangeSqrt_sound a out _ ha he
  exact out.sqrt_contains x hx (by exact_mod_cast hr.1) hr.2

theorem rangeNeg_float (a out : Enclosure) (x : Bits) (hx : exponent x<255)
    (ha : a.Contains (value x:ℝ)) (he : rangeNeg a=some out) :
    exponent (negate x)<255 ∧ out.Contains (value (negate x):ℝ) := by
  refine ⟨by simpa [exponent_negate] using hx,?_⟩
  rw [value_negate x hx,Rat.cast_neg]
  exact rangeNeg_sound a out _ ha he

end MtlxSpec.Binary32
