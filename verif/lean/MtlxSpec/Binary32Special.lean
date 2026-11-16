import MtlxSpec.Binary32Finite

/-!
SPEC: IEEE 754-2019 §6.2 (NaN propagation), §6.3 (sign of zero), §7.2 (invalid
operation), §7.3 (division by zero), for the binary32 model of `Binary32Finite`.

Special-value behaviour of `add`/`sub`/`mul`/`div`, filling the gap left by the error
theorems (which assume finite operands). General theorems are proved from the case
structure of the definitions; the signed-zero results of rounded sums are checked on
concrete operands with `decide` (the generic statement goes through `roundRat`).
-/

namespace MtlxSpec.Binary32

/-! ### NaN propagation: any NaN operand gives the quiet NaN. -/

theorem add_nan_left (x y : Bits) (h : isNaN x = true) : (add x y).bits = quietNaN := by
  simp [add, h, nanResult]

theorem add_nan_right (x y : Bits) (h : isNaN y = true) : (add x y).bits = quietNaN := by
  simp [add, h, nanResult]

theorem sub_nan_left (x y : Bits) (h : isNaN x = true) : (sub x y).bits = quietNaN := by
  simp [sub, add, h, nanResult]

theorem mul_nan_left (x y : Bits) (h : isNaN x = true) : (mul x y).bits = quietNaN := by
  simp [mul, h, nanResult]

theorem mul_nan_right (x y : Bits) (h : isNaN y = true) : (mul x y).bits = quietNaN := by
  simp [mul, h, nanResult]

theorem div_nan_left (x y : Bits) (h : isNaN x = true) : (div x y).bits = quietNaN := by
  simp [div, h, nanResult]

theorem div_nan_right (x y : Bits) (h : isNaN y = true) : (div x y).bits = quietNaN := by
  simp [div, h, nanResult]

/-- A quiet NaN operand raises no flag; only a signalling NaN raises `invalid`. -/
theorem add_quiet_nan_no_invalid (x y : Bits) (h : isNaN x = true)
    (hx : isSignalingNaN x = false) (hy : isSignalingNaN y = false) :
    (add x y).flags = {} := by
  simp [add, h, nanResult, hx, hy]

/-! ### Invalid operations (§7.2). -/

theorem mul_inf_zero (x y : Bits) (hnx : isNaN x = false) (hny : isNaN y = false)
    (hi : isInf x = true) (hz : isZero y = true) : mul x y = invalidResult := by
  simp [mul, hnx, hny, hi, hz]

theorem mul_zero_inf (x y : Bits) (hnx : isNaN x = false) (hny : isNaN y = false)
    (hz : isZero x = true) (hi : isInf y = true) : mul x y = invalidResult := by
  simp [mul, hnx, hny, hi, hz]

theorem div_zero_zero (x y : Bits) (hnx : isNaN x = false) (hny : isNaN y = false)
    (hx : isZero x = true) (hy : isZero y = true) : div x y = invalidResult := by
  simp [div, hnx, hny, hx, hy]

theorem div_inf_inf (x y : Bits) (hnx : isNaN x = false) (hny : isNaN y = false)
    (hx : isInf x = true) (hy : isInf y = true) : div x y = invalidResult := by
  simp [div, hnx, hny, hx, hy]

theorem add_inf_opposite (x y : Bits) (hnx : isNaN x = false) (hny : isNaN y = false)
    (hx : isInf x = true) (hy : isInf y = true) (hs : sign x ≠ sign y) :
    add x y = invalidResult := by
  simp [add, hnx, hny, hx, hy, hs]

theorem add_inf_same (x y : Bits) (hnx : isNaN x = false) (hny : isNaN y = false)
    (hx : isInf x = true) (hs : sign x = sign y) : add x y = ⟨x, {}⟩ := by
  simp [add, hnx, hny, hx, hs]

/-! ### Division by zero (§7.3): exact infinity of the xor sign, only that flag. -/

theorem div_by_zero (x y : Bits) (hnx : isNaN x = false) (hny : isNaN y = false)
    (hix : isInf x = false) (hiy : isInf y = false) (hzx : isZero x = false)
    (hzy : isZero y = true) :
    div x y = ⟨infinity (sign x != sign y), {divideByZero := true}⟩ := by
  simp [div, hnx, hny, hix, hiy, hzx, hzy]

theorem div_by_inf (x y : Bits) (hnx : isNaN x = false) (hny : isNaN y = false)
    (hix : isInf x = false) (hiy : isInf y = true) (hzy : isZero y = false) :
    div x y = ⟨pack (sign x != sign y) 0, {}⟩ := by
  simp [div, hnx, hny, hix, hiy, hzy]

theorem mul_inf_finite_nonzero (x y : Bits) (hnx : isNaN x = false) (hny : isNaN y = false)
    (hix : isInf x = true) (hzx : isZero x = false) (hzy : isZero y = false) :
    mul x y = ⟨infinity (sign x != sign y), {}⟩ := by
  simp [mul, hnx, hny, hix, hzx, hzy]

/-! ### Sign of zero (§6.3), round-to-nearest. -/

/-- An exact zero rounds to the zero of the requested sign, with no flags. -/
theorem roundRat_zero (nz : Bool) : roundRat 0 nz = ⟨pack nz 0, {}⟩ := by
  have ho : ¬magnitudeRat maxFinite+pow2 103 ≤ 0 := by
    norm_num [magnitudeRat,maxFinite,pow2]
  simp [roundRat,ho,nearestMagnitude_zero,Id.run,magnitudeRat_zero]
  rfl

/-- (+0) + (-0) = +0, (-0) + (-0) = -0, 1 - 1 = +0, and 1 / (-0) = -inf. -/
theorem add_pos_zero_neg_zero : add 0x00000000 0x80000000 = ⟨0x00000000, {}⟩ := by
  have h := roundRat_zero false
  simp [add, isNaN, isInf, exponent, fraction, toRat, sign, magnitude, magnitudeRat_zero] at h ⊢
  simpa [pack] using h

theorem add_neg_zero_neg_zero : add 0x80000000 0x80000000 = ⟨0x80000000, {}⟩ := by
  have h := roundRat_zero true
  simp [add, isNaN, isInf, exponent, fraction, toRat, sign, magnitude, magnitudeRat_zero] at h ⊢
  simpa [pack] using h

theorem sub_self_one : sub 0x3f800000 0x3f800000 = ⟨0x00000000, {}⟩ := by
  have h := roundRat_zero false
  simp [sub, add, negate, isNaN, isInf, exponent, fraction, toRat, sign, magnitude,
    pack] at h ⊢
  simpa using h

theorem div_one_neg_zero :
    div 0x3f800000 0x80000000 = ⟨0xff800000, {divideByZero := true}⟩ := by
  simp [div, isNaN, isInf, isZero, exponent, fraction, sign, magnitude, infinity, pack]

end MtlxSpec.Binary32
