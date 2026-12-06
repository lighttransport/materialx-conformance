import MtlxSpec.CheckedDirection
import MtlxSpec.Binary32Error
import MtlxSpec.AlbedoBinary64Axis

namespace MtlxSpec.Certified
open Binary32 MtlxSpec.Transport

private theorem safeSmallMul (a b : Bits)
    (ha : exponent a < 255) (hb : exponent b < 255)
    (ha1 : |value a| ≤ 1) (hb1 : |value b| ≤ 1) :
    exponent (mul a b).bits < 255 ∧ |value (mul a b).bits| ≤ 2 ∧
      |value (mul a b).bits - value a*value b| ≤ 2*pow2 (-24) := by
  have hp : |value a*value b| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |value b| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
      _ ≤ 1 := by simpa using hb1
  have hlimit : (1 : Rat) < magnitudeRat maxFinite + pow2 103 :=
    by norm_num [magnitudeRat, maxFinite, pow2]
  have h := mul_global_error a b ha hb (hp.trans_lt hlimit)
  have e : |value (mul a b).bits - value a*value b| ≤ 2*pow2 (-24) := by
    have hp' := mul_le_mul_of_nonneg_left hp (by norm_num [pow2] : 0 ≤ pow2 (-24))
    have hsmall : pow2 (-150) ≤ pow2 (-24) := by norm_num [pow2]
    linarith [h.2]
  have habs := abs_sub_le (value (mul a b).bits) (value a*value b) 0
  rw [sub_zero,sub_zero] at habs
  exact ⟨h.1, by linarith [habs, e, hp, show 2*pow2 (-24) ≤ 1 by norm_num [pow2]], e⟩

private theorem safeSmallAdd (a b : Bits) (sa sb : Rat)
    (ha : exponent a < 255) (hb : exponent b < 255)
    (ha1 : |value a| ≤ sa) (hb1 : |value b| ≤ sb) (hs : sa+sb ≤ 7) :
    exponent (add a b).bits < 255 ∧ |value (add a b).bits| ≤ sa+sb+1 ∧
      |value (add a b).bits - (value a+value b)| ≤ (sa+sb+1)*pow2 (-24) := by
  have hp := (abs_add_le (value a) (value b)).trans (add_le_add ha1 hb1)
  have hlimit : (7 : Rat) < magnitudeRat maxFinite + pow2 103 :=
    by norm_num [magnitudeRat, maxFinite, pow2]
  have h := add_global_error a b ha hb (hp.trans_lt (hs.trans_lt hlimit))
  have e : |value (add a b).bits - (value a+value b)| ≤ (sa+sb+1)*pow2 (-24) := by
    have hp' := mul_le_mul_of_nonneg_left hp (by norm_num [pow2] : 0 ≤ pow2 (-24))
    have hsmall : pow2 (-150) ≤ pow2 (-24) := by norm_num [pow2]
    nlinarith only [hp',hsmall,h.2]
  have e' : (sa+sb+1)*pow2 (-24) ≤ 1 := by
    have hh : (sa+sb+1)*pow2 (-24) ≤ 8*pow2 (-24) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num [pow2])
    exact hh.trans (by norm_num [pow2])
  have habs := abs_sub_le (value (add a b).bits) (value a+value b) 0
  rw [sub_zero,sub_zero] at habs
  exact ⟨h.1, by linarith [habs,e,e',hp],e⟩

/-- A strict binary32 three-term dot product on decoded bounded components
has an absolute budget small enough for the native lookup slack. -/
theorem dotF32_unit_component_error (v w : BitVec3) (hv : v.Finite) (hw : w.Finite)
    (hv1 : |value v.x| ≤ 1 ∧ |value v.y| ≤ 1 ∧ |value v.z| ≤ 1)
    (hw1 : |value w.x| ≤ 1 ∧ |value w.y| ≤ 1 ∧ |value w.z| ≤ 1) :
    exponent (v.dotF32 w) < 255 ∧
      |(value (v.dotF32 w) : ℝ) - dot v.realVector w.realVector| ≤
        (pow2 (-19) : ℝ) := by
  let x := (mul v.x w.x).bits
  let y := (mul v.y w.y).bits
  let z := (mul v.z w.z).bits
  have hx := safeSmallMul v.x w.x hv.1 hw.1 hv1.1 hw1.1
  have hy := safeSmallMul v.y w.y hv.2.1 hw.2.1 hv1.2.1 hw1.2.1
  have hz := safeSmallMul v.z w.z hv.2.2 hw.2.2 hv1.2.2 hw1.2.2
  let xy := (add x y).bits
  have hxy := safeSmallAdd x y 2 2 hx.1 hy.1 hx.2.1 hy.2.1 (by norm_num)
  have hxy5 : |value xy| ≤ 5 := by
    have hh := hxy.2.1
    norm_num at hh
    exact hh
  have hxyz := safeSmallAdd xy z 5 2 hxy.1 hz.1 hxy5 hz.2.1 (by norm_num)
  refine ⟨hxyz.1,?_⟩
  have hcast : |value (add xy z).bits - (value v.x*value w.x +
      value v.y*value w.y + value v.z*value w.z)| ≤ pow2 (-19) := by
    have ex := abs_le.mp hx.2.2
    have ey := abs_le.mp hy.2.2
    have ez := abs_le.mp hz.2.2
    have exy := abs_le.mp hxy.2.2
    have e := abs_le.mp hxyz.2.2
    change -((2+2+1)*pow2 (-24)) ≤ value xy - (value x+value y) ∧ _ at exy
    change -((5+2+1)*pow2 (-24)) ≤ value (add xy z).bits - (value xy+value z) ∧ _ at e
    rw [abs_le]
    change -(2*pow2 (-24)) ≤ value x-value v.x*value w.x ∧ _ at ex
    change -(2*pow2 (-24)) ≤ value y-value v.y*value w.y ∧ _ at ey
    change -(2*pow2 (-24)) ≤ value z-value v.z*value w.z ∧ _ at ez
    norm_num [pow2] at ex ey ez exy e ⊢
    constructor <;> linarith only [ex.1,ex.2,ey.1,ey.2,ez.1,ez.2,exy.1,exy.2,e.1,e.2]
  unfold dot BitVec3.realVector
  change |(value (add xy z).bits : ℝ) - ((value v.x : ℝ)*(value w.x : ℝ) +
    (value v.y : ℝ)*(value w.y : ℝ) + (value v.z : ℝ)*(value w.z : ℝ))| ≤ _
  exact_mod_cast hcast

end MtlxSpec.Certified

namespace MtlxSpec.AlbedoTableLookup

/-- Native lookup's stored epsilon also covers the larger dot-product error,
when the rounded and exact cosines are both in the active lookup range. -/
theorem binary64Axis_cell_dot_budget (x : ℝ) (m : Rat)
    (hx : 0 ≤ x ∧ x ≤ 1) (hm : 0 ≤ m ∧ m ≤ 1)
    (hin : |(m : ℝ)-x| ≤ (Binary32.pow2 (-19) : ℝ)) (i0 i1 : Nat)
    (hi : checkedAxis 64 ⌊binary64AxisProduct m lookupEpsilon⌋
      ⌊binary64AxisProduct m (-lookupEpsilon)⌋ = some (i0,i1)) :
    ∃ c : Nat, i0 ≤ c ∧ c ≤ i1 ∧ i1 < 64 ∧
      (c : ℝ)/64 ≤ x ∧ x ≤ ((c : ℝ)+1)/64 := by
  have hs : (Binary32.pow2 (-19) : ℝ)*64+(1 : ℝ)/2^45 < (lookupEpsilon : ℝ)*64 := by
    norm_num [Binary32.pow2,lookupEpsilon]
  have hmu : (m : ℝ) ≤ 1 := by exact_mod_cast hm.2
  have he := stored_binary64_endpoints m hm.1 hm.2
  apply axis_cover_checked 64 (by norm_num) x m lookupEpsilon (Binary32.pow2 (-19)) (1/2^45)
    (binary64AxisProduct m lookupEpsilon) (binary64AxisProduct m (-lookupEpsilon))
    hx.1 hx.2 hin hmu hs he.1 he.2 i0 i1
  simpa [Rat.floor_cast] using hi

/-- Successful native axis lookup covers the exact decoded view cosine, with
the dot-product budget derived from the binary32 instruction sequence. -/
theorem binary64Axis_cell_view_dot (normal view : Certified.BitVec3)
    (hn : normal.Finite) (hv : view.Finite)
    (hn1 : |Binary32.value normal.x| ≤ 1 ∧ |Binary32.value normal.y| ≤ 1 ∧
      |Binary32.value normal.z| ≤ 1)
    (hv1 : |Binary32.value view.x| ≤ 1 ∧ |Binary32.value view.y| ≤ 1 ∧
      |Binary32.value view.z| ≤ 1)
    (hx : 0 ≤ Transport.dot normal.realVector view.realVector ∧
      Transport.dot normal.realVector view.realVector ≤ 1)
    (hm : 0 ≤ Binary32.value (normal.dotF32 view) ∧ Binary32.value (normal.dotF32 view) ≤ 1)
    (i0 i1 : Nat)
    (hi : checkedAxis 64 ⌊binary64AxisProduct (Binary32.value (normal.dotF32 view)) lookupEpsilon⌋
      ⌊binary64AxisProduct (Binary32.value (normal.dotF32 view)) (-lookupEpsilon)⌋ = some (i0,i1)) :
    ∃ c : Nat, i0 ≤ c ∧ c ≤ i1 ∧ i1 < 64 ∧
      (c : ℝ)/64 ≤ Transport.dot normal.realVector view.realVector ∧
      Transport.dot normal.realVector view.realVector ≤ ((c : ℝ)+1)/64 :=
  binary64Axis_cell_dot_budget _ _ hx hm
    (Certified.dotF32_unit_component_error normal view hn hv hn1 hv1).2 i0 i1 hi

end MtlxSpec.AlbedoTableLookup
