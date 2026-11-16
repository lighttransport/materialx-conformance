import MtlxSpec.VndfNormRelative

/-! Squared-norm budget for rounded bulk normalization.
SPEC: MaterialX.PBRSpec.md L319-350 -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem normalization_scale_budget (S Q L F : ℝ)
    (hq : |Q-S|≤S/1048576) (hl : |L^2-Q|≤Q/4194304) (hi : |L*F-1|≤1/8388608) :
    |S*F^2-1|≤1/131072 := by
  have hqb := abs_le.mp hq
  have hL : |L^2-S|≤S/524288 := by
    have h := abs_sub_le (L^2) Q S
    nlinarith
  have hLb := abs_le.mp hL
  have hlo : (1-1/524288)*S≤L^2 := by linarith [hLb.1]
  have hhi : L^2≤(1+1/524288)*S := by linarith [hLb.2]
  have hslo := mul_le_mul_of_nonneg_right hlo (sq_nonneg F)
  have hshi := mul_le_mul_of_nonneg_right hhi (sq_nonneg F)
  have hib := abs_le.mp hi
  have hH : 1-1/1048576≤L^2*F^2 ∧ L^2*F^2≤1+1/1048576 := by
    have hlow : 0≤L*F-(1-1/8388608) := by linarith [hib.1]
    have hhigh : 0≤(1+1/8388608)-L*F := by linarith [hib.2]
    constructor <;> nlinarith [sq_nonneg (L*F-(1-1/8388608)),sq_nonneg ((1+1/8388608)-L*F)]
  apply abs_le.mpr
  constructor <;> nlinarith [hH.1,hH.2]

theorem normalized_component_product_bounds (x y z F : ℝ)
    (he : |(x^2+y^2+z^2)*F^2-1|≤1/131072) :
    |x*F|≤2 ∧ |y*F|≤2 ∧ |z*F|≤2 := by
  have hb := abs_le.mp he
  have hn : (x*F)^2+(y*F)^2+(z*F)^2=(x^2+y^2+z^2)*F^2 := by ring
  constructor
  · apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (y*F),sq_nonneg (z*F)]
  constructor
  · apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x*F),sq_nonneg (z*F)]
  · apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x*F),sq_nonneg (y*F)]

theorem normalized_output_norm_budget (x y z F ox oy oz : ℝ)
    (he : |(x^2+y^2+z^2)*F^2-1|≤1/131072)
    (hx : |ox-x*F|≤3/16777216) (hy : |oy-y*F|≤3/16777216) (hz : |oz-z*F|≤3/16777216) :
    |ox^2+oy^2+oz^2-1|≤1/32768 := by
  have hp := normalized_component_product_bounds x y z F he
  have ex := VerifiedTrig.perturbed_square_error ox (x*F) (3/16777216) 2 (by norm_num) (by norm_num) hx hp.1
  have ey := VerifiedTrig.perturbed_square_error oy (y*F) (3/16777216) 2 (by norm_num) (by norm_num) hy hp.2.1
  have ez := VerifiedTrig.perturbed_square_error oz (z*F) (3/16777216) 2 (by norm_num) (by norm_num) hz hp.2.2
  have h1 := abs_add_le (ox^2-(x*F)^2) (oy^2-(y*F)^2)
  have h2 := abs_add_le (ox^2-(x*F)^2+(oy^2-(y*F)^2)) (oz^2-(z*F)^2)
  have h3 := abs_add_le (ox^2-(x*F)^2+(oy^2-(y*F)^2)+(oz^2-(z*F)^2)) ((x^2+y^2+z^2)*F^2-1)
  have hid : ox^2+oy^2+oz^2-1=
    (ox^2-(x*F)^2+(oy^2-(y*F)^2)+(oz^2-(z*F)^2))+((x^2+y^2+z^2)*F^2-1) := by ring
  rw [hid]
  linarith

theorem bulkRaw_sqrt_relative (v : BitVec3) (hf : v.Finite)
    (hx : |value v.x|≤8) (hy : |value v.y|≤8) (hz : |value v.z|≤8)
    (hlo : (1:Rat)/2097152≤value v.z) :
    |(value v.lengthF32:ℝ)^2-(value v.normSquaredF32:ℝ)|≤(value v.normSquaredF32:ℝ)/4194304 := by
  have hq := bulkRaw_normSquared_range v hf hx hy hz hlo
  have hpos : 0<value v.normSquaredF32 := by linarith [hq.2.1]
  have hn := finite_isZero_false_of_value_ne _ hq.1 hpos.ne'
  have hs : sign v.normSquaredF32=false := by
    cases hs : sign v.normSquaredF32
    · rfl
    · have hv := finite_value_sign v.normSquaredF32 hq.1
      simp only [hs,ite_true] at hv
      have hm := magnitudeRat_nonneg (magnitude v.normSquaredF32)
      linarith
  have he := sqrt_positive_relative_error _ hq.1 hs hn
  rw [show (2:ℝ)^(-24:Int)=1/16777216 by norm_num] at he
  have hq0 : (0:ℝ)≤(value v.normSquaredF32:ℝ) := by exact_mod_cast hpos.le
  have hroot := Real.sq_sqrt hq0
  have hroot0 := Real.sqrt_nonneg (value v.normSquaredF32:ℝ)
  have h := VerifiedTrig.perturbed_square_error (value v.lengthF32:ℝ) (Real.sqrt (value v.normSquaredF32:ℝ))
    (Real.sqrt (value v.normSquaredF32:ℝ)/16777216) (Real.sqrt (value v.normSquaredF32:ℝ))
    (by positivity) hroot0 (by simpa [BitVec3.lengthF32,div_eq_mul_inv,mul_comm] using he)
    (by rw [abs_of_nonneg hroot0])
  rw [hroot] at h
  nlinarith

theorem bulkRaw_inverse_relative (v : BitVec3) (hf : v.Finite)
    (hx : |value v.x|≤8) (hy : |value v.y|≤8) (hz : |value v.z|≤8)
    (hlo : (1:Rat)/2097152≤value v.z) :
    exponent v.inverseLengthF32<255 ∧
      |(value v.lengthF32:ℝ)*(value v.inverseLengthF32:ℝ)-1|≤1/8388608 := by
  have hl := bulkRaw_length_range v hf hx hy hz hlo
  have hp : 0<value v.lengthF32 := by linarith [hl.2.1]
  have hratio : 0<1/value v.lengthF32 ∧ 1/value v.lengthF32≤(2097152:Rat) := by
    constructor
    · positivity
    · apply (div_le_iff₀ hp).mpr
      nlinarith [hl.2.1]
  have hof : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]
  have hmax : (2097152:Rat)<magnitudeRat maxFinite+pow2 103 := by norm_num [magnitudeRat,maxFinite,pow2]
  have he := div_global_error oneBits v.lengthF32 hof hl.1
    (finite_isZero_false_of_value_ne _ hl.1 hp.ne') (by rw [oneBits_value,abs_of_pos hratio.1];exact hratio.2.trans_lt hmax)
  rw [oneBits_value,abs_of_pos hratio.1] at he
  have hid : |value v.inverseLengthF32*value v.lengthF32-1|=
      |value v.inverseLengthF32-1/value v.lengthF32| *value v.lengthF32 := by
    have hh : (value v.inverseLengthF32-1/value v.lengthF32)*value v.lengthF32=
        value v.inverseLengthF32*value v.lengthF32-1 := by field_simp
    calc
      _ = |(value v.inverseLengthF32-1/value v.lengthF32)*value v.lengthF32| := by rw [hh]
      _ = _ := by rw [abs_mul,abs_of_pos hp]
  have hmul := mul_le_mul_of_nonneg_right he.2 hp.le
  have hden : (pow2 (-24)*(1/value v.lengthF32)+pow2 (-150))*value v.lengthF32=
      pow2 (-24)+pow2 (-150)*value v.lengthF32 := by field_simp
  rw [hden] at hmul
  have herr : |value v.inverseLengthF32*value v.lengthF32-1|≤(1:Rat)/8388608 := by
    rw [hid]
    exact hmul.trans (by norm_num [pow2];nlinarith [hl.2.2])
  refine ⟨he.1,?_⟩
  have hcast := (Rat.cast_le (K := ℝ)).mpr herr
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,mul_comm] using hcast

theorem bulkRaw_scale_accuracy (v : BitVec3) (hf : v.Finite)
    (hx : |value v.x|≤8) (hy : |value v.y|≤8) (hz : |value v.z|≤8)
    (hlo : (1:Rat)/2097152≤value v.z) :
    |v.normSquared*(value v.inverseLengthF32:ℝ)^2-1|≤1/131072 := by
  have hq := bulkRaw_norm_relative v hf hx hy hz hlo
  have hqr : |(value v.normSquaredF32:ℝ)-v.normSquared|≤v.normSquared/1048576 := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hq
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,BitVec3.normSquared,pow_two] using hcast
  exact normalization_scale_budget _ _ _ _ hqr (bulkRaw_sqrt_relative v hf hx hy hz hlo)
    (bulkRaw_inverse_relative v hf hx hy hz hlo).2

theorem bulkRaw_normalized_norm_accuracy (v : BitVec3) (hf : v.Finite)
    (hx : |value v.x|≤8) (hy : |value v.y|≤8) (hz : |value v.z|≤8)
    (hlo : (1:Rat)/2097152≤value v.z) : |v.normalizeF32.normSquared-1|≤1/32768 := by
  have hi := bulkRaw_inverse_relative v hf hx hy hz hlo
  have hs := bulkRaw_scale_accuracy v hf hx hy hz hlo
  have hp := normalized_component_product_bounds (value v.x:ℝ) (value v.y:ℝ) (value v.z:ℝ)
    (value v.inverseLengthF32:ℝ) hs
  have herr (x : Bits) (hxf : exponent x<255) (hprod : |(value x:ℝ)*(value v.inverseLengthF32:ℝ)|≤2) :
      |(value (mul x v.inverseLengthF32).bits:ℝ)-(value x:ℝ)*(value v.inverseLengthF32:ℝ)|≤3/16777216 := by
    have hpq : |value x*value v.inverseLengthF32|≤2 := by
      apply (Rat.cast_le (K := ℝ)).mp
      simpa only [Rat.cast_abs,Rat.cast_mul,Rat.cast_ofNat] using hprod
    have he := (mul_small_error x v.inverseLengthF32 2 hxf hi.1 (by norm_num) (by norm_num) hpq).2
    have hsmall : |value (mul x v.inverseLengthF32).bits-value x*value v.inverseLengthF32|≤(3:Rat)/16777216 := he.trans (by norm_num)
    have hcast := (Rat.cast_le (K := ℝ)).mpr hsmall
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hcast
  exact normalized_output_norm_budget _ _ _ _ _ _ _ hs
    (herr v.x hf.1 hp.1) (herr v.y hf.2.1 hp.2.1) (herr v.z hf.2.2 hp.2.2)

theorem certifiedVndfHalf_bulk_norm_accuracy (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (hax : value ax≤1) (hay : value ay≤1)
    (i j : Nat) (hi : i<16777216) (hj : j<16777216) (hbulk : j+64≤16777216) :
    |(verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).normSquared-1|≤1/32768 := by
  have hb := certifiedRawViewCap_bounds ax ay view out h hax hay i j hi hj
  have hl := certifiedRawViewCap_bulk_z_lower ax ay view out h i j hj hbulk
  have hn := bulkRaw_normalize_finite _ hb.1 (hb.2 0 (by omega)) (hb.2 1 (by omega)) (hb.2 2 (by omega)) hl
  unfold verifiedVndfHalfF32
  rw [hn.2]
  exact bulkRaw_normalized_norm_accuracy _ hb.1 (hb.2 0 (by omega)) (hb.2 1 (by omega)) (hb.2 2 (by omega)) hl

end MtlxSpec.Certified
