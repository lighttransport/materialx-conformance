import MtlxSpec.VndfNormalizeAccuracy

/-! Componentwise direction error of strict normalization.
SPEC: MaterialX.PBRSpec.md L319-350 -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem nonnegative_scale_root_error (S F : ℝ) (hS : 0≤S) (hF : 0≤F)
    (he : |S*F^2-1|≤1/131072) : |F*Real.sqrt S-1|≤1/131072 := by
  have hr := Real.sq_sqrt hS
  have hr0 := Real.sqrt_nonneg S
  have hp : 0≤F*Real.sqrt S := mul_nonneg hF hr0
  have hid : (F*Real.sqrt S)^2=S*F^2 := by rw [mul_pow,hr];ring
  have hb := abs_le.mp he
  apply abs_le.mpr
  constructor <;> nlinarith

theorem raw_component_over_length (v : BitVec3) (hpos : 0<v.normSquared) (k : Fin 3) :
    |v.realVector k/Real.sqrt v.normSquared|≤1 := by
  have hr := Real.sqrt_pos.mpr hpos
  rw [abs_div,abs_of_pos hr]
  apply (div_le_one hr).mpr
  have hs := Real.sq_sqrt hpos.le
  have ha := sq_abs (v.realVector k)
  unfold BitVec3.normSquared at *
  fin_cases k
  all_goals dsimp [BitVec3.realVector] at *
  all_goals nlinarith [sq_nonneg (value v.x:ℝ),sq_nonneg (value v.y:ℝ),sq_nonneg (value v.z:ℝ),abs_nonneg (value v.x:ℝ),abs_nonneg (value v.y:ℝ),abs_nonneg (value v.z:ℝ)]

theorem bulkRaw_normalization_component_error (v : BitVec3) (hf : v.Finite)
    (hx : |value v.x|≤8) (hy : |value v.y|≤8) (hz : |value v.z|≤8)
    (hlo : (1:Rat)/2097152≤value v.z) (k : Fin 3) :
    |v.normalizeF32.realVector k-(MtlxSpec.Transport.normalizedReal v.realVector) k|≤1/65536 := by
  have hzr : (1:ℝ)/2097152≤(value v.z:ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hlo
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hh
  have hS : 0<v.normSquared := by unfold BitVec3.normSquared;nlinarith [sq_nonneg (value v.x:ℝ),sq_nonneg (value v.y:ℝ)]
  have hL := bulkRaw_length_range v hf hx hy hz hlo
  have hLp : (0:ℝ)<(value v.lengthF32:ℝ) := by
    have hh : (0:Rat)<value v.lengthF32 := by linarith [hL.2.1]
    exact_mod_cast hh
  have hi := bulkRaw_inverse_relative v hf hx hy hz hlo
  have hFL := abs_le.mp hi.2
  have hF : (0:ℝ)≤(value v.inverseLengthF32:ℝ) := by
    by_contra hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hLp.le (le_of_not_ge hn)
    linarith [hFL.1]
  have he := nonnegative_scale_root_error v.normSquared (value v.inverseLengthF32) hS.le hF
    (bulkRaw_scale_accuracy v hf hx hy hz hlo)
  have hunit := raw_component_over_length v hS k
  have hfactor : |(value v.inverseLengthF32:ℝ)*v.realVector k-v.realVector k/Real.sqrt v.normSquared|≤1/131072 := by
    have hid : (value v.inverseLengthF32:ℝ)*v.realVector k-v.realVector k/Real.sqrt v.normSquared=
        (v.realVector k/Real.sqrt v.normSquared)*((value v.inverseLengthF32:ℝ)*Real.sqrt v.normSquared-1) := by
      field_simp
    rw [hid,abs_mul]
    exact (mul_le_mul hunit he (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hprod := normalized_component_product_bounds (value v.x:ℝ) (value v.y:ℝ) (value v.z:ℝ)
    (value v.inverseLengthF32:ℝ) (bulkRaw_scale_accuracy v hf hx hy hz hlo)
  have hmul (x : Bits) (hxf : exponent x<255) (hb : |(value x:ℝ)*(value v.inverseLengthF32:ℝ)|≤2) :
      |(value (mul x v.inverseLengthF32).bits:ℝ)-(value v.inverseLengthF32:ℝ)*(value x:ℝ)|≤3/16777216 := by
    have hbq : |value x*value v.inverseLengthF32|≤2 := by
      apply (Rat.cast_le (K := ℝ)).mp
      simpa only [Rat.cast_abs,Rat.cast_mul,Rat.cast_ofNat] using hb
    have hh := (mul_small_error x v.inverseLengthF32 2 hxf hi.1 (by norm_num) (by norm_num) hbq).2
    have hs : |value (mul x v.inverseLengthF32).bits-value x*value v.inverseLengthF32|≤(3:Rat)/16777216 := hh.trans (by norm_num)
    have hc := (Rat.cast_le (K := ℝ)).mpr hs
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,mul_comm] using hc
  have hrounded : |v.normalizeF32.realVector k-(value v.inverseLengthF32:ℝ)*v.realVector k|≤3/16777216 := by
    fin_cases k
    · exact hmul v.x hf.1 hprod.1
    · exact hmul v.y hf.2.1 hprod.2.1
    · exact hmul v.z hf.2.2 hprod.2.2
  have hdot : MtlxSpec.Transport.dot v.realVector v.realVector=v.normSquared := by simp [MtlxSpec.Transport.dot,BitVec3.realVector,BitVec3.normSquared,pow_two]
  change |v.normalizeF32.realVector k-v.realVector k/Real.sqrt (MtlxSpec.Transport.dot v.realVector v.realVector)|≤_
  rw [hdot]
  have h := abs_sub_le (v.normalizeF32.realVector k) ((value v.inverseLengthF32:ℝ)*v.realVector k) (v.realVector k/Real.sqrt v.normSquared)
  linarith
end MtlxSpec.Certified
