import MtlxSpec.RoundedVectorLength

/-! Match v3_normalize's reciprocal-then-scale schedule, rather than replacing
it by componentwise division. Accepted local NDF vectors have positive length. -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

private theorem ofi : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]
private theorem lf : exponent (0x3f600000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem lv : value (0x3f600000:Bits)=7/8 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem uf : exponent (0x3f900000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem uv : value (0x3f900000:Bits)=9/8 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

def BitVec3.inverseLengthF32 (v : BitVec3) : Bits := (div oneBits v.lengthF32).bits

def BitVec3.scaleF32 (v : BitVec3) (factor : Bits) : BitVec3 :=
  ⟨(mul v.x factor).bits,(mul v.y factor).bits,(mul v.z factor).bits⟩

def BitVec3.normalizeF32 (v : BitVec3) : BitVec3 := v.scaleF32 v.inverseLengthF32

theorem nearUnit_inverse_properties (length : Bits) (hf : exponent length<255)
    (hl : |(value length:ℝ)-1|≤3/(524288:ℝ)) :
    exponent (div oneBits length).bits<255 ∧
    (7/8:Rat)≤value (div oneBits length).bits ∧ value (div oneBits length).bits≤9/8 ∧
    |(value (div oneBits length).bits:ℝ)-1/(value length:ℝ)|≤1/(4194304:ℝ) := by
  have hb := abs_le.mp hl
  have hpR : (0:ℝ)<(value length:ℝ) := by linarith
  have hp : 0<value length := by exact_mod_cast hpR
  have hlow : (8/9:Rat)≤value length := by
    have h : (8/9:ℝ)≤(value length:ℝ) := by linarith
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  have hhigh : value length≤(8/7:Rat) := by
    have h : (value length:ℝ)≤(8/7:ℝ) := by linarith
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  have hq0 : (7/8:Rat)≤1/value length := (le_div_iff₀ hp).mpr (by nlinarith)
  have hq1 : (1:Rat)/value length≤9/8 := (div_le_iff₀ hp).mpr (by nlinarith)
  rw [div_of_finite_nonzero oneBits length ofi hf (finite_isZero_false_of_value_ne length hf (ne_of_gt hp)),oneBits_value]
  have h := roundRat_between (1/value length) (sign oneBits != sign length) 0x3f600000 0x3f900000 lf uf
    (by rw [lv];exact hq0) (by rw [uv];exact hq1)
  have he := (roundRat_small_error (1/value length) 2 (sign oneBits != sign length) (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by positivity)];linarith)).2
  have he' : |value (roundRat (1/value length) (sign oneBits != sign length)).bits-1/value length|≤(1/4194304:Rat) :=
    he.trans (by norm_num)
  have heReal := (Rat.cast_le (K := ℝ)).2 he'
  simp only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at heReal
  exact ⟨h.1,by simpa only [lv] using h.2.1,by simpa only [uv] using h.2.2,heReal⟩

theorem normalize_component_error (x factor length : Bits) (bound : ℝ)
    (hx : exponent x<255) (hf : exponent factor<255)
    (htarget : |value x*value factor|≤2)
    (hfactor : |(value factor:ℝ)-1/(value length:ℝ)|≤1/(4194304:ℝ))
    (hbound : 0≤bound) (hxAbs : |(value x:ℝ)|≤bound) :
    exponent (mul x factor).bits<255 ∧
      |(value (mul x factor).bits:ℝ)-(value x:ℝ)/(value length:ℝ)|≤(1+bound)/(4194304:ℝ) := by
  have he := mul_small_error x factor 2 hx hf (by norm_num) (by norm_num) htarget
  have hsmall : |value (mul x factor).bits-value x*value factor|≤(1/4194304:Rat) := he.2.trans (by norm_num)
  have hsmallR := (Rat.cast_le (K := ℝ)).2 hsmall
  simp only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hsmallR
  have hproduct : |(value x:ℝ)*(value factor:ℝ)-(value x:ℝ)/(value length:ℝ)|≤bound/(4194304:ℝ) := by
    rw [show (value x:ℝ)*(value factor:ℝ)-(value x:ℝ)/(value length:ℝ)=
      (value x:ℝ)*((value factor:ℝ)-1/(value length:ℝ)) by ring,abs_mul]
    exact (mul_le_mul hxAbs hfactor (abs_nonneg _) hbound).trans_eq (by ring)
  have hid : (value (mul x factor).bits:ℝ)-(value x:ℝ)/(value length:ℝ)=
      ((value (mul x factor).bits:ℝ)-(value x:ℝ)*(value factor:ℝ))+
      ((value x:ℝ)*(value factor:ℝ)-(value x:ℝ)/(value length:ℝ)) := by ring
  refine ⟨he.1,?_⟩
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add hsmallR hproduct).trans_eq (by ring))

theorem rawVector_normalize_properties (v : BitVec3) (hf : v.Finite)
    (hx : |(value v.x:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ))
    (hy : |(value v.y:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ))
    (hz : 0≤value v.z ∧ value v.z≤1) (hn : |v.normSquared-1|≤11/(2097152:ℝ)) :
    v.normalizeF32.Finite ∧
    |(value v.normalizeF32.z:ℝ)-(value v.z:ℝ)|≤1/(131072:ℝ) ∧
    |v.normalizeF32.normSquared-1|≤1/(32768:ℝ) := by
  let length := v.lengthF32
  let factor := v.inverseLengthF32
  have hl := rawVector_length_properties v hf hx hy hz hn
  have hi := nearUnit_inverse_properties length hl.1 hl.2
  have hlb := abs_le.mp hl.2
  have hlPos : (0:ℝ)<(value length:ℝ) := by linarith
  have hlLow : (7/8:ℝ)≤(value length:ℝ) := by linarith
  have hzAbs : |(value v.z:ℝ)|≤1 := by
    rw [abs_of_nonneg (by exact_mod_cast hz.1)];exact_mod_cast hz.2
  have hiPos : 0≤value factor := (by norm_num : (0:Rat)≤7/8).trans hi.2.1
  have hiAbs : |value factor|≤(9/8:Rat) := by rw [abs_of_nonneg hiPos];exact hi.2.2.1
  have hxRat : |value v.x|≤(1+1/1048576+1/8388608:Rat) := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_abs,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using hx
  have hyRat : |value v.y|≤(1+1/1048576+1/8388608:Rat) := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_abs,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using hy
  have hzRat : |value v.z|≤(1:Rat) := by rw [abs_of_nonneg hz.1];exact hz.2
  have hxt : |value v.x*value factor|≤2 := by
    rw [abs_mul]
    exact (mul_le_mul hxRat hiAbs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hyt : |value v.y*value factor|≤2 := by
    rw [abs_mul]
    exact (mul_le_mul hyRat hiAbs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hzt : |value v.z*value factor|≤2 := by
    rw [abs_mul]
    exact (mul_le_mul hzRat hiAbs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have heX := normalize_component_error v.x factor length 2 hf.1 hi.1 hxt hi.2.2.2 (by norm_num) (hx.trans (by norm_num))
  have heY := normalize_component_error v.y factor length 2 hf.2.1 hi.1 hyt hi.2.2.2 (by norm_num) (hy.trans (by norm_num))
  have heZ := normalize_component_error v.z factor length 1 hf.2.2 hi.1 hzt hi.2.2.2 (by norm_num) hzAbs
  have hscaledFinite : v.normalizeF32.Finite := ⟨heX.1,heY.1,heZ.1⟩
  have hz0r : (0:ℝ)≤(value v.z:ℝ) := by exact_mod_cast hz.1
  have hz1r : (value v.z:ℝ)≤1 := by exact_mod_cast hz.2
  have hratioZ : |(value v.z:ℝ)/(value length:ℝ)-(value v.z:ℝ)|≤(8/7:ℝ)*(3/524288) := by
    rw [show (value v.z:ℝ)/(value length:ℝ)-(value v.z:ℝ)=
      (value v.z:ℝ)*(1-(value length:ℝ))/(value length:ℝ) by field_simp]
    rw [abs_div,abs_mul,abs_of_nonneg hz0r,abs_of_pos hlPos,abs_sub_comm 1 (value length:ℝ)]
    apply (div_le_iff₀ hlPos).mpr
    have hnum := mul_le_mul hz1r hl.2 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    nlinarith
  have hzClose : |(value v.normalizeF32.z:ℝ)-(value v.z:ℝ)|≤1/(131072:ℝ) := by
    have hid : (value v.normalizeF32.z:ℝ)-(value v.z:ℝ)=
        ((value v.normalizeF32.z:ℝ)-(value v.z:ℝ)/(value length:ℝ))+
        ((value v.z:ℝ)/(value length:ℝ)-(value v.z:ℝ)) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans ((add_le_add heZ.2 hratioZ).trans (by norm_num))
  have hrefX : |(value v.x:ℝ)/(value length:ℝ)|≤2 := by
    rw [abs_div,abs_of_pos hlPos]
    apply (div_le_iff₀ hlPos).mpr
    nlinarith
  have hrefY : |(value v.y:ℝ)/(value length:ℝ)|≤2 := by
    rw [abs_div,abs_of_pos hlPos]
    apply (div_le_iff₀ hlPos).mpr
    nlinarith
  have hrefZ : |(value v.z:ℝ)/(value length:ℝ)|≤2 := by
    rw [abs_div,abs_of_pos hlPos]
    apply (div_le_iff₀ hlPos).mpr
    nlinarith
  have hdot := rawVector_dot_error v hf hx hy hz
  have hq := rawVector_dot_near_one v hf hx hy hz hn
  have hsqr := nearUnit_sqrt_properties v.normSquaredF32 hq.1 hq.2
  have hqb := abs_le.mp hq.2
  have hq0 : (0:ℝ)≤(value v.normSquaredF32:ℝ) := by linarith
  have hrootHi : sqrt (value v.normSquaredF32:ℝ)≤2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hlengthSquare := VerifiedTrig.perturbed_square_error (value length:ℝ) (sqrt (value v.normSquaredF32:ℝ))
    (1/8388608) 2 (by norm_num) (by norm_num) hsqr.2.2
    (by rw [abs_of_nonneg (sqrt_nonneg _)];exact hrootHi)
  rw [sq_sqrt hq0] at hlengthSquare
  have hlengthSquare' : |(value length:ℝ)^2-(value v.normSquaredF32:ℝ)|≤1/(1048576:ℝ) :=
    hlengthSquare.trans (by norm_num)
  have hnLength : |v.normSquared-(value length:ℝ)^2|≤13/(4194304:ℝ) := by
    have hid : v.normSquared-(value length:ℝ)^2=
        (v.normSquared-(value v.normSquaredF32:ℝ))+((value v.normSquaredF32:ℝ)-(value length:ℝ)^2) := by ring
    rw [hid]
    have hd := hdot.2.2.2
    rw [abs_sub_comm] at hd hlengthSquare'
    exact (abs_add_le _ _).trans ((add_le_add hd hlengthSquare').trans (by norm_num))
  have hrefNorm : |((value v.x:ℝ)/(value length:ℝ))^2+((value v.y:ℝ)/(value length:ℝ))^2+
      ((value v.z:ℝ)/(value length:ℝ))^2-1|≤1/(131072:ℝ) := by
    have hid : ((value v.x:ℝ)/(value length:ℝ))^2+((value v.y:ℝ)/(value length:ℝ))^2+
        ((value v.z:ℝ)/(value length:ℝ))^2-1=(v.normSquared-(value length:ℝ)^2)/(value length:ℝ)^2 := by
      unfold BitVec3.normSquared
      field_simp
    rw [hid,abs_div,abs_of_nonneg (sq_nonneg (value length:ℝ))]
    apply (div_le_iff₀ (sq_pos_of_pos hlPos)).mpr
    have hden : (49/64:ℝ)≤(value length:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlLow) (show 0≤(value length:ℝ)+7/8 by linarith)]
    nlinarith
  have heX' : |(value v.normalizeF32.x:ℝ)-(value v.x:ℝ)/(value length:ℝ)|≤1/(1048576:ℝ) := heX.2.trans (by norm_num)
  have heY' : |(value v.normalizeF32.y:ℝ)-(value v.y:ℝ)/(value length:ℝ)|≤1/(1048576:ℝ) := heY.2.trans (by norm_num)
  have heZ' : |(value v.normalizeF32.z:ℝ)-(value v.z:ℝ)/(value length:ℝ)|≤1/(1048576:ℝ) := heZ.2.trans (by norm_num)
  have hxSquare := VerifiedTrig.perturbed_square_error (value v.normalizeF32.x:ℝ) ((value v.x:ℝ)/(value length:ℝ))
    (1/1048576) 2 (by norm_num) (by norm_num) heX' hrefX
  have hySquare := VerifiedTrig.perturbed_square_error (value v.normalizeF32.y:ℝ) ((value v.y:ℝ)/(value length:ℝ))
    (1/1048576) 2 (by norm_num) (by norm_num) heY' hrefY
  have hzSquare := VerifiedTrig.perturbed_square_error (value v.normalizeF32.z:ℝ) ((value v.z:ℝ)/(value length:ℝ))
    (1/1048576) 2 (by norm_num) (by norm_num) heZ' hrefZ
  have hnClose : |v.normalizeF32.normSquared-1|≤1/(32768:ℝ) := by
    have hid : v.normalizeF32.normSquared-1=
        (((value v.normalizeF32.x:ℝ)^2-((value v.x:ℝ)/(value length:ℝ))^2)+
         ((value v.normalizeF32.y:ℝ)^2-((value v.y:ℝ)/(value length:ℝ))^2)+
         ((value v.normalizeF32.z:ℝ)^2-((value v.z:ℝ)/(value length:ℝ))^2))+
        (((value v.x:ℝ)/(value length:ℝ))^2+((value v.y:ℝ)/(value length:ℝ))^2+
         ((value v.z:ℝ)/(value length:ℝ))^2-1) := by unfold BitVec3.normSquared;ring
    rw [hid]
    have h1 := abs_add_le ((value v.normalizeF32.x:ℝ)^2-((value v.x:ℝ)/(value length:ℝ))^2)
      ((value v.normalizeF32.y:ℝ)^2-((value v.y:ℝ)/(value length:ℝ))^2)
    have h2 := abs_add_le
      (((value v.normalizeF32.x:ℝ)^2-((value v.x:ℝ)/(value length:ℝ))^2)+((value v.normalizeF32.y:ℝ)^2-((value v.y:ℝ)/(value length:ℝ))^2))
      ((value v.normalizeF32.z:ℝ)^2-((value v.z:ℝ)/(value length:ℝ))^2)
    have h3 := abs_add_le
      (((value v.normalizeF32.x:ℝ)^2-((value v.x:ℝ)/(value length:ℝ))^2)+((value v.normalizeF32.y:ℝ)^2-((value v.y:ℝ)/(value length:ℝ))^2)+((value v.normalizeF32.z:ℝ)^2-((value v.z:ℝ)/(value length:ℝ))^2))
      (((value v.x:ℝ)/(value length:ℝ))^2+((value v.y:ℝ)/(value length:ℝ))^2+((value v.z:ℝ)/(value length:ℝ))^2-1)
    linarith
  exact ⟨hscaledFinite,hzClose,hnClose⟩

end MtlxSpec.Certified
