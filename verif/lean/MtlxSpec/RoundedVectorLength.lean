import MtlxSpec.RoundedVectorNorm

/-! The actual rounded square root of the dot product is bounded away from
zero. Its error is derived from the correlated norm and finite sqrt bounds. -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def BitVec3.lengthF32 (v : BitVec3) : Bits := (Binary32.sqrt v.normSquaredF32).bits

theorem nearUnit_sqrt_properties (q : Bits) (hf : exponent q<255)
    (hq : |(value q:ℝ)-1|≤1/(131072:ℝ)) :
    exponent (Binary32.sqrt q).bits<255 ∧
      |(value (Binary32.sqrt q).bits:ℝ)-1|≤3/(524288:ℝ) ∧
      |(value (Binary32.sqrt q).bits:ℝ)-sqrt (value q:ℝ)|≤1/(8388608:ℝ) := by
  have hqb := abs_le.mp hq
  have hqPosR : (0:ℝ)<(value q:ℝ) := by linarith
  have hqPos : 0<value q := by exact_mod_cast hqPosR
  have hz := finite_isZero_false_of_value_ne q hf (ne_of_gt hqPos)
  have hs : sign q=false := by
    by_contra hs
    have hs' : sign q=true := by cases h : sign q <;> simp_all
    have hv := finite_value_sign q hf
    simp only [hs',ite_true] at hv
    linarith [magnitudeRat_nonneg (magnitude q)]
  have hfinite := (sqrt_positive_finite_normal q hf hs hz).2
  have hroot0 := sqrt_nonneg (value q:ℝ)
  have hrootlo : (1/2:ℝ)≤sqrt (value q:ℝ) := le_sqrt_of_sq_le (by linarith [hqb.1])
  have hroothi : sqrt (value q:ℝ)≤2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [hqb.2]⟩
  have hrootSquare := sq_sqrt hqPosR.le
  have hprod : |sqrt (value q:ℝ)-1| * (sqrt (value q:ℝ)+1)=|(value q:ℝ)-1| := by
    rw [← abs_of_nonneg (by linarith : 0≤sqrt (value q:ℝ)+1),← abs_mul]
    congr 1
    nlinarith
  have hrootError : |sqrt (value q:ℝ)-1|≤(2/3:ℝ)*(1/131072) := by
    have h := mul_nonneg (abs_nonneg (sqrt (value q:ℝ)-1))
      (show 0≤sqrt (value q:ℝ)+1-3/2 by linarith)
    nlinarith
  have hround := sqrt_positive_relative_error q hf hs hz
  rw [show (2:ℝ)^(-24:Int)=1/16777216 by norm_num] at hround
  have hround' : |(value (Binary32.sqrt q).bits:ℝ)-sqrt (value q:ℝ)|≤1/(8388608:ℝ) :=
    hround.trans (by nlinarith)
  have hid : (value (Binary32.sqrt q).bits:ℝ)-1=
      ((value (Binary32.sqrt q).bits:ℝ)-sqrt (value q:ℝ))+(sqrt (value q:ℝ)-1) := by ring
  refine ⟨hfinite,?_,hround'⟩
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add hround' hrootError).trans (by norm_num))

theorem rawVector_length_properties (v : BitVec3) (hf : v.Finite)
    (hx : |(value v.x:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ))
    (hy : |(value v.y:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ))
    (hz : 0≤value v.z ∧ value v.z≤1) (hn : |v.normSquared-1|≤11/(2097152:ℝ)) :
    exponent v.lengthF32<255 ∧ |(value v.lengthF32:ℝ)-1|≤3/(524288:ℝ) := by
  have hq := rawVector_dot_near_one v hf hx hy hz hn
  exact ⟨(nearUnit_sqrt_properties _ hq.1 hq.2).1,(nearUnit_sqrt_properties _ hq.1 hq.2).2.1⟩

end MtlxSpec.Certified
