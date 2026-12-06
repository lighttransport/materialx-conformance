import MtlxSpec.VndfNormalizeFinite

/-! Relative error in the bulk raw-vector squared length, including underflow.
SPEC: MaterialX.PBRSpec.md L319-350 -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem zf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
private theorem zv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
private theorem f64 : exponent (0x42800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem v64 : value (0x42800000:Bits)=64 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem f128 : exponent (0x43000000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem v128 : value (0x43000000:Bits)=128 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem hmax : (256:Rat)<magnitudeRat maxFinite+pow2 103 := by norm_num [magnitudeRat,maxFinite,pow2]

private theorem square_relative (x : Bits) (hf : exponent x<255) (hb : |value x|≤8) :
    (exponent (mul x x).bits<255 ∧ 0≤value (mul x x).bits ∧ value (mul x x).bits≤64) ∧
    |value (mul x x).bits-value x*value x|≤(value x*value x)/16777216+1/(2:Rat)^150 := by
  have hq : 0≤value x*value x ∧ value x*value x≤64 := by
    rcases abs_le.mp hb with ⟨hl,hu⟩
    constructor <;> nlinarith
  have he := mul_global_error x x hf hf (by rw [abs_of_nonneg hq.1];exact hq.2.trans_lt (by linarith [hmax]))
  have hr : exponent (mul x x).bits<255 ∧ 0≤value (mul x x).bits ∧ value (mul x x).bits≤64 := by
    rw [mul_of_finite x x hf hf]
    have h := roundRat_between (value x*value x) (sign x != sign x) 0 0x42800000 zf f64
      (by rw [zv];exact hq.1) (by rw [v64];exact hq.2)
    simpa only [zv,v64] using h
  refine ⟨hr,?_⟩
  rw [abs_of_nonneg hq.1] at he
  convert he.2 using 1
  all_goals norm_num [pow2]
  all_goals ring

theorem bulkRaw_norm_relative (v : BitVec3) (hf : v.Finite)
    (hx : |value v.x|≤8) (hy : |value v.y|≤8) (hz : |value v.z|≤8)
    (hlo : (1:Rat)/2097152≤value v.z) :
    |value v.normSquaredF32-(value v.x*value v.x+value v.y*value v.y+value v.z*value v.z)|≤
      (value v.x*value v.x+value v.y*value v.y+value v.z*value v.z)/1048576 := by
  have sx := square_relative v.x hf.1 hx
  have sy := square_relative v.y hf.2.1 hy
  have sz := square_relative v.z hf.2.2 hz
  let xy := (add (mul v.x v.x).bits (mul v.y v.y).bits).bits
  have hxy : exponent xy<255 ∧ 0≤value xy ∧ value xy≤128 := by
    dsimp only [xy]
    rw [add_of_finite _ _ sx.1.1 sy.1.1]
    have h := roundRat_between (value (mul v.x v.x).bits+value (mul v.y v.y).bits)
      (sign (mul v.x v.x).bits && sign (mul v.y v.y).bits) 0 0x43000000 zf f128
      (by rw [zv];linarith [sx.1.2.1,sy.1.2.1]) (by rw [v128];linarith [sx.1.2.2,sy.1.2.2])
    simpa only [zv,v128] using h
  have exy := (add_global_error (mul v.x v.x).bits (mul v.y v.y).bits sx.1.1 sy.1.1
    (by rw [abs_of_nonneg (by linarith [sx.1.2.1,sy.1.2.1])];linarith [sx.1.2.2,sy.1.2.2,hmax])).2
  have eq := (add_global_error xy (mul v.z v.z).bits hxy.1 sz.1.1
    (by rw [abs_of_nonneg (by linarith [hxy.2.1,sz.1.2.1])];linarith [hxy.2.2,sz.1.2.2,hmax])).2
  have hposXY : 0≤value (mul v.x v.x).bits+value (mul v.y v.y).bits := by linarith [sx.1.2.1,sy.1.2.1]
  rw [abs_of_nonneg hposXY] at exy
  have hposQ : 0≤value xy+value (mul v.z v.z).bits := by linarith [hxy.2.1,sz.1.2.1]
  rw [abs_of_nonneg hposQ] at eq
  have exyr : |value xy-(value (mul v.x v.x).bits+value (mul v.y v.y).bits)|≤
      (value (mul v.x v.x).bits+value (mul v.y v.y).bits)/16777216+1/(2:Rat)^150 := by
    convert exy using 1
    all_goals norm_num [pow2]
    all_goals ring
  have eqr : |value v.normSquaredF32-(value xy+value (mul v.z v.z).bits)|≤
      (value xy+value (mul v.z v.z).bits)/16777216+1/(2:Rat)^150 := by
    change |value (add xy (mul v.z v.z).bits).bits-(value xy+value (mul v.z v.z).bits)|≤_
    convert eq using 1
    all_goals norm_num [pow2]
    all_goals ring
  have hS : (1:Rat)/4398046511104≤value v.x*value v.x+value v.y*value v.y+value v.z*value v.z := by
    nlinarith [mul_self_nonneg (value v.x),mul_self_nonneg (value v.y)]
  rcases abs_le.mp sx.2 with ⟨sxL,sxU⟩
  rcases abs_le.mp sy.2 with ⟨syL,syU⟩
  rcases abs_le.mp sz.2 with ⟨szL,szU⟩
  rcases abs_le.mp exyr with ⟨xyL,xyU⟩
  rcases abs_le.mp eqr with ⟨qL,qU⟩
  apply abs_le.mpr
  constructor <;> linarith
end MtlxSpec.Certified
