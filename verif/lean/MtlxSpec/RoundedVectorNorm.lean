import MtlxSpec.FinitePolarVector

/-! The actual ordered binary32 dot product of a local half vector stays
strictly positive and near one, including every product/add rounding. -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

private theorem zf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
private theorem zv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
private theorem tf : exponent (0x40000000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem tv : value (0x40000000:Bits)=2 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem ff : exponent (0x40800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem fv : value (0x40800000:Bits)=4 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem ef : exponent (0x41000000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem ev : value (0x41000000:Bits)=8 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

private theorem square_round_two (x : Bits) (hf : exponent x<255) (hx : value x*value x≤2) :
    exponent (mul x x).bits<255 ∧ 0≤value (mul x x).bits ∧ value (mul x x).bits≤2 := by
  rw [mul_of_finite x x hf hf]
  have h := roundRat_between (value x*value x) (sign x != sign x) 0 0x40000000 zf tf
    (by rw [zv];exact mul_self_nonneg _) (by rw [tv];exact hx)
  simpa only [zv,tv] using h

private theorem abs_five (a b c d e : Rat) :
    |a+b+c+d+e|≤|a|+|b|+|c|+|d|+|e| := by
  have h1 := abs_add_le a b
  have h2 := abs_add_le (a+b) c
  have h3 := abs_add_le (a+b+c) d
  have h4 := abs_add_le (a+b+c+d) e
  linarith

def BitVec3.normSquaredF32 (v : BitVec3) : Bits :=
  (add (add (mul v.x v.x).bits (mul v.y v.y).bits).bits (mul v.z v.z).bits).bits

theorem rawVector_dot_error (v : BitVec3) (hf : v.Finite)
    (hx : |(value v.x:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ))
    (hy : |(value v.y:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ))
    (hz : 0≤value v.z ∧ value v.z≤1) :
    exponent v.normSquaredF32<255 ∧ 0≤value v.normSquaredF32 ∧ value v.normSquaredF32≤8 ∧
      |(value v.normSquaredF32:ℝ)-v.normSquared|≤9/(4194304:ℝ) := by
  have hx2r : (value v.x:ℝ)^2≤2 := by
    have h := mul_nonneg (sub_nonneg.mpr hx)
      (show 0≤1+1/(1048576:ℝ)+1/(8388608:ℝ)+|(value v.x:ℝ)| by positivity)
    nlinarith [sq_abs (value v.x:ℝ)]
  have hy2r : (value v.y:ℝ)^2≤2 := by
    have h := mul_nonneg (sub_nonneg.mpr hy)
      (show 0≤1+1/(1048576:ℝ)+1/(8388608:ℝ)+|(value v.y:ℝ)| by positivity)
    nlinarith [sq_abs (value v.y:ℝ)]
  have hx2 : value v.x*value v.x≤2 := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_mul,Rat.cast_ofNat,pow_two] using hx2r
  have hy2 : value v.y*value v.y≤2 := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_mul,Rat.cast_ofNat,pow_two] using hy2r
  have hz2 : value v.z*value v.z≤2 := by nlinarith [hz.1,hz.2]
  let xx := (mul v.x v.x).bits
  let yy := (mul v.y v.y).bits
  let zz := (mul v.z v.z).bits
  let xy := (add xx yy).bits
  let total := (add xy zz).bits
  have hxx := square_round_two v.x hf.1 hx2
  have hyy := square_round_two v.y hf.2.1 hy2
  have hzz := square_round_two v.z hf.2.2 hz2
  have hxy : exponent xy<255 ∧ 0≤value xy ∧ value xy≤4 := by
    dsimp only [xy]
    rw [add_of_finite xx yy hxx.1 hyy.1]
    have h := roundRat_between (value xx+value yy) (sign xx && sign yy) 0 0x40800000 zf ff
      (by rw [zv];linarith [hxx.2.1,hyy.2.1]) (by rw [fv];linarith [hxx.2.2,hyy.2.2])
    simpa only [zv,fv] using h
  have htotal : exponent total<255 ∧ 0≤value total ∧ value total≤8 := by
    dsimp only [total]
    rw [add_of_finite xy zz hxy.1 hzz.1]
    have h := roundRat_between (value xy+value zz) (sign xy && sign zz) 0 0x41000000 zf ef
      (by rw [zv];linarith [hxy.2.1,hzz.2.1]) (by rw [ev];linarith [hxy.2.2,hzz.2.2])
    simpa only [zv,ev] using h
  have hxe : |value xx-value v.x*value v.x|≤(1/4194304:Rat) :=
    (mul_small_error _ _ 2 hf.1 hf.1 (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg (mul_self_nonneg _)];exact hx2)).2.trans (by norm_num)
  have hye : |value yy-value v.y*value v.y|≤(1/4194304:Rat) :=
    (mul_small_error _ _ 2 hf.2.1 hf.2.1 (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg (mul_self_nonneg _)];exact hy2)).2.trans (by norm_num)
  have hze : |value zz-value v.z*value v.z|≤(1/4194304:Rat) :=
    (mul_small_error _ _ 2 hf.2.2 hf.2.2 (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg (mul_self_nonneg _)];exact hz2)).2.trans (by norm_num)
  have hxye : |value xy-(value xx+value yy)|≤(1/2097152:Rat) := by
    have h := (roundRat_small_error (value xx+value yy) 4 (sign xx && sign yy) (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg (by linarith [hxx.2.1,hyy.2.1])];linarith [hxx.2.2,hyy.2.2])).2
    rw [← add_of_finite xx yy hxx.1 hyy.1] at h
    exact h.trans (by norm_num)
  have hte : |value total-(value xy+value zz)|≤(1/1048576:Rat) := by
    have h := (roundRat_small_error (value xy+value zz) 6 (sign xy && sign zz) (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg (by linarith [hxy.2.1,hzz.2.1])];linarith [hxy.2.2,hzz.2.2])).2
    rw [← add_of_finite xy zz hxy.1 hzz.1] at h
    exact h.trans (by norm_num)
  have he : |value total-(value v.x^2+value v.y^2+value v.z^2)|≤(9/4194304:Rat) := by
    have hid : value total-(value v.x^2+value v.y^2+value v.z^2)=
        (value total-(value xy+value zz))+(value xy-(value xx+value yy))+
        (value xx-value v.x*value v.x)+(value yy-value v.y*value v.y)+(value zz-value v.z*value v.z) := by ring
    rw [hid]
    exact (abs_five _ _ _ _ _).trans (by linarith)
  have heReal := (Rat.cast_le (K := ℝ)).2 he
  simp only [Rat.cast_abs,Rat.cast_sub,Rat.cast_add,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] at heReal
  exact ⟨htotal.1,htotal.2.1,htotal.2.2,heReal⟩

theorem rawVector_dot_near_one (v : BitVec3) (hf : v.Finite)
    (hx : |(value v.x:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ))
    (hy : |(value v.y:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ))
    (hz : 0≤value v.z ∧ value v.z≤1) (hn : |v.normSquared-1|≤11/(2097152:ℝ)) :
    exponent v.normSquaredF32<255 ∧ |(value v.normSquaredF32:ℝ)-1|≤1/(131072:ℝ) := by
  have h := rawVector_dot_error v hf hx hy hz
  have hid : (value v.normSquaredF32:ℝ)-1=((value v.normSquaredF32:ℝ)-v.normSquared)+(v.normSquared-1) := by ring
  refine ⟨h.1,?_⟩
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add h.2.2.2 hn).trans (by norm_num))

end MtlxSpec.Certified
