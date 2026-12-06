import MtlxSpec.NdfUniformTransport

/-! Exact encodings for the 24-bit grid used by pcg32_f. This describes the
word-to-float map, not a probabilistic independence claim about PCG state. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem dyadicBits_spec_24 (i depth : Nat) (hd : depth ≤ 24) (hsmall : i<16777216) :
    exponent (dyadicBits i depth)<255 ∧ value (dyadicBits i depth)=(i:Rat)/(2:Rat)^depth := by
  by_cases hz : i=0
  · subst i
    norm_num [dyadicBits,exponent,magnitude,value,toRat,sign,magnitudeRat]
  let k := i.log2
  have hk0 : 2^k ≤ i := (Nat.le_log2 hz).mp le_rfl
  have hk1 : i < 2^(k+1) := (Nat.log2_lt hz).mp (by dsimp [k];omega)
  have hk : k ≤ 23 := by
    have ht := (Nat.log2_lt hz).mpr (show i<2^24 by norm_num at *;exact hsmall)
    dsimp [k];omega
  have hscale : 2^k*2^(23-k)=(8388608:Nat) := by rw [← pow_add,show k+(23-k)=23 by omega];norm_num
  have hscale1 : 2^(k+1)*2^(23-k)=(16777216:Nat) := by
    rw [← pow_add,show k+1+(23-k)=24 by omega];norm_num
  have hs0 : 8388608 ≤ i*2^(23-k) := by
    rw [← hscale];exact Nat.mul_le_mul_right _ hk0
  have hs1 : i*2^(23-k)<16777216 := by
    rw [← hscale1];exact Nat.mul_lt_mul_of_pos_right hk1 (by positivity)
  have he0 : 0 < 127+k-depth := by omega
  have he1 : 127+k-depth < 255 := by omega
  have hs := normalEncoding_spec (127+k-depth) (i*2^(23-k)) he0 he1 hs0 hs1
  simp only [dyadicBits,if_neg hz]
  refine ⟨hs.1.trans_lt he1,?_⟩
  rw [hs.2]
  have hp : (2:Rat)^(23-k)*pow2 (((127+k-depth:Nat):Int)-150)=1/(2:Rat)^depth := by
    calc
      _ = (2:Rat)^(((23-k:Nat):Int)+(((127+k-depth:Nat):Int)-150)) := by
        rw [zpow_add₀ (by norm_num : (2:Rat)≠0),zpow_natCast];rfl
      _ = (2:Rat)^(-(depth:Int)) := by congr 1;omega
      _ = _ := by simp
  push_cast
  rw [mul_assoc,hp]
  ring

def uniform24Bits (index : Nat) : Bits := dyadicBits (index%16777216) 24

theorem uniform24Bits_spec (index : Nat) :
    exponent (uniform24Bits index)<255 ∧
    value (uniform24Bits index)=((index%16777216:Nat):Rat)/16777216 := by
  have hi : index%16777216<16777216 := Nat.mod_lt _ (by norm_num)
  have h := dyadicBits_spec_24 (index%16777216) 24 (by norm_num) hi
  simpa only [uniform24Bits,show (2:Rat)^24=16777216 by norm_num] using h

theorem uniform24Bits_range (index : Nat) :
    0≤value (uniform24Bits index) ∧ value (uniform24Bits index)<1 := by
  rw [(uniform24Bits_spec index).2]
  have hi : index%16777216<16777216 := Nat.mod_lt _ (by norm_num)
  constructor
  · positivity
  · rw [div_lt_one (by norm_num : (0:Rat)<16777216)]
    exact_mod_cast hi

theorem integer24Bits_spec (index : Nat) (hi : index<16777216) :
    exponent (dyadicBits index 0)<255 ∧ value (dyadicBits index 0)=(index:Rat) := by
  simpa only [pow_zero,div_one] using dyadicBits_spec_24 index 0 (by norm_num) hi

def pcgUniform24Bits (word : UInt32) : Bits := uniform24Bits (word.toNat/256)

theorem pcgUniform24Bits_spec (word : UInt32) :
    exponent (pcgUniform24Bits word)<255 ∧
    value (pcgUniform24Bits word)=((word.toNat/256:Nat):Rat)/16777216 := by
  have h : word.toNat/256<16777216 := by have := word.toNat_lt;omega
  simpa only [pcgUniform24Bits,Nat.mod_eq_of_lt h] using uniform24Bits_spec (word.toNat/256)

end MtlxSpec.Certified
