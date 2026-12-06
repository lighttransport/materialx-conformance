import MtlxSpec.FixedIntegralBounds

/-! Exact binary32 endpoint schedule and analytic caps for uniform dyadic cells. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000

def normalEncoding (e sig : Nat) : Bits := pack false (e*8388608+(sig-8388608))

theorem normalEncoding_spec (e sig : Nat) (he0 : 0 < e) (he1 : e < 255)
    (hs0 : 8388608 ≤ sig) (hs1 : sig < 16777216) :
    exponent (normalEncoding e sig)=e ∧
      value (normalEncoding e sig)=(sig:Rat)*pow2 ((e:Int)-150) := by
  have hm : e*8388608+(sig-8388608) ≤ maxFinite := by unfold maxFinite;omega
  have he : (e*8388608+(sig-8388608))/8388608=e := by omega
  have hf : (e*8388608+(sig-8388608))%8388608=sig-8388608 := by omega
  have hb : e*8388608+(sig-8388608)<2147483648 := by unfold maxFinite at hm;omega
  constructor
  · simp only [normalEncoding,exponent,magnitude_pack false _ hb,he]
  · rw [normalEncoding,value_pack false _ hm]
    simp only [Bool.false_eq_true,ite_false,magnitudeRat,he,hf,if_neg (by omega : e≠0)]
    rw [show 8388608+(sig-8388608)=sig by omega]

def dyadicBits (i depth : Nat) : Bits :=
  if i=0 then 0 else
    normalEncoding (127+i.log2-depth) (i*2^(23-i.log2))

theorem dyadicBits_spec (i depth : Nat) (hd : depth ≤ 23) (hi : i ≤ 2^depth) :
    exponent (dyadicBits i depth)<255 ∧ value (dyadicBits i depth)=(i:Rat)/(2:Rat)^depth := by
  by_cases hz : i=0
  · subst i
    norm_num [dyadicBits,exponent,magnitude,value,toRat,sign,magnitudeRat]
  let k := i.log2
  have hk0 : 2^k ≤ i := (Nat.le_log2 hz).mp le_rfl
  have hk1 : i < 2^(k+1) := (Nat.log2_lt hz).mp (by dsimp [k];omega)
  have hkd : k ≤ depth := by
    have hnext : i < 2^(depth+1) := by
      rw [pow_succ]
      have hp : 0 < 2^depth := by positivity
      omega
    have ht := (Nat.log2_lt hz).mpr hnext
    dsimp [k];omega
  have hk : k ≤ 23 := hkd.trans hd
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


def dyadicCellCap (i depth : Nat) : Nat := (2*i+1)*2^(48-2*depth)

theorem dyadicCellCap_scale (depth : Nat) (hd : depth ≤ 23) :
    (2:Nat)^(2*depth)*2^(48-2*depth)=281474976710656 := by
  rw [← pow_add,show 2*depth+(48-2*depth)=48 by omega]
  norm_num

theorem dyadicCellCap_bounds (i depth : Nat) (hd : depth ≤ 23) (hi : i < 2^depth) :
    0 < dyadicCellCap i depth ∧ dyadicCellCap i depth ≤ 281474976710656 := by
  have hn : 1 ≤ (2:Nat)^depth := by
    have hp : 0 < (2:Nat)^depth := by positivity
    omega
  have hi2 : 2*i+1 ≤ (2^depth)^2 := by nlinarith [sq_nonneg ((2^depth:Nat)-1)]
  have hp : (2^depth)^2=2^(2*depth) := by rw [← pow_mul];congr 1;omega
  rw [hp] at hi2
  constructor
  · unfold dyadicCellCap;positivity
  · unfold dyadicCellCap
    calc
      _ ≤ 2^(2*depth)*2^(48-2*depth) := Nat.mul_le_mul_right _ hi2
      _ = _ := dyadicCellCap_scale depth hd

theorem dyadicCellCap_mass (i depth : Nat) (hd : depth ≤ 23) :
    fixedValue (dyadicCellCap i depth:Int)=
      (((i+1:Nat):Rat)/(2:Rat)^depth)^2-((i:Rat)/(2:Rat)^depth)^2 := by
  have hp : (2:Rat)^(2*depth)*(2:Rat)^(48-2*depth)=281474976710656 := by
    exact_mod_cast dyadicCellCap_scale depth hd
  have hpow : (2:Rat)^(2*depth)=((2:Rat)^depth)^2 := by
    rw [mul_comm 2 depth,pow_mul]
  unfold fixedValue dyadicCellCap fixedScale
  push_cast
  rw [← hp,hpow]
  field_simp
  ring

theorem dyadicCellCap_sum (n depth : Nat) :
    ∑ i ∈ Finset.range n, dyadicCellCap i depth=n^2*2^(48-2*depth) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    unfold dyadicCellCap
    ring

theorem dyadicCellCap_full_sum (depth : Nat) (hd : depth ≤ 23) :
    ∑ i ∈ Finset.range (2^depth), dyadicCellCap i depth=281474976710656 := by
  rw [dyadicCellCap_sum,← pow_mul,show depth*2=2*depth by omega]
  exact dyadicCellCap_scale depth hd

end MtlxSpec.Certified
