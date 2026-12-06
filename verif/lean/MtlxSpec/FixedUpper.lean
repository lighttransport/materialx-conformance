import MtlxSpec.DyadicPartition

/-! Integer-only upward conversion of a nonnegative 2^-48 upper sum. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def ceilDivNat (n d : Nat) : Nat := n/d+if n%d=0 then 0 else 1

theorem ceilDivNat_bounds (n d : Nat) (hd : 0 < d) :
    n ≤ ceilDivNat n d*d ∧ ceilDivNat n d*d < n+d := by
  have hm := Nat.div_add_mod n d
  rw [Nat.mul_comm d (n/d)] at hm
  have hr := Nat.mod_lt n hd
  unfold ceilDivNat
  split_ifs with hz <;> simp only [add_zero,add_mul,one_mul]
  · omega
  · omega

theorem ceilDivNat_le_of_lt (n d m : Nat) (hd : 0 < d) (h : n < m*d) :
    ceilDivNat n d ≤ m := by
  have hq := (Nat.div_lt_iff_lt_mul hd).mpr h
  unfold ceilDivNat
  split_ifs <;> omega

theorem normalEncoding_spec_carry (e sig : Nat) (he0 : 0 < e) (he1 : e < 254)
    (hs0 : 8388608 ≤ sig) (hs1 : sig ≤ 16777216) :
    exponent (normalEncoding e sig)<255 ∧
      value (normalEncoding e sig)=(sig:Rat)*pow2 ((e:Int)-150) := by
  by_cases hs : sig<16777216
  · have h := normalEncoding_spec e sig he0 (by omega) hs0 hs
    exact ⟨h.1.trans_lt (by omega),h.2⟩
  · have hz : sig=16777216 := by omega
    subst sig
    have heq : normalEncoding e 16777216=normalEncoding (e+1) 8388608 := by
      unfold normalEncoding
      apply congrArg (pack false)
      omega
    rw [heq]
    have h := normalEncoding_spec (e+1) 8388608 (by omega) (by omega) (by norm_num) (by norm_num)
    refine ⟨h.1.trans_lt (by omega),?_⟩
    rw [h.2]
    unfold pow2
    push_cast
    rw [show (e:Int)+1-150=((e:Int)-150)+1 by omega,zpow_add₀ (by norm_num : (2:Rat)≠0)]
    norm_num
    ring

def fixedUpperBits (n : Nat) : Bits :=
  if n=0 then 0 else
    let k := n.log2
    normalEncoding (79+k)
      (if k ≤ 23 then n*2^(23-k) else ceilDivNat n (2^(k-23)))

def fixedUpper (n : Nat) : Option Bits :=
  if n ≤ 281474976710656 then some (fixedUpperBits n) else none

theorem fixedUpperBits_sound (n : Nat) (hn : n ≤ 281474976710656) :
    exponent (fixedUpperBits n)<255 ∧ (n:Rat)/fixedScale ≤ value (fixedUpperBits n) := by
  by_cases hz : n=0
  · subst n
    norm_num [fixedUpperBits,exponent,magnitude,value,toRat,sign,magnitudeRat,fixedScale]
  let k := n.log2
  have hk0 : 2^k ≤ n := (Nat.le_log2 hz).mp le_rfl
  have hk1 : n < 2^(k+1) := (Nat.log2_lt hz).mp (by dsimp [k];omega)
  have hk48 : k ≤ 48 := by
    have h : n < 2^49 := by norm_num;omega
    have ht := (Nat.log2_lt hz).mpr h
    dsimp [k];omega
  by_cases hk : k ≤ 23
  · have hp0 : 2^k*2^(23-k)=(8388608:Nat) := by
      rw [← pow_add,show k+(23-k)=23 by omega];norm_num
    have hp1 : 2^(k+1)*2^(23-k)=(16777216:Nat) := by
      rw [← pow_add,show k+1+(23-k)=24 by omega];norm_num
    have hs0 : 8388608 ≤ n*2^(23-k) := by rw [← hp0];exact Nat.mul_le_mul_right _ hk0
    have hs1 : n*2^(23-k)<16777216 := by
      rw [← hp1];exact Nat.mul_lt_mul_of_pos_right hk1 (by positivity)
    have hs := normalEncoding_spec (79+k) (n*2^(23-k)) (by omega) (by omega) hs0 hs1
    have hbits : fixedUpperBits n=normalEncoding (79+k) (n*2^(23-k)) := by
      rw [fixedUpperBits,if_neg hz]
      change normalEncoding (79+k) (if k≤23 then n*2^(23-k) else ceilDivNat n (2^(k-23)))=_
      rw [if_pos hk]
    rw [hbits]
    refine ⟨hs.1.trans_lt (by omega),?_⟩
    rw [hs.2]
    have hp : (2:Rat)^(23-k)*pow2 (((79+k:Nat):Int)-150)=1/fixedScale := by
      calc
        _ = (2:Rat)^(((23-k:Nat):Int)+(((79+k:Nat):Int)-150)) := by
          rw [zpow_add₀ (by norm_num : (2:Rat)≠0),zpow_natCast];rfl
        _ = (2:Rat)^(-48:Int) := by congr 1;omega
        _ = _ := by norm_num [fixedScale]
    have hcast : ((n*2^(23-k):Nat):Rat)=(n:Rat)*(2:Rat)^(23-k) := by push_cast;rfl
    rw [hcast,mul_assoc,hp]
    exact le_of_eq (by ring)
  · have hd : 0 < (2:Nat)^(k-23) := by positivity
    have hp0 : 8388608*2^(k-23)=(2:Nat)^k := by
      rw [show (8388608:Nat)=2^23 by norm_num,← pow_add,show 23+(k-23)=k by omega]
    have hp1 : 16777216*2^(k-23)=(2:Nat)^(k+1) := by
      rw [show (16777216:Nat)=2^24 by norm_num,← pow_add,show 24+(k-23)=k+1 by omega]
    have hs0 : 8388608 ≤ ceilDivNat n (2^(k-23)) := by
      have hq : 8388608 ≤ n/2^(k-23) := (Nat.le_div_iff_mul_le hd).mpr (by rwa [hp0])
      unfold ceilDivNat
      split_ifs <;> omega
    have hs1 : ceilDivNat n (2^(k-23)) ≤ 16777216 :=
      ceilDivNat_le_of_lt n _ _ hd (by rwa [hp1])
    have hs := normalEncoding_spec_carry (79+k) (ceilDivNat n (2^(k-23))) (by omega) (by omega) hs0 hs1
    have hbits : fixedUpperBits n=normalEncoding (79+k) (ceilDivNat n (2^(k-23))) := by
      rw [fixedUpperBits,if_neg hz]
      change normalEncoding (79+k) (if k≤23 then n*2^(23-k) else ceilDivNat n (2^(k-23)))=_
      rw [if_neg hk]
    rw [hbits]
    refine ⟨hs.1,?_⟩
    rw [hs.2]
    have hp : pow2 (((79+k:Nat):Int)-150)=(2:Rat)^(k-23)/fixedScale := by
      unfold pow2
      have he : (((79+k:Nat):Int)-150)=((k-23:Nat):Int)-48 := by omega
      rw [he,zpow_sub₀ (by norm_num : (2:Rat)≠0),zpow_natCast]
      norm_num [fixedScale]
    rw [hp,← mul_div_assoc,div_le_div_iff_of_pos_right fixedScale_pos]
    have hb := (ceilDivNat_bounds n _ hd).1
    exact_mod_cast hb

theorem fixedUpper_sound (n : Nat) (out : Bits) (h : fixedUpper n=some out) :
    exponent out<255 ∧ (n:Rat)/fixedScale ≤ value out := by
  unfold fixedUpper at h
  split_ifs at h with hn
  cases Option.some.inj h
  exact fixedUpperBits_sound n hn

def FixedIntegralBounds.binary32Upper (b : FixedIntegralBounds) : Option Bits :=
  if 0 ≤ b.upper then fixedUpper b.upper.toNat else none

theorem FixedIntegralBounds.binary32Upper_sound (b : FixedIntegralBounds) (x : ℝ)
    (hb : b.toRational.Contains x) (out : Bits) (h : b.binary32Upper=some out) :
    exponent out<255 ∧ x ≤ (value out:ℝ) := by
  unfold FixedIntegralBounds.binary32Upper at h
  split_ifs at h with hn
  have hs := fixedUpper_sound b.upper.toNat out h
  have he : (b.upper.toNat:Rat)=(b.upper:Rat) := by
    exact_mod_cast (Int.toNat_of_nonneg hn)
  rw [he] at hs
  have hu : (fixedValue b.upper:ℝ) ≤ (value out:ℝ) := by
    unfold fixedValue
    exact_mod_cast hs.2
  exact ⟨hs.1,hb.2.trans hu⟩

end MtlxSpec.Certified
