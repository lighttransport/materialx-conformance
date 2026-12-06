import MtlxSpec.FiniteBranchLaw

/-! Checked downward importance weights for a finite branch threshold.
Boundary thresholds are handled separately by the physical wrapper. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

structure BranchKernel where
  threshold : Nat
  reflectionWeight : Bits
  transmissionWeight : Bits

def interiorBranchKernel (reflection transmission : Bits) (threshold : Nat) : Option BranchKernel := do
  if 0<threshold ∧ threshold<16777216 then
    let r ← rangePoint reflection
    let t ← rangePoint transmission
    let p ← rangePoint (uniform24Bits threshold)
    let q ← rangePoint (uniform24Bits (16777216-threshold))
    let wr ← rangeDiv r p
    let wt ← rangeDiv t q
    if 0≤value wr.lower ∧ 0≤value wt.lower then
      some ⟨threshold,wr.lower,wt.lower⟩
    else none
  else none

theorem interiorBranchKernel_sound (reflection transmission : Bits) (threshold : Nat)
    (out : BranchKernel) (h : interiorBranchKernel reflection transmission threshold=some out) :
    out.threshold=threshold ∧ 0<threshold ∧ threshold<16777216 ∧
    exponent out.reflectionWeight<255 ∧ exponent out.transmissionWeight<255 ∧
    0≤(value out.reflectionWeight:ℝ) ∧ 0≤(value out.transmissionWeight:ℝ) ∧
    (threshold:ℝ)/(16777216:ℝ)*(value out.reflectionWeight:ℝ)+
      ((16777216-threshold:Nat):ℝ)/(16777216:ℝ)*(value out.transmissionWeight:ℝ)≤
      (value reflection:ℝ)+(value transmission:ℝ) := by
  unfold interiorBranchKernel at h
  split_ifs at h with hk
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨t,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨p,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨q,hq,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨wr,hwr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨wt,hwt,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hn
  cases Option.some.inj h
  have hkq : 0<16777216-threshold ∧ 16777216-threshold<16777216 := by omega
  have hpv : (value (uniform24Bits threshold):ℝ)=(threshold:ℝ)/16777216 := by
    rw [(uniform24Bits_spec threshold).2,Nat.mod_eq_of_lt hk.2];push_cast;rfl
  have hqv : (value (uniform24Bits (16777216-threshold)):ℝ)=((16777216-threshold:Nat):ℝ)/16777216 := by
    rw [(uniform24Bits_spec (16777216-threshold)).2,Nat.mod_eq_of_lt hkq.2];push_cast;rfl
  have hpos : (0:ℝ)<(value (uniform24Bits threshold):ℝ) := by rw [hpv];exact div_pos (by exact_mod_cast hk.1) (by norm_num)
  have hqpos : (0:ℝ)<(value (uniform24Bits (16777216-threshold)):ℝ) := by rw [hqv];exact div_pos (by exact_mod_cast hkq.1) (by norm_num)
  have hrd := (rangeDiv_sound r p wr (value reflection) (value (uniform24Bits threshold))
    (rangePoint_sound reflection r hr).2 (rangePoint_sound _ p hp).2 hwr).2
  have htd := (rangeDiv_sound t q wt (value transmission) (value (uniform24Bits (16777216-threshold)))
    (rangePoint_sound transmission t ht).2 (rangePoint_sound _ q hq).2 hwt).2
  have hb1 := (le_div_iff₀ hpos).mp hrd.2.1
  have hb2 := (le_div_iff₀ hqpos).mp htd.2.1
  rw [hpv] at hb1
  rw [hqv] at hb2
  refine ⟨rfl,hk.1,hk.2,hrd.1.1,htd.1.1,by exact_mod_cast hn.1,by exact_mod_cast hn.2,?_⟩
  nlinarith

theorem interiorBranchKernel_word_budget (reflection transmission : Bits) (threshold : Nat)
    (out : BranchKernel) (h : interiorBranchKernel reflection transmission threshold=some out) :
    (∑ word ∈ Finset.range 4294967296, branchWordResponse out.threshold
      (value out.reflectionWeight) (value out.transmissionWeight) (UInt32.ofNat word))/(4294967296:ℝ)≤
      (value reflection:ℝ)+(value transmission:ℝ) := by
  have hs := interiorBranchKernel_sound reflection transmission threshold out h
  rw [hs.1,branchWord_average threshold (by omega)]
  exact hs.2.2.2.2.2.2.2

end MtlxSpec.Certified
