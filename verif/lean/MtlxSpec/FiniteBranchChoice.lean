import MtlxSpec.FiniteBranchKernel

/-! A checked probability choice and exact boundary events for the two allocated
physical powers. Nonzero branches retain a positive grid probability. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def chooseBranchThreshold (reflection transmission : Bits) : Option Nat := do
  let r ← rangePoint reflection
  let t ← rangePoint transmission
  let total ← rangeAdd r t
  let ratio ← rangeDiv r total
  let index := (Int.ceil (value (clampUnitF32 ratio.lower)*16777216)).toNat
  some (min 16777215 (max 1 index))

theorem chooseBranchThreshold_bounds (reflection transmission : Bits) (k : Nat)
    (h : chooseBranchThreshold reflection transmission=some k) : 0<k ∧ k<16777216 := by
  unfold chooseBranchThreshold at h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨t,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨total,hs,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ratio,hq,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  omega

def finiteBranchKernel (reflection transmission : Bits) : Option BranchKernel := do
  let r ← rangePoint reflection
  let t ← rangePoint transmission
  if 0≤value reflection ∧ 0≤value transmission then
    if value reflection=0 then some ⟨0,0,transmission⟩
    else if value transmission=0 then some ⟨16777216,reflection,0⟩
    else
      let k ← chooseBranchThreshold reflection transmission
      interiorBranchKernel reflection transmission k
  else none

noncomputable def branchKernelExpected (out : BranchKernel) : ℝ :=
  (out.threshold:ℝ)/16777216*(value out.reflectionWeight:ℝ)+
    ((16777216-out.threshold:Nat):ℝ)/16777216*(value out.transmissionWeight:ℝ)

theorem finiteBranchKernel_sound (reflection transmission : Bits) (out : BranchKernel)
    (h : finiteBranchKernel reflection transmission=some out) :
    out.threshold≤16777216 ∧ exponent out.reflectionWeight<255 ∧ exponent out.transmissionWeight<255 ∧
    0≤(value out.reflectionWeight:ℝ) ∧ 0≤(value out.transmissionWeight:ℝ) ∧
    branchKernelExpected out≤(value reflection:ℝ)+(value transmission:ℝ) := by
  unfold finiteBranchKernel at h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨t,ht,h⟩ := bindSome_exists _ _ _ h
  have hzf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
  have hzv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
  split_ifs at h with hn hrz htz
  · cases Option.some.inj h
    refine ⟨by norm_num,hzf,(rangePoint_sound transmission t ht).1,?_,?_,?_⟩
    · simp only [hzv,Rat.cast_zero,le_refl]
    · exact_mod_cast hn.2
    · simp only [branchKernelExpected,hrz,hzv,Rat.cast_zero,Nat.cast_zero,zero_div,zero_mul,
        Nat.sub_zero,Nat.cast_ofNat,div_self (by norm_num : (16777216:ℝ)≠0),one_mul,zero_add]
      exact le_rfl
  · cases Option.some.inj h
    refine ⟨by norm_num,(rangePoint_sound reflection r hr).1,hzf,?_,?_,?_⟩
    · exact_mod_cast hn.1
    · simp only [hzv,Rat.cast_zero,le_refl]
    · simp only [branchKernelExpected,htz,hzv,Rat.cast_zero,Nat.cast_ofNat,div_self (by norm_num : (16777216:ℝ)≠0),
        one_mul,Nat.sub_self,Nat.cast_zero,zero_div,zero_mul,add_zero]
      exact le_rfl
  · obtain ⟨k,hk,h⟩ := bindSome_exists _ _ _ h
    have hs := interiorBranchKernel_sound reflection transmission k out h
    refine ⟨by omega,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1,hs.2.2.2.2.2.2.1,?_⟩
    unfold branchKernelExpected
    rw [hs.1]
    exact hs.2.2.2.2.2.2.2

theorem finiteBranchKernel_word_budget (reflection transmission : Bits) (out : BranchKernel)
    (h : finiteBranchKernel reflection transmission=some out) :
    (∑ word ∈ Finset.range 4294967296, branchWordResponse out.threshold
      (value out.reflectionWeight) (value out.transmissionWeight) (UInt32.ofNat word))/(4294967296:ℝ)≤
      (value reflection:ℝ)+(value transmission:ℝ) := by
  have hs := finiteBranchKernel_sound reflection transmission out h
  rw [branchWord_average out.threshold hs.1]
  exact hs.2.2.2.2.2

end MtlxSpec.Certified
