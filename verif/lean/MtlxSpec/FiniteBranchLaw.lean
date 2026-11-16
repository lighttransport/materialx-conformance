import MtlxSpec.FiniteBranchPower

/-! Finite threshold selection on the actual 24-bit word grid. This is a
counting law and makes no PRNG independence assertion. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem branchGrid_sum (count threshold : Nat) (h : threshold≤count) (r t : ℝ) :
    (∑ k ∈ Finset.range count, if k<threshold then r else t)=
      (threshold:ℝ)*r+((count-threshold:Nat):ℝ)*t := by
  have hn : count=threshold+(count-threshold) := by omega
  conv_lhs => rw [hn,Finset.sum_range_add]
  have hr : (∑ k ∈ Finset.range threshold, if k<threshold then r else t)=(threshold:ℝ)*r := by
    simp only [Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.mp hk)),
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have ht : (∑ k ∈ Finset.range (count-threshold), if threshold+k<threshold then r else t)=
      ((count-threshold:Nat):ℝ)*t := by
    simp only [show ∀ k:Nat, ¬threshold+k<threshold by omega,if_false,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [hr,ht]

def branchWordResponse (threshold : Nat) (r t : ℝ) (word : UInt32) : ℝ :=
  if word.toNat/256<threshold then r else t

theorem branchWord_average (threshold : Nat) (h : threshold≤16777216) (r t : ℝ) :
    (∑ word ∈ Finset.range 4294967296, branchWordResponse threshold r t (UInt32.ofNat word))/(4294967296:ℝ)=
      (threshold:ℝ)/(16777216:ℝ)*r+((16777216-threshold:Nat):ℝ)/(16777216:ℝ)*t := by
  have heq : (∑ word ∈ Finset.range 4294967296, branchWordResponse threshold r t (UInt32.ofNat word))=
      ∑ word ∈ Finset.range 4294967296, (if word/256<threshold then r else t) := by
    apply Finset.sum_congr rfl
    intro word hw
    simp [branchWordResponse,UInt32.toNat_ofNat,Nat.mod_eq_of_lt (Finset.mem_range.mp hw)]
  rw [heq]
  have hs := uniformWordBlock_sum 16777216 256 (by norm_num) (fun k => if k<threshold then r else t)
  norm_num only at hs
  rw [hs,branchGrid_sum 16777216 threshold h]
  ring

end MtlxSpec.Certified
