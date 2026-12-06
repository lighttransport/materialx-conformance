import MtlxSpec.Ndf24JointFactor

/-! Uniform 32-bit words induce the uniform 24-bit grid: each index has exactly
256 low-byte variants. This is a finite counting law, not PCG independence. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem uniformWordBlock_sum (blocks width : Nat) (hw : 0<width) (response : Nat → ℝ) :
    (∑ word ∈ Finset.range (blocks*width), response (word/width))=
      (width:ℝ)*(∑ k ∈ Finset.range blocks, response k) := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]
    have hsum : (∑ j ∈ Finset.range width, response ((blocks*width+j)/width))=(width:ℝ)*response blocks := by
      have heq : (∑ j ∈ Finset.range width, response ((blocks*width+j)/width))=
          ∑ _j ∈ Finset.range width, response blocks := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j<width := Finset.mem_range.mp hj
        congr 1
        simp [Nat.add_div hw,Nat.mul_div_cancel blocks hw,Nat.mod_eq_of_lt hj',
          Nat.div_eq_of_lt hj',show ¬width≤j by omega]
      rw [heq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [hsum]
    ring

theorem pcgWord_uniform_average (response : Bits → ℝ) :
    (∑ word ∈ Finset.range 4294967296, response (pcgUniform24Bits (UInt32.ofNat word)))/(4294967296:ℝ)=
      (∑ k ∈ Finset.range 16777216, response (uniform24Bits k))/(16777216:ℝ) := by
  have heq : (∑ word ∈ Finset.range 4294967296, response (pcgUniform24Bits (UInt32.ofNat word)))=
      ∑ word ∈ Finset.range 4294967296, response (uniform24Bits (word/256)) := by
    apply Finset.sum_congr rfl
    intro word hw
    have hw' : word<4294967296 := Finset.mem_range.mp hw
    simp [pcgUniform24Bits,UInt32.toNat_ofNat,Nat.mod_eq_of_lt hw']
  rw [heq]
  have hs := uniformWordBlock_sum 16777216 256 (by norm_num) (fun k => response (uniform24Bits k))
  norm_num only at hs
  rw [hs]
  ring

theorem ndf24FactoryFactor_word_budget (alpha eta : Bits) (depth : Nat)
    (out : Enclosure) (h : ndf24FactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ word ∈ Finset.range 4294967296, (value (scaleUnitF32 out.lower
      (sampledCosPowerF32 alpha eta (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat word))))):ℝ))/(4294967296:ℝ))≤1 := by
  rw [pcgWord_uniform_average (fun u => (value (scaleUnitF32 out.lower
    (sampledCosPowerF32 alpha eta (ggxNdfCosF32 alpha u))):ℝ))]
  exact ndf24FactoryFactor_discrete_budget alpha eta depth out h

end MtlxSpec.Certified
