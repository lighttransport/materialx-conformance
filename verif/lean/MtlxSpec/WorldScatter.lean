import MtlxSpec.CheckedOutgoing

/-! Selected checked world scattering. Geometric rejection cannot increase the
already proved finite event power. This is not a single-scattering fallback. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

structure WorldScatter where
  direction : BitVec3
  weight : Bits
  kind : Nat

def scatterFromKernel (normal half : BitVec3) (eta : Bits) (kernel : BranchKernel)
    (word : UInt32) : Option WorldScatter := do
  let reflected := decide (word.toNat/256<kernel.threshold)
  let outgoing ← checkedOutgoing normal normal half eta reflected
  some ⟨outgoing.direction,branchEventF32 kernel word,outgoing.kind⟩

def checkedWorldScatter (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) : Option WorldScatter := do
  let world ← checkedWorldHalf normal azimuth cosine
  let kernel ← allocatedCosKernel factor alpha eta world.cosine
  scatterFromKernel normal world.half eta kernel word

noncomputable def checkedWorldScatterPower (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) : ℝ :=
  match checkedWorldScatter factor alpha eta normal azimuth cosine word with
  | none => 0
  | some scatter => value scatter.weight

theorem allocatedCosKernel_nonnegative (factor alpha eta cosine : Bits) (kernel : BranchKernel)
    (h : allocatedCosKernel factor alpha eta cosine=some kernel) (word : UInt32) :
    exponent (branchEventF32 kernel word)<255 ∧ 0≤(value (branchEventF32 kernel word):ℝ) := by
  obtain ⟨allocated,ha,hk⟩ := bindSome_exists _ _ _ h
  have hs := finiteBranchKernel_sound _ _ kernel hk
  unfold branchEventF32
  split_ifs
  · exact ⟨hs.2.1,hs.2.2.2.1⟩
  · exact ⟨hs.2.2.1,hs.2.2.2.2.1⟩

theorem checkedWorldScatter_power_le (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) :
    checkedWorldScatterPower factor alpha eta normal azimuth cosine word≤
      checkedWorldEventPower factor alpha eta normal azimuth cosine word := by
  cases hw : checkedWorldHalf normal azimuth cosine with
  | none => simp [checkedWorldScatterPower,checkedWorldScatter,checkedWorldEventPower,checkedWorldEventF32,hw]
  | some world =>
    cases hk : allocatedCosKernel factor alpha eta world.cosine with
    | none => simp [checkedWorldScatterPower,checkedWorldScatter,checkedWorldEventPower,checkedWorldEventF32,
        allocatedCosEventF32,hw,hk]
    | some kernel =>
      have hn := (allocatedCosKernel_nonnegative factor alpha eta world.cosine kernel hk word).2
      cases ho : checkedOutgoing normal normal world.half eta (decide (word.toNat/256<kernel.threshold)) with
      | none => simpa [checkedWorldScatterPower,checkedWorldScatter,scatterFromKernel,checkedWorldEventPower,
          checkedWorldEventF32,allocatedCosEventF32,hw,hk,ho] using hn
      | some outgoing => simp [checkedWorldScatterPower,checkedWorldScatter,scatterFromKernel,checkedWorldEventPower,
          checkedWorldEventF32,allocatedCosEventF32,hw,hk,ho]

theorem checkedWorldScatter_direction_sound (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) (out : WorldScatter)
    (h : checkedWorldScatter factor alpha eta normal azimuth cosine word=some out) :
    out.direction.Finite ∧ |out.direction.normSquared-1|≤1/(2048:ℝ) ∧
    exponent out.weight<255 ∧ 0≤(value out.weight:ℝ) := by
  obtain ⟨world,hw,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨kernel,hk,h⟩ := bindSome_exists _ _ _ h
  unfold scatterFromKernel at h
  obtain ⟨outgoing,ho,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hs := checkedOutgoing_direction_sound normal normal world.half eta _ outgoing ho
  have hp := allocatedCosKernel_nonnegative factor alpha eta world.cosine kernel hk word
  exact ⟨hs.1,hs.2.1,hp.1,hp.2⟩

theorem worldFactoryFactor_scatter_word_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (azimuth : Bits) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ radial ∈ Finset.range 4294967296,
      ((∑ branch ∈ Finset.range 4294967296, checkedWorldScatterPower out.lower alpha eta normal azimuth
        (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))) (UInt32.ofNat branch))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun radial _ =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun branch _ =>
      checkedWorldScatter_power_le out.lower alpha eta normal azimuth _ (UInt32.ofNat branch))) (by norm_num))) (by norm_num))
  exact worldFactoryFactor_two_event_word_budget alpha eta depth normal azimuth out h

theorem worldFactoryFactor_scatter_three_word_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ azimuth ∈ Finset.range 4294967296,
      ((∑ radial ∈ Finset.range 4294967296,
        ((∑ branch ∈ Finset.range 4294967296, checkedWorldScatterPower out.lower alpha eta normal (UInt32.ofNat azimuth)
          (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))) (UInt32.ofNat branch))/(4294967296:ℝ)))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  apply (div_le_one (by norm_num : (0:ℝ)<4294967296)).2
  calc
    _ ≤ ∑ _az ∈ Finset.range 4294967296, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro az _
      exact worldFactoryFactor_scatter_word_budget alpha eta depth normal (UInt32.ofNat az) out h
    _ = _ := by simp

theorem checkedWorldScatter_kind_side (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) (out : WorldScatter)
    (h : checkedWorldScatter factor alpha eta normal azimuth cosine word=some out) :
    (out.kind=0 ∧ 0<Transport.dot out.direction.realVector normal.realVector) ∨
    (out.kind=1 ∧ eta≠oneBits ∧ Transport.dot out.direction.realVector normal.realVector<0) ∨
    (out.kind=2 ∧ eta=oneBits ∧ Transport.dot out.direction.realVector normal.realVector<0) := by
  obtain ⟨world,hw,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨kernel,hk,h⟩ := bindSome_exists _ _ _ h
  unfold scatterFromKernel at h
  obtain ⟨outgoing,ho,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact checkedOutgoing_kind_side normal normal world.half eta _ outgoing ho

end MtlxSpec.Certified
