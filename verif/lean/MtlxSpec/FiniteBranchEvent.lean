import MtlxSpec.FiniteBranchChoice

/-! Actual finite event selection and its composition with the normalized-cosine
physical branch allocation. The product-law average is not PRNG independence. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def branchEventF32 (kernel : BranchKernel) (word : UInt32) : Bits :=
  if word.toNat/256<kernel.threshold then kernel.reflectionWeight else kernel.transmissionWeight

theorem branchEvent_word_average (r t : Bits) (kernel : BranchKernel)
    (h : finiteBranchKernel r t=some kernel) :
    (∑ word ∈ Finset.range 4294967296, (value (branchEventF32 kernel (UInt32.ofNat word)):ℝ))/(4294967296:ℝ)=
      branchKernelExpected kernel := by
  have heq : (∑ word ∈ Finset.range 4294967296, (value (branchEventF32 kernel (UInt32.ofNat word)):ℝ))=
      ∑ word ∈ Finset.range 4294967296, branchWordResponse kernel.threshold
        (value kernel.reflectionWeight) (value kernel.transmissionWeight) (UInt32.ofNat word) := by
    apply Finset.sum_congr rfl
    intro word _
    simp only [branchEventF32,branchWordResponse]
    split_ifs <;> rfl
  rw [heq,branchWord_average kernel.threshold (finiteBranchKernel_sound r t kernel h).1]
  rfl

def allocatedCosKernel (factor alpha eta cosine : Bits) : Option BranchKernel := do
  let allocated ← allocatedCosPower factor alpha eta cosine
  finiteBranchKernel allocated.reflection allocated.transmission

theorem allocatedCosKernel_budget (factor alpha eta cosine : Bits) (kernel : BranchKernel)
    (h : allocatedCosKernel factor alpha eta cosine=some kernel) :
    branchKernelExpected kernel≤(value (scaleUnitF32 factor (sampledCosPowerF32 alpha eta cosine)):ℝ) := by
  obtain ⟨allocated,ha,hk⟩ := bindSome_exists _ _ _ h
  exact (finiteBranchKernel_sound _ _ kernel hk).2.2.2.2.2 |>.trans
    (allocatedCosPower_sound factor alpha eta cosine allocated ha).2.2.2.2

theorem allocatedCosKernel_event_budget (factor alpha eta cosine : Bits) (kernel : BranchKernel)
    (h : allocatedCosKernel factor alpha eta cosine=some kernel) :
    (∑ word ∈ Finset.range 4294967296, (value (branchEventF32 kernel (UInt32.ofNat word)):ℝ))/(4294967296:ℝ)≤
      (value (scaleUnitF32 factor (sampledCosPowerF32 alpha eta cosine)):ℝ) := by
  obtain ⟨allocated,ha,hk⟩ := bindSome_exists _ _ _ h
  rw [branchEvent_word_average _ _ kernel hk]
  exact allocatedCosKernel_budget factor alpha eta cosine kernel h

noncomputable def allocatedCosKernelExpected (factor alpha eta cosine : Bits) : ℝ :=
  match allocatedCosKernel factor alpha eta cosine with
  | none => 0
  | some out => branchKernelExpected out

theorem allocatedCosKernelExpected_le (factor alpha eta cosine : Bits)
    (hf : exponent factor<255) (h0 : 0≤value factor) :
    allocatedCosKernelExpected factor alpha eta cosine≤
      (value (scaleUnitF32 factor (sampledCosPowerF32 alpha eta cosine)):ℝ) := by
  unfold allocatedCosKernelExpected
  split
  next h => exact_mod_cast (scaleUnitF32_range factor _ hf h0).2.1
  next out h => exact allocatedCosKernel_budget factor alpha eta cosine out h

theorem geometryFactoryFactor_event_budget (alpha eta : Bits) (depth : Nat)
    (azimuthWord : Bits) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ radial ∈ Finset.range 4294967296, allocatedCosKernelExpected out.lower alpha eta
      (ndf24HalfCosF32 alpha azimuthWord (UInt32.ofNat radial)))/(4294967296:ℝ))≤1 := by
  have hf : exponent out.lower<255 ∧ 0≤value out.lower := by
    obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
    have hs := jointFactor_sound upper powerScaleReserve out hf
    exact ⟨hs.2.2.2.2.1.1,by exact_mod_cast hs.2.2.2.1⟩
  apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun word _ =>
    allocatedCosKernelExpected_le out.lower alpha eta _ hf.1 hf.2)) (by norm_num))
  exact geometryFactoryFactor_word_budget alpha eta depth azimuthWord out h

def allocatedCosEventF32 (factor alpha eta cosine : Bits) (word : UInt32) : Option Bits := do
  let kernel ← allocatedCosKernel factor alpha eta cosine
  some (branchEventF32 kernel word)

noncomputable def allocatedCosEventPower (factor alpha eta cosine : Bits) (word : UInt32) : ℝ :=
  match allocatedCosEventF32 factor alpha eta cosine word with
  | none => 0
  | some weight => value weight

theorem allocatedCosEvent_average (factor alpha eta cosine : Bits) :
    (∑ word ∈ Finset.range 4294967296, allocatedCosEventPower factor alpha eta cosine (UInt32.ofNat word))/(4294967296:ℝ)=
      allocatedCosKernelExpected factor alpha eta cosine := by
  cases hk : allocatedCosKernel factor alpha eta cosine with
  | none => simp [allocatedCosEventPower,allocatedCosEventF32,hk,allocatedCosKernelExpected]
  | some kernel =>
    obtain ⟨allocated,ha,hk'⟩ := bindSome_exists _ _ _ hk
    have heq : (∑ word ∈ Finset.range 4294967296, allocatedCosEventPower factor alpha eta cosine (UInt32.ofNat word))=
        ∑ word ∈ Finset.range 4294967296, (value (branchEventF32 kernel (UInt32.ofNat word)):ℝ) := by
      apply Finset.sum_congr rfl
      intro word _
      simp [allocatedCosEventPower,allocatedCosEventF32,hk]
    rw [heq,branchEvent_word_average _ _ kernel hk']
    simp only [allocatedCosKernelExpected,hk]

theorem geometryFactoryFactor_two_event_word_budget (alpha eta : Bits) (depth : Nat)
    (azimuthWord : Bits) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ radial ∈ Finset.range 4294967296,
      ((∑ branch ∈ Finset.range 4294967296, allocatedCosEventPower out.lower alpha eta
        (ndf24HalfCosF32 alpha azimuthWord (UInt32.ofNat radial)) (UInt32.ofNat branch))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  simp_rw [allocatedCosEvent_average]
  exact geometryFactoryFactor_event_budget alpha eta depth azimuthWord out h

theorem geometryFactoryFactor_three_event_word_budget (alpha eta : Bits) (depth : Nat)
    (out : Enclosure) (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ azimuth ∈ Finset.range 4294967296,
      ((∑ radial ∈ Finset.range 4294967296,
        ((∑ branch ∈ Finset.range 4294967296, allocatedCosEventPower out.lower alpha eta
          (ndf24HalfCosF32 alpha (UInt32.ofNat azimuth) (UInt32.ofNat radial))
          (UInt32.ofNat branch))/(4294967296:ℝ)))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  apply (div_le_one (by norm_num : (0:ℝ)<4294967296)).2
  calc
    _ ≤ ∑ _az ∈ Finset.range 4294967296, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro az _
      exact geometryFactoryFactor_two_event_word_budget alpha eta depth (UInt32.ofNat az) out h
    _ = _ := by simp

end MtlxSpec.Certified
