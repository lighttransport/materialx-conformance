import MtlxSpec.WorldGeometryCertificate

/-! The checked world direction feeds actual physical branch allocation and
finite event selection. Explicit rejection is zero only in the averaged model. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def checkedWorldKernel (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits) : Option BranchKernel := do
  let world ← checkedWorldHalf normal azimuth cosine
  allocatedCosKernel factor alpha eta world.cosine

noncomputable def checkedWorldExpected (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits) : ℝ :=
  match checkedWorldHalf normal azimuth cosine with
  | none => 0
  | some world => allocatedCosKernelExpected factor alpha eta world.cosine

theorem checkedWorldExpected_le (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (hf : exponent factor<255) (h0 : 0≤value factor) :
    checkedWorldExpected factor alpha eta normal azimuth cosine≤
      (value (scaleUnitF32 factor (sampledCosPowerF32 alpha eta (worldProxyCos normal azimuth cosine))):ℝ) := by
  cases hw : checkedWorldHalf normal azimuth cosine with
  | none =>
    simp only [checkedWorldExpected,hw]
    exact_mod_cast (scaleUnitF32_range factor _ hf h0).2.1
  | some world =>
    simpa only [checkedWorldExpected,worldProxyCos,hw] using
      allocatedCosKernelExpected_le factor alpha eta world.cosine hf h0

theorem worldFactoryFactor_word_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (azimuth : Bits) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ radial ∈ Finset.range 4294967296, checkedWorldExpected out.lower alpha eta normal azimuth
      (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))))/(4294967296:ℝ))≤1 := by
  have hf : exponent out.lower<255 ∧ 0≤value out.lower := by
    obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
    have hs := jointFactor_sound upper powerScaleReserve out hf
    exact ⟨hs.2.2.2.2.1.1,by exact_mod_cast hs.2.2.2.1⟩
  apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun word _ =>
    checkedWorldExpected_le out.lower alpha eta normal azimuth _ hf.1 hf.2)) (by norm_num))
  exact worldProxyFactoryFactor_word_budget alpha eta depth normal azimuth out h

def checkedWorldEventF32 (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) : Option Bits := do
  let world ← checkedWorldHalf normal azimuth cosine
  allocatedCosEventF32 factor alpha eta world.cosine word

noncomputable def checkedWorldEventPower (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) : ℝ :=
  match checkedWorldEventF32 factor alpha eta normal azimuth cosine word with
  | none => 0
  | some weight => value weight

theorem checkedWorldEvent_average (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits) :
    (∑ word ∈ Finset.range 4294967296, checkedWorldEventPower factor alpha eta normal azimuth cosine (UInt32.ofNat word))/(4294967296:ℝ)=
      checkedWorldExpected factor alpha eta normal azimuth cosine := by
  cases hw : checkedWorldHalf normal azimuth cosine with
  | none => simp [checkedWorldEventPower,checkedWorldEventF32,hw,checkedWorldExpected]
  | some world =>
    have hp (word : UInt32) : checkedWorldEventPower factor alpha eta normal azimuth cosine word=
        allocatedCosEventPower factor alpha eta world.cosine word := by
      unfold checkedWorldEventPower checkedWorldEventF32
      rw [hw]
      rfl
    have hr : checkedWorldExpected factor alpha eta normal azimuth cosine=
        allocatedCosKernelExpected factor alpha eta world.cosine := by simp only [checkedWorldExpected,hw]
    simp_rw [hp]
    rw [hr]
    exact allocatedCosEvent_average factor alpha eta world.cosine

theorem worldFactoryFactor_two_event_word_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (azimuth : Bits) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ radial ∈ Finset.range 4294967296,
      ((∑ branch ∈ Finset.range 4294967296, checkedWorldEventPower out.lower alpha eta normal azimuth
        (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))) (UInt32.ofNat branch))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  simp_rw [checkedWorldEvent_average]
  exact worldFactoryFactor_word_budget alpha eta depth normal azimuth out h

theorem worldFactoryFactor_three_event_word_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ azimuth ∈ Finset.range 4294967296,
      ((∑ radial ∈ Finset.range 4294967296,
        ((∑ branch ∈ Finset.range 4294967296, checkedWorldEventPower out.lower alpha eta normal (UInt32.ofNat azimuth)
          (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))) (UInt32.ofNat branch))/(4294967296:ℝ)))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  apply (div_le_one (by norm_num : (0:ℝ)<4294967296)).2
  calc
    _ ≤ ∑ _az ∈ Finset.range 4294967296, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro az _
      exact worldFactoryFactor_two_event_word_budget alpha eta depth normal (UInt32.ofNat az) out h
    _ = _ := by simp

end MtlxSpec.Certified
