import MtlxSpec.CheckedScaledTransmission
import MtlxSpec.CollapsedSurfacePacket

namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def pairedWorldScaledTransmission (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) (radiance : Bool) : Option WorldTransmissionPacket := do
  let scatter ← checkedWorldScatter factor alpha eta normal azimuth cosine word
  if scatter.kind=1 then
    let kernel ← checkedWorldKernel factor alpha eta normal azimuth cosine
    if kernel.threshold<16777216 then
      let probability := transmissionBranchProbability kernel.threshold
      let evaluated ← checkScaledTransmissionEval normal normal scatter.direction alpha eta probability oneBits
      let values := preparedTransmissionScalars normal normal scatter.direction alpha eta probability oneBits evaluated.geometry
      let pdfBox ← transmissionScalarRange evalNdfTransmissionPdfExpr values
      if 0<value pdfBox.lower then
        let pdf := transmissionScalarF32 evalNdfTransmissionPdfExpr values
        let outgoingCosine := values 3
        let pair ← makeBsdfPowerPacket scatter.weight pdf outgoingCosine eta radiance
        some ⟨scatter,pdf,outgoingCosine,pair⟩
      else none
    else none
  else none

noncomputable def pairedWorldScaledTransmissionPower (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) : ℝ :=
  match pairedWorldScaledTransmission factor alpha eta normal azimuth cosine word radiance with
  | none => 0
  | some out => value out.pair.power

theorem pairedWorldScaledTransmission_accepted (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) (out : WorldTransmissionPacket)
    (h : pairedWorldScaledTransmission factor alpha eta normal azimuth cosine word radiance=some out) :
    checkedWorldScatter factor alpha eta normal azimuth cosine word=some out.scatter ∧
    exponent out.pair.bsdf<255 ∧ exponent out.pair.power<255 ∧
    0≤(value out.pair.bsdf:ℝ) ∧ 0≤(value out.pair.power:ℝ) ∧
    (value out.pair.power:ℝ)≤(value out.scatter.weight:ℝ) ∧
    ((value out.pair.bsdf:ℝ)*(value out.cosine:ℝ)/(value out.pdf:ℝ))/
      (if radiance then (value eta:ℝ)^2 else 1)≤(value out.scatter.weight:ℝ) := by
  unfold pairedWorldScaledTransmission at h
  obtain ⟨scatter,hs,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hkind
  obtain ⟨kernel,hk,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hthreshold
  obtain ⟨evaluated,he,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨pdfBox,hpdf,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hpos
  obtain ⟨pair,hpair,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hs,makeBsdfPowerPacket_sound _ _ _ _ _ pair hpair⟩

theorem pairedWorldScaledTransmission_power_le (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) :
    pairedWorldScaledTransmissionPower factor alpha eta normal azimuth cosine word radiance≤
      checkedWorldScatterPower factor alpha eta normal azimuth cosine word := by
  cases hp : pairedWorldScaledTransmission factor alpha eta normal azimuth cosine word radiance with
  | some out =>
    have hs := pairedWorldScaledTransmission_accepted factor alpha eta normal azimuth cosine word radiance out hp
    simp only [pairedWorldScaledTransmissionPower,hp,checkedWorldScatterPower,hs.1]
    exact hs.2.2.2.2.2.1
  | none =>
    simp only [pairedWorldScaledTransmissionPower,hp]
    cases hs : checkedWorldScatter factor alpha eta normal azimuth cosine word with
    | none => simp only [checkedWorldScatterPower,hs,le_refl]
    | some scatter =>
      simpa only [checkedWorldScatterPower,hs] using
        (checkedWorldScatter_direction_sound factor alpha eta normal azimuth cosine word scatter hs).2.2.2

theorem worldFactoryFactor_scaled_transmission_packet_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (out : Enclosure) (radiance : Bool)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ azimuth ∈ Finset.range 4294967296,
      ((∑ radial ∈ Finset.range 4294967296,
        ((∑ branch ∈ Finset.range 4294967296, pairedWorldScaledTransmissionPower out.lower alpha eta normal (UInt32.ofNat azimuth)
          (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))) (UInt32.ofNat branch) radiance)/(4294967296:ℝ)))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun azimuth _ =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun radial _ =>
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun branch _ =>
        pairedWorldScaledTransmission_power_le out.lower alpha eta normal (UInt32.ofNat azimuth) _
          (UInt32.ofNat branch) radiance)) (by norm_num))) (by norm_num))) (by norm_num))
  exact worldFactoryFactor_scatter_three_word_budget alpha eta depth normal out h

def stableWorldSurface (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) (radiance : Bool) : Option WorldSurfacePacket :=
  match quantizedWorldSurface factor alpha eta normal azimuth cosine word radiance with
  | some packet => some packet
  | none =>
    if eta=oneBits ∨ collapsedNdfAlpha alpha=true then none else do
      let packet ← pairedWorldScaledTransmission factor alpha eta normal azimuth cosine word radiance
      some (surfaceFromPair packet)

theorem stableWorldSurface_preserves (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) (packet : WorldSurfacePacket)
    (h : quantizedWorldSurface factor alpha eta normal azimuth cosine word radiance=some packet) :
    stableWorldSurface factor alpha eta normal azimuth cosine word radiance=some packet := by
  simp only [stableWorldSurface,h]

noncomputable def stableWorldPower (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) : ℝ :=
  match stableWorldSurface factor alpha eta normal azimuth cosine word radiance with
  | none => 0
  | some out => value out.power

theorem stableWorldPower_closed (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool)
    (hclosed : eta=oneBits ∨ collapsedNdfAlpha alpha=true) :
    stableWorldPower factor alpha eta normal azimuth cosine word radiance=
      quantizedWorldPower factor alpha eta normal azimuth cosine word radiance := by
  unfold stableWorldPower stableWorldSurface quantizedWorldPower
  cases quantizedWorldSurface factor alpha eta normal azimuth cosine word radiance <;> simp [hclosed]

theorem stableWorldPower_regular_le (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool)
    (he : eta≠oneBits) (hc : collapsedNdfAlpha alpha≠true) :
    stableWorldPower factor alpha eta normal azimuth cosine word radiance≤
      checkedWorldScatterPower factor alpha eta normal azimuth cosine word := by
  have hclosed : ¬(eta=oneBits ∨ collapsedNdfAlpha alpha=true) := by simp [he,hc]
  have heq : quantizedWorldSurface factor alpha eta normal azimuth cosine word radiance=
      pairedWorldSurface factor alpha eta normal azimuth cosine word radiance := by
    simp only [quantizedWorldSurface,if_neg he,if_neg hc]
  cases hq : quantizedWorldSurface factor alpha eta normal azimuth cosine word radiance with
  | some packet =>
    have hold : pairedWorldSurface factor alpha eta normal azimuth cosine word radiance=some packet := heq.symm.trans hq
    simpa only [stableWorldPower,stableWorldSurface,hq,pairedWorldSurfacePower,hold] using
      pairedWorldSurface_power_le factor alpha eta normal azimuth cosine word radiance
  | none =>
    have hvalue : stableWorldPower factor alpha eta normal azimuth cosine word radiance=
        pairedWorldScaledTransmissionPower factor alpha eta normal azimuth cosine word radiance := by
      unfold stableWorldPower stableWorldSurface
      rw [hq,if_neg hclosed]
      unfold pairedWorldScaledTransmissionPower
      cases pairedWorldScaledTransmission factor alpha eta normal azimuth cosine word radiance <;> rfl
    rw [hvalue]
    exact pairedWorldScaledTransmission_power_le factor alpha eta normal azimuth cosine word radiance

theorem worldFactoryFactor_stable_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (out : Enclosure) (radiance : Bool)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ azimuth ∈ Finset.range 4294967296,
      ((∑ radial ∈ Finset.range 4294967296,
        ((∑ branch ∈ Finset.range 4294967296, stableWorldPower out.lower alpha eta normal (UInt32.ofNat azimuth)
          (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))) (UInt32.ofNat branch) radiance)/(4294967296:ℝ)))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  by_cases hclosed : eta=oneBits ∨ collapsedNdfAlpha alpha=true
  · simp_rw [stableWorldPower_closed _ _ _ _ _ _ _ _ hclosed]
    exact worldFactoryFactor_quantized_budget alpha eta depth normal out radiance h
  · have he : eta≠oneBits := by tauto
    have hc : collapsedNdfAlpha alpha≠true := by tauto
    apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun azimuth _ =>
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun radial _ =>
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun branch _ =>
          stableWorldPower_regular_le out.lower alpha eta normal (UInt32.ofNat azimuth) _
            (UInt32.ofNat branch) radiance he hc)) (by norm_num))) (by norm_num))) (by norm_num))
    exact worldFactoryFactor_scatter_three_word_budget alpha eta depth normal out h

end MtlxSpec.Certified
