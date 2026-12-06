import MtlxSpec.CheckedTransmissionGeometry

/-! Pair a regular normal-view world scattering event with its conditional NDF
PDF and a downward checked BSDF in power or radiance mode. Reflection and delta
packets are separate; no fallback policy is inferred from explicit rejection. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def transmissionBranchProbability (k : Nat) : Bits :=
  if k=0 then oneBits else uniform24Bits (16777216-k)

theorem transmissionBranchProbability_spec (k : Nat) (hk : k<16777216) :
    exponent (transmissionBranchProbability k)<255 ∧
    value (transmissionBranchProbability k)=((16777216-k:Nat):Rat)/16777216 := by
  unfold transmissionBranchProbability
  split_ifs with hz
  · subst k
    norm_num [oneBits,exponent,magnitude,value,toRat,sign,magnitudeRat,pow2]
  · have hsmall : 16777216-k<16777216 := by omega
    simpa only [Nat.mod_eq_of_lt hsmall] using uniform24Bits_spec (16777216-k)

structure WorldTransmissionPacket where
  scatter : WorldScatter
  pdf : Bits
  cosine : Bits
  pair : BsdfPowerPacket

def pairedWorldTransmission (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) (radiance : Bool) : Option WorldTransmissionPacket := do
  let scatter ← checkedWorldScatter factor alpha eta normal azimuth cosine word
  if scatter.kind=1 then
    let kernel ← checkedWorldKernel factor alpha eta normal azimuth cosine
    if kernel.threshold<16777216 then
      let probability := transmissionBranchProbability kernel.threshold
      let evaluated ← checkTransmissionEval normal normal scatter.direction alpha eta probability oneBits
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

noncomputable def pairedWorldTransmissionPower (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) : ℝ :=
  match pairedWorldTransmission factor alpha eta normal azimuth cosine word radiance with
  | none => 0
  | some out => value out.pair.power

theorem pairedWorldTransmission_accepted (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) (out : WorldTransmissionPacket)
    (h : pairedWorldTransmission factor alpha eta normal azimuth cosine word radiance=some out) :
    checkedWorldScatter factor alpha eta normal azimuth cosine word=some out.scatter ∧
    exponent out.pair.bsdf<255 ∧ exponent out.pair.power<255 ∧
    0≤(value out.pair.bsdf:ℝ) ∧ 0≤(value out.pair.power:ℝ) ∧
    (value out.pair.power:ℝ)≤(value out.scatter.weight:ℝ) ∧
    ((value out.pair.bsdf:ℝ)*(value out.cosine:ℝ)/(value out.pdf:ℝ))/
      (if radiance then (value eta:ℝ)^2 else 1)≤(value out.scatter.weight:ℝ) := by
  unfold pairedWorldTransmission at h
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

theorem pairedWorldTransmission_power_le (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) :
    pairedWorldTransmissionPower factor alpha eta normal azimuth cosine word radiance≤
      checkedWorldScatterPower factor alpha eta normal azimuth cosine word := by
  cases hp : pairedWorldTransmission factor alpha eta normal azimuth cosine word radiance with
  | some out =>
    have hs := pairedWorldTransmission_accepted factor alpha eta normal azimuth cosine word radiance out hp
    simp only [pairedWorldTransmissionPower,hp,checkedWorldScatterPower,hs.1]
    exact hs.2.2.2.2.2.1
  | none =>
    simp only [pairedWorldTransmissionPower,hp]
    cases hs : checkedWorldScatter factor alpha eta normal azimuth cosine word with
    | none => simp only [checkedWorldScatterPower,hs,le_refl]
    | some scatter =>
      simpa only [checkedWorldScatterPower,hs] using
        (checkedWorldScatter_direction_sound factor alpha eta normal azimuth cosine word scatter hs).2.2.2

theorem worldFactoryFactor_transmission_packet_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (out : Enclosure) (radiance : Bool)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ azimuth ∈ Finset.range 4294967296,
      ((∑ radial ∈ Finset.range 4294967296,
        ((∑ branch ∈ Finset.range 4294967296, pairedWorldTransmissionPower out.lower alpha eta normal (UInt32.ofNat azimuth)
          (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))) (UInt32.ofNat branch) radiance)/(4294967296:ℝ)))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun azimuth _ =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun radial _ =>
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun branch _ =>
        pairedWorldTransmission_power_le out.lower alpha eta normal (UInt32.ofNat azimuth) _
          (UInt32.ofNat branch) radiance)) (by norm_num))) (by norm_num))) (by norm_num))
  exact worldFactoryFactor_scatter_three_word_budget alpha eta depth normal out h

end MtlxSpec.Certified
