import MtlxSpec.ReflectionPacket

/-! Typed solid-angle/atomic routing for accepted normal-view scattering.
Atomic density is a finite branch mass, never a regular refraction PDF. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

structure WorldSurfacePacket where
  scatter : WorldScatter
  density : Bits
  cosine : Bits
  coefficient : Bits
  power : Bits
  atomic : Bool

def surfaceFromPair (p : WorldTransmissionPacket) : WorldSurfacePacket :=
  ⟨p.scatter,p.pdf,p.cosine,p.pair.bsdf,p.pair.power,false⟩

def pairedWorldSurface (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) (radiance : Bool) : Option WorldSurfacePacket := do
  let scatter ← checkedWorldScatter factor alpha eta normal azimuth cosine word
  if scatter.kind=0 then
    let p ← pairedWorldReflection factor alpha eta normal azimuth cosine word
    some (surfaceFromPair p)
  else if scatter.kind=1 then
    let p ← pairedWorldTransmission factor alpha eta normal azimuth cosine word radiance
    some (surfaceFromPair p)
  else if scatter.kind=2 ∧ eta=oneBits then
    let kernel ← checkedWorldKernel factor alpha eta normal azimuth cosine
    if kernel.threshold<16777216 then
      let mass := transmissionBranchProbability kernel.threshold
      let pair ← makeBsdfPowerPacket scatter.weight mass oneBits oneBits false
      some ⟨scatter,mass,oneBits,pair.bsdf,pair.power,true⟩
    else none
  else none

theorem pairedWorldSurface_accepted (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) (out : WorldSurfacePacket)
    (h : pairedWorldSurface factor alpha eta normal azimuth cosine word radiance=some out) :
    checkedWorldScatter factor alpha eta normal azimuth cosine word=some out.scatter ∧
    exponent out.coefficient<255 ∧ exponent out.power<255 ∧
    0≤(value out.coefficient:ℝ) ∧ 0≤(value out.power:ℝ) ∧
    (value out.power:ℝ)≤(value out.scatter.weight:ℝ) ∧
    (if out.atomic then out.scatter.kind=2 ∧ eta=oneBits else out.scatter.kind=0 ∨ out.scatter.kind=1) := by
  unfold pairedWorldSurface at h
  obtain ⟨scatter,hs,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hr ht hd
  · obtain ⟨p,hp,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hp' := pairedWorldReflection_accepted factor alpha eta normal azimuth cosine word p hp
    have he : p.scatter=scatter := Option.some.inj (hp'.1.symm.trans hs)
    exact ⟨hp'.1,hp'.2.1,hp'.2.2.1,hp'.2.2.2.1,hp'.2.2.2.2.1,hp'.2.2.2.2.2.1,
      Or.inl (by simpa [surfaceFromPair,he] using hr)⟩
  · obtain ⟨p,hp,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hp' := pairedWorldTransmission_accepted factor alpha eta normal azimuth cosine word radiance p hp
    have he : p.scatter=scatter := Option.some.inj (hp'.1.symm.trans hs)
    exact ⟨hp'.1,hp'.2.1,hp'.2.2.1,hp'.2.2.2.1,hp'.2.2.2.2.1,hp'.2.2.2.2.2.1,
      Or.inr (by simpa [surfaceFromPair,he] using ht)⟩
  · obtain ⟨kernel,hk,h⟩ := bindSome_exists _ _ _ h
    split_ifs at h with hthreshold
    obtain ⟨pair,hp,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hp' := makeBsdfPowerPacket_sound _ _ _ _ false pair hp
    exact ⟨hs,hp'.1,hp'.2.1,hp'.2.2.1,hp'.2.2.2.1,hp'.2.2.2.2.1,hd⟩

noncomputable def surfaceConvertedPower (packet : WorldSurfacePacket) (eta : Bits) (radiance : Bool) : ℝ :=
  ((value packet.coefficient:ℝ)*(value packet.cosine:ℝ)/(value packet.density:ℝ))/
    (if packet.scatter.kind=1 ∧ radiance then (value eta:ℝ)^2 else 1)

theorem pairedWorldSurface_converted_bound (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) (out : WorldSurfacePacket)
    (h : pairedWorldSurface factor alpha eta normal azimuth cosine word radiance=some out) :
    surfaceConvertedPower out eta radiance≤(value out.scatter.weight:ℝ) := by
  unfold pairedWorldSurface at h
  obtain ⟨scatter,hs,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hr ht hd
  · obtain ⟨p,hp,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hp' := pairedWorldReflection_accepted factor alpha eta normal azimuth cosine word p hp
    have he : p.scatter=scatter := Option.some.inj (hp'.1.symm.trans hs)
    simpa [surfaceConvertedPower,surfaceFromPair,he,hr] using hp'.2.2.2.2.2.2
  · obtain ⟨p,hp,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hp' := pairedWorldTransmission_accepted factor alpha eta normal azimuth cosine word radiance p hp
    have he : p.scatter=scatter := Option.some.inj (hp'.1.symm.trans hs)
    simpa [surfaceConvertedPower,surfaceFromPair,he,ht] using hp'.2.2.2.2.2.2
  · obtain ⟨kernel,hk,h⟩ := bindSome_exists _ _ _ h
    split_ifs at h with hthreshold
    obtain ⟨pair,hp,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hp' := makeBsdfPowerPacket_sound _ _ _ _ false pair hp
    simpa [surfaceConvertedPower,hd.1,oneBits_value] using hp'.2.2.2.2.2

noncomputable def pairedWorldSurfacePower (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) : ℝ :=
  match pairedWorldSurface factor alpha eta normal azimuth cosine word radiance with
  | none => 0
  | some out => value out.power

theorem pairedWorldSurface_power_le (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) :
    pairedWorldSurfacePower factor alpha eta normal azimuth cosine word radiance≤
      checkedWorldScatterPower factor alpha eta normal azimuth cosine word := by
  cases hp : pairedWorldSurface factor alpha eta normal azimuth cosine word radiance with
  | some out =>
    have hs := pairedWorldSurface_accepted factor alpha eta normal azimuth cosine word radiance out hp
    simp only [pairedWorldSurfacePower,hp,checkedWorldScatterPower,hs.1]
    exact hs.2.2.2.2.2.1
  | none =>
    simp only [pairedWorldSurfacePower,hp]
    cases hs : checkedWorldScatter factor alpha eta normal azimuth cosine word with
    | none => simp only [checkedWorldScatterPower,hs,le_refl]
    | some scatter =>
      simpa only [checkedWorldScatterPower,hs] using
        (checkedWorldScatter_direction_sound factor alpha eta normal azimuth cosine word scatter hs).2.2.2

theorem worldFactoryFactor_surface_packet_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (out : Enclosure) (radiance : Bool)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ azimuth ∈ Finset.range 4294967296,
      ((∑ radial ∈ Finset.range 4294967296,
        ((∑ branch ∈ Finset.range 4294967296, pairedWorldSurfacePower out.lower alpha eta normal (UInt32.ofNat azimuth)
          (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))) (UInt32.ofNat branch) radiance)/(4294967296:ℝ)))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun azimuth _ =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun radial _ =>
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun branch _ =>
        pairedWorldSurface_power_le out.lower alpha eta normal (UInt32.ofNat azimuth) _
          (UInt32.ofNat branch) radiance)) (by norm_num))) (by norm_num))) (by norm_num))
  exact worldFactoryFactor_scatter_three_word_budget alpha eta depth normal out h

end MtlxSpec.Certified
