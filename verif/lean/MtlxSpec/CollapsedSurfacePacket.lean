import MtlxSpec.AtomicBranchPacket
import MtlxSpec.NdfCollapsed

/-! Canonical normal-incidence atomic dispatch for a collapsed finite NDF.
The two axes are the supplied near-unit normal and its sign inverse. This is
not a bit-equivalence claim for the legacy Duff/normalization sequence. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def collapsedAllocation (factor alpha eta : Bits) : Option SharedAllocation :=
  if exponent factor<255 ∧ 0≤value factor ∧ exponent eta<255 ∧ 0<value eta ∧ eta≠oneBits ∧
      collapsedNdfAlpha alpha=true ∧
      exponent (sampledReflectionPowerF32 alpha eta oneBits)<255 ∧
      exponent (sampledTransmissionPowerF32 alpha eta oneBits)<255 ∧
      0≤value (sampledReflectionPowerF32 alpha eta oneBits) ∧
      0≤value (sampledTransmissionPowerF32 alpha eta oneBits) then
    allocatedCosPower (clampUnitF32 factor) alpha eta oneBits
  else none

theorem collapsedAllocation_budget (factor alpha eta : Bits) (out : SharedAllocation)
    (h : collapsedAllocation factor alpha eta=some out) :
    exponent out.reflection<255 ∧ exponent out.transmission<255 ∧
    0≤(value out.reflection:ℝ) ∧ 0≤(value out.transmission:ℝ) ∧
    (value out.reflection:ℝ)+(value out.transmission:ℝ)≤1 := by
  unfold collapsedAllocation at h
  split_ifs at h with hg
  have ha := allocatedCosPower_sound (clampUnitF32 factor) alpha eta oneBits out h
  have hf := clampUnitF32_range factor
  have hb := scaleUnitF32_range (clampUnitF32 factor) (sampledCosPowerF32 alpha eta oneBits) hf.1 hf.2.1
  refine ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,?_⟩
  exact ha.2.2.2.2.trans (by exact_mod_cast hb.2.2.trans hf.2.2)

def collapsedWorldSurface (factor alpha eta : Bits) (normal : BitVec3) (word : UInt32)
    (radiance : Bool) : Option WorldSurfacePacket := do
  let norm ← vectorNormRange normal
  if normBand norm (1/1048576) then
    let allocated ← collapsedAllocation factor alpha eta
    let atom ← makeAtomicBranchPacket allocated.reflection allocated.transmission eta word radiance
    let direction := if atom.reflected then normal else indexMatchedDirection normal
    some ⟨⟨direction,branchEventF32 atom.kernel word,if atom.reflected then 0 else 1⟩,
      atom.mass,oneBits,atom.pair.bsdf,atom.pair.power,true⟩
  else none

theorem collapsedWorldSurface_accepted (factor alpha eta : Bits) (normal : BitVec3)
    (word : UInt32) (radiance : Bool) (out : WorldSurfacePacket)
    (h : collapsedWorldSurface factor alpha eta normal word radiance=some out) :
    out.atomic=true ∧ (out.scatter.kind=0 ∨ out.scatter.kind=1) ∧
    out.scatter.direction.Finite ∧ |out.scatter.direction.normSquared-1|≤1/(1048576:ℝ) ∧
    exponent out.density<255 ∧ 0<(value out.density:ℝ) ∧ (value out.density:ℝ)≤1 ∧
    exponent out.coefficient<255 ∧ exponent out.power<255 ∧
    0≤(value out.coefficient:ℝ) ∧ 0≤(value out.power:ℝ) ∧
    (value out.power:ℝ)≤(value out.scatter.weight:ℝ) ∧
    surfaceConvertedPower out eta radiance≤(value out.scatter.weight:ℝ) := by
  unfold collapsedWorldSurface at h
  obtain ⟨norm,hn,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hb
  obtain ⟨allocated,ha,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨atom,hp,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hn' := vectorNormBand_sound normal norm (1/1048576) hn hb
  have hd := indexMatchedDirection_sound normal hn'.1
  have hs := makeAtomicBranchPacket_sound _ _ eta word radiance atom hp
  refine ⟨rfl,?_,?_,?_,hs.2.2.2.1,by exact_mod_cast hs.2.2.2.2.1,
    by exact_mod_cast hs.2.2.2.2.2.1,hs.2.2.2.2.2.2.1,hs.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.1,hs.2.2.2.2.2.2.2.2.2.1,hs.2.2.2.2.2.2.2.2.2.2.1,?_⟩
  · cases atom.reflected <;> simp
  · split_ifs <;> first | exact hn'.1 | exact hd.1
  · split_ifs
    · simpa using hn'.2
    · rw [hd.2.1];simpa using hn'.2
  · have hc := hs.2.2.2.2.2.2.2.2.2.2.2
    cases hr : atom.reflected <;> cases radiance <;>
      simpa [surfaceConvertedPower,hr,oneBits_value] using hc

noncomputable def collapsedWorldPower (factor alpha eta : Bits) (normal : BitVec3)
    (word : UInt32) (radiance : Bool) : ℝ :=
  match collapsedWorldSurface factor alpha eta normal word radiance with
  | none => 0
  | some out => value out.power

theorem collapsedWorldPower_word_budget (factor alpha eta : Bits) (normal : BitVec3)
    (radiance : Bool) :
    (∑ word ∈ Finset.range 4294967296, collapsedWorldPower factor alpha eta normal (UInt32.ofNat word) radiance)/
      (4294967296:ℝ)≤1 := by
  unfold collapsedWorldPower collapsedWorldSurface
  cases hn : vectorNormRange normal with
  | none => simp
  | some norm =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    split_ifs with hb
    · cases ha : collapsedAllocation factor alpha eta with
      | none => simp
      | some allocated =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        have heq (word : UInt32) :
            (match (makeAtomicBranchPacket allocated.reflection allocated.transmission eta word radiance).bind
              (fun atom => some (WorldSurfacePacket.mk
                ⟨if atom.reflected then normal else indexMatchedDirection normal,
                  branchEventF32 atom.kernel word,if atom.reflected then 0 else 1⟩
                atom.mass oneBits atom.pair.bsdf atom.pair.power true)) with
             | none => (0:ℝ) | some out => value out.power)=
              atomicBranchPower allocated.reflection allocated.transmission eta word radiance := by
          unfold atomicBranchPower
          cases makeAtomicBranchPacket allocated.reflection allocated.transmission eta word radiance <;> rfl
        simp_rw [heq]
        cases hk : finiteBranchKernel allocated.reflection allocated.transmission with
        | none => simp [atomicBranchPower,makeAtomicBranchPacket,prepareAtomicBranchProposal,hk]
        | some kernel =>
          exact (atomicBranchPower_word_budget _ _ eta radiance kernel hk).trans
            (collapsedAllocation_budget factor alpha eta allocated ha).2.2.2.2
    · simp

theorem collapsedWorldSurface_acceptance_independent (factor alpha eta : Bits) (normal : BitVec3)
    (word word' : UInt32) (radiance : Bool) :
    (collapsedWorldSurface factor alpha eta normal word radiance).isSome=
      (collapsedWorldSurface factor alpha eta normal word' radiance).isSome := by
  unfold collapsedWorldSurface
  cases hn : vectorNormRange normal with
  | none => simp
  | some norm =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    split_ifs
    · cases ha : collapsedAllocation factor alpha eta with
      | none => simp
      | some allocated =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        unfold makeAtomicBranchPacket
        cases hp : prepareAtomicBranchProposal allocated.reflection allocated.transmission eta radiance <;> rfl
    · simp

theorem collapsedNormalReal_budget (alpha eta : ℝ) :
    halfReflectionPower alpha eta 1+halfTransmissionPower alpha eta 1=1 := by
  simp [halfReflectionPower,halfTransmissionPower,normalSnellCos,normalSmithG1_eq_one]
  norm_num [normalSmithG1_eq_one] <;> ring

theorem normalAxis_distinct (normal : BitVec3) (hf : normal.Finite)
    (hn : |normal.normSquared-1|≤1/(1048576:ℝ)) :
    normal.realVector≠(indexMatchedDirection normal).realVector := by
  intro he
  rw [(indexMatchedDirection_sound normal hf).2.2] at he
  have hx : (value normal.x:ℝ)=0 := by
    have h := congrFun he (0:Fin 3);simp [BitVec3.realVector] at h;linarith
  have hy : (value normal.y:ℝ)=0 := by
    have h := congrFun he (1:Fin 3);simp [BitVec3.realVector] at h;linarith
  have hz : (value normal.z:ℝ)=0 := by
    have h := congrFun he (2:Fin 3);simp [BitVec3.realVector] at h;linarith
  have hzero : normal.normSquared=0 := by simp [BitVec3.normSquared,hx,hy,hz]
  rw [hzero] at hn
  norm_num at hn

def quantizedWorldSurface (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) : Option WorldSurfacePacket :=
  if eta=oneBits then indexAwareWorldSurface factor alpha eta normal azimuth cosine word radiance
  else if collapsedNdfAlpha alpha then collapsedWorldSurface factor alpha eta normal word radiance
  else pairedWorldSurface factor alpha eta normal azimuth cosine word radiance

theorem quantizedWorldSurface_collapsed_independent (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine azimuth' cosine' : Bits) (word : UInt32) (radiance : Bool)
    (he : eta≠oneBits) (hc : collapsedNdfAlpha alpha=true) :
    quantizedWorldSurface factor alpha eta normal azimuth cosine word radiance=
      quantizedWorldSurface factor alpha eta normal azimuth' cosine' word radiance := by
  simp only [quantizedWorldSurface,if_neg he,hc,ite_true]

noncomputable def quantizedWorldPower (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) : ℝ :=
  match quantizedWorldSurface factor alpha eta normal azimuth cosine word radiance with
  | none => 0
  | some out => value out.power

theorem worldFactoryFactor_quantized_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (out : Enclosure) (radiance : Bool)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ azimuth ∈ Finset.range 4294967296,
      ((∑ radial ∈ Finset.range 4294967296,
        ((∑ branch ∈ Finset.range 4294967296, quantizedWorldPower out.lower alpha eta normal (UInt32.ofNat azimuth)
          (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))) (UInt32.ofNat branch) radiance)/(4294967296:ℝ)))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  by_cases he : eta=oneBits
  · subst eta
    have heq (a c : Bits) (w : UInt32) : quantizedWorldPower out.lower alpha oneBits normal a c w radiance=
        indexAwareWorldSurfacePower out.lower alpha oneBits normal a c w radiance := by
      unfold quantizedWorldPower quantizedWorldSurface
      rw [if_pos rfl]
      rfl
    simp_rw [heq]
    exact worldFactoryFactor_index_aware_budget alpha oneBits depth normal out radiance h
  · by_cases hc : collapsedNdfAlpha alpha=true
    · have heq (a c : Bits) (w : UInt32) : quantizedWorldPower out.lower alpha eta normal a c w radiance=
          collapsedWorldPower out.lower alpha eta normal w radiance := by
        unfold quantizedWorldPower quantizedWorldSurface
        rw [if_neg he,if_pos hc]
        rfl
      simp_rw [heq]
      have hconst :
          ((∑ _a ∈ Finset.range 4294967296, ((∑ _r ∈ Finset.range 4294967296,
            (∑ b ∈ Finset.range 4294967296, collapsedWorldPower out.lower alpha eta normal (UInt32.ofNat b) radiance)/
              (4294967296:ℝ))/(4294967296:ℝ)))/(4294967296:ℝ))=
          (∑ b ∈ Finset.range 4294967296, collapsedWorldPower out.lower alpha eta normal (UInt32.ofNat b) radiance)/
            (4294967296:ℝ) := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        ring
      rw [hconst]
      exact collapsedWorldPower_word_budget out.lower alpha eta normal radiance
    · have heq (a c : Bits) (w : UInt32) : quantizedWorldPower out.lower alpha eta normal a c w radiance=
          pairedWorldSurfacePower out.lower alpha eta normal a c w radiance := by
        unfold quantizedWorldPower quantizedWorldSurface
        rw [if_neg he,if_neg hc]
        rfl
      simp_rw [heq]
      exact worldFactoryFactor_surface_packet_budget alpha eta depth normal out radiance h

end MtlxSpec.Certified
