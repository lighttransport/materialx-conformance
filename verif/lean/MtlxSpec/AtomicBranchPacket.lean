import MtlxSpec.IndexMatchedPacket

/-! A fixed pair of labelled atoms has marginal finite branch masses. Pairing
retains the exact word law and bounds both real converted and rounded power. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def atomicReflection (kernel : BranchKernel) (word : UInt32) : Bool :=
  decide (word.toNat/256<kernel.threshold)

def atomicBranchMass (kernel : BranchKernel) (word : UInt32) : Bits :=
  if atomicReflection kernel word then reflectionBranchProbability kernel.threshold
  else transmissionBranchProbability kernel.threshold

theorem atomicBranchMass_spec (kernel : BranchKernel) (word : UInt32)
    (hk : kernel.threshold≤16777216) :
    exponent (atomicBranchMass kernel word)<255 ∧ 0<value (atomicBranchMass kernel word) ∧
    value (atomicBranchMass kernel word)≤1 ∧
    value (atomicBranchMass kernel word)=
      (if word.toNat/256<kernel.threshold then (kernel.threshold:Rat)/16777216
       else ((16777216-kernel.threshold:Nat):Rat)/16777216) := by
  have hw : word.toNat/256<16777216 := by have := word.toNat_lt;omega
  unfold atomicBranchMass atomicReflection
  by_cases hr : word.toNat/256<kernel.threshold
  · have hkp : 0<kernel.threshold := by omega
    simp only [hr,decide_true,ite_true]
    have hs := reflectionBranchProbability_spec kernel.threshold hk
    rw [hs.2]
    refine ⟨hs.1,by positivity,?_,rfl⟩
    exact (div_le_one (by norm_num : (0:Rat)<16777216)).mpr (by exact_mod_cast hk)
  · simp only [hr,decide_false,Bool.false_eq_true,ite_false]
    have hkt : kernel.threshold<16777216 := by omega
    have hkp : 0<16777216-kernel.threshold := by omega
    have hs := transmissionBranchProbability_spec kernel.threshold hkt
    rw [hs.2]
    refine ⟨hs.1,by positivity,?_,rfl⟩
    exact (div_le_one (by norm_num : (0:Rat)<16777216)).mpr (by exact_mod_cast (Nat.sub_le 16777216 kernel.threshold))

theorem atomicReflection_word_mass (kernel : BranchKernel) (hk : kernel.threshold≤16777216) :
    (∑ word ∈ Finset.range 4294967296,
      (if atomicReflection kernel (UInt32.ofNat word) then (1:ℝ) else 0))/(4294967296:ℝ)=
      (kernel.threshold:ℝ)/16777216 := by
  have heq (word : UInt32) :
      (if atomicReflection kernel word then (1:ℝ) else 0)=branchWordResponse kernel.threshold 1 0 word := by
    simp only [atomicReflection,branchWordResponse,decide_eq_true_eq]
  simp_rw [heq]
  simpa only [mul_one,mul_zero,add_zero] using branchWord_average kernel.threshold hk 1 0

theorem atomicTransmission_word_mass (kernel : BranchKernel) (hk : kernel.threshold≤16777216) :
    (∑ word ∈ Finset.range 4294967296,
      (if atomicReflection kernel (UInt32.ofNat word) then (0:ℝ) else 1))/(4294967296:ℝ)=
      ((16777216-kernel.threshold:Nat):ℝ)/16777216 := by
  have heq (word : UInt32) :
      (if atomicReflection kernel word then (0:ℝ) else 1)=branchWordResponse kernel.threshold 0 1 word := by
    simp only [atomicReflection,branchWordResponse,decide_eq_true_eq]
  simp_rw [heq]
  simpa only [mul_one,mul_zero,zero_add] using branchWord_average kernel.threshold hk 0 1

def makeAtomicPowerPacket (budget mass eta : Bits) (radiance : Bool) : Option BsdfPowerPacket :=
  if exponent budget<255 ∧ 0≤value budget ∧ exponent mass<255 ∧ 0<value mass ∧
      exponent eta<255 ∧ 0<value eta then
    if value budget=0 then some ⟨0,0⟩
    else makeBsdfPowerPacket budget mass oneBits eta radiance
  else none

theorem makeAtomicPowerPacket_sound (budget mass eta : Bits) (radiance : Bool)
    (out : BsdfPowerPacket) (h : makeAtomicPowerPacket budget mass eta radiance=some out) :
    exponent out.bsdf<255 ∧ exponent out.power<255 ∧ 0≤(value out.bsdf:ℝ) ∧
    0≤(value out.power:ℝ) ∧ (value out.power:ℝ)≤(value budget:ℝ) ∧
    ((value out.bsdf:ℝ)/(value mass:ℝ))/(if radiance then (value eta:ℝ)^2 else 1)≤(value budget:ℝ) := by
  unfold makeAtomicPowerPacket at h
  split_ifs at h with hg hz
  · cases Option.some.inj h
    have zf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
    have zv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
    simp [zf,zv,hz]
  · simpa only [oneBits_value,Rat.cast_one,mul_one] using
      makeBsdfPowerPacket_sound budget mass oneBits eta radiance out h

structure AtomicBranchPacket where
  kernel : BranchKernel
  reflected : Bool
  mass : Bits
  pair : BsdfPowerPacket

structure AtomicBranchProposal where
  kernel : BranchKernel
  reflectionPair : BsdfPowerPacket
  transmissionPair : BsdfPowerPacket

def atomicReflectionPair (kernel : BranchKernel) (eta : Bits) : Option BsdfPowerPacket :=
  if kernel.threshold=0 then some ⟨0,0⟩ else
    makeAtomicPowerPacket kernel.reflectionWeight (reflectionBranchProbability kernel.threshold) eta false

def atomicTransmissionPair (kernel : BranchKernel) (eta : Bits) (radiance : Bool) : Option BsdfPowerPacket :=
  if kernel.threshold=16777216 then some ⟨0,0⟩ else
    makeAtomicPowerPacket kernel.transmissionWeight (transmissionBranchProbability kernel.threshold) eta radiance

/-- Certify every nonempty branch before inspecting a sampling word. -/
def prepareAtomicBranchProposal (reflection transmission eta : Bits) (radiance : Bool) :
    Option AtomicBranchProposal := do
  let kernel ← finiteBranchKernel reflection transmission
  let rp ← atomicReflectionPair kernel eta
  let tp ← atomicTransmissionPair kernel eta radiance
  some ⟨kernel,rp,tp⟩

def sampleAtomicBranchProposal (proposal : AtomicBranchProposal) (word : UInt32) : AtomicBranchPacket :=
  let reflected := atomicReflection proposal.kernel word
  ⟨proposal.kernel,reflected,atomicBranchMass proposal.kernel word,
    if reflected then proposal.reflectionPair else proposal.transmissionPair⟩

theorem prepareAtomicBranchProposal_sound (reflection transmission eta : Bits) (radiance : Bool)
    (out : AtomicBranchProposal) (h : prepareAtomicBranchProposal reflection transmission eta radiance=some out) :
    finiteBranchKernel reflection transmission=some out.kernel ∧
    ∀ word, makeAtomicPowerPacket (branchEventF32 out.kernel word) (atomicBranchMass out.kernel word) eta
      (radiance && !(atomicReflection out.kernel word))=some (sampleAtomicBranchProposal out word).pair := by
  obtain ⟨kernel,hk,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨rp,hrp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨tp,htp,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  refine ⟨hk,?_⟩
  intro word
  have hs := finiteBranchKernel_sound reflection transmission kernel hk
  have hw : word.toNat/256<16777216 := by have := word.toNat_lt;omega
  by_cases hr : word.toNat/256<kernel.threshold
  · have hz : kernel.threshold≠0 := by omega
    rw [atomicReflectionPair,if_neg hz] at hrp
    simpa [branchEventF32,atomicBranchMass,atomicReflection,sampleAtomicBranchProposal,hr] using hrp
  · have hz : kernel.threshold≠16777216 := by omega
    rw [atomicTransmissionPair,if_neg hz] at htp
    simpa [branchEventF32,atomicBranchMass,atomicReflection,sampleAtomicBranchProposal,hr] using htp

def makeAtomicBranchPacket (reflection transmission eta : Bits) (word : UInt32)
    (radiance : Bool) : Option AtomicBranchPacket := do
  let proposal ← prepareAtomicBranchProposal reflection transmission eta radiance
  some (sampleAtomicBranchProposal proposal word)

theorem makeAtomicBranchPacket_acceptance_independent (reflection transmission eta : Bits)
    (word word' : UInt32) (radiance : Bool) :
    (makeAtomicBranchPacket reflection transmission eta word radiance).isSome=
      (makeAtomicBranchPacket reflection transmission eta word' radiance).isSome := by
  unfold makeAtomicBranchPacket
  cases prepareAtomicBranchProposal reflection transmission eta radiance <;> rfl

theorem makeAtomicBranchPacket_sound (reflection transmission eta : Bits) (word : UInt32)
    (radiance : Bool) (out : AtomicBranchPacket)
    (h : makeAtomicBranchPacket reflection transmission eta word radiance=some out) :
    finiteBranchKernel reflection transmission=some out.kernel ∧
    out.reflected=atomicReflection out.kernel word ∧ out.mass=atomicBranchMass out.kernel word ∧
    exponent out.mass<255 ∧ 0<value out.mass ∧ value out.mass≤1 ∧
    exponent out.pair.bsdf<255 ∧ exponent out.pair.power<255 ∧ 0≤(value out.pair.bsdf:ℝ) ∧
    0≤(value out.pair.power:ℝ) ∧
    (value out.pair.power:ℝ)≤(value (branchEventF32 out.kernel word):ℝ) ∧
    ((value out.pair.bsdf:ℝ)/(value out.mass:ℝ))/
      (if radiance && !out.reflected then (value eta:ℝ)^2 else 1)≤(value (branchEventF32 out.kernel word):ℝ) := by
  obtain ⟨proposal,hp,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hs := prepareAtomicBranchProposal_sound reflection transmission eta radiance proposal hp
  have hk := finiteBranchKernel_sound reflection transmission proposal.kernel hs.1
  have hm := atomicBranchMass_spec proposal.kernel word hk.1
  have hb := makeAtomicPowerPacket_sound _ _ _ _ (sampleAtomicBranchProposal proposal word).pair (hs.2 word)
  exact ⟨hs.1,rfl,rfl,hm.1,hm.2.1,hm.2.2.1,hb⟩

noncomputable def atomicBranchPower (reflection transmission eta : Bits) (word : UInt32)
    (radiance : Bool) : ℝ :=
  match makeAtomicBranchPacket reflection transmission eta word radiance with
  | none => 0
  | some out => value out.pair.power

theorem atomicBranchPower_word_budget (reflection transmission eta : Bits) (radiance : Bool)
    (kernel : BranchKernel) (hk : finiteBranchKernel reflection transmission=some kernel) :
    (∑ word ∈ Finset.range 4294967296, atomicBranchPower reflection transmission eta (UInt32.ofNat word) radiance)/
      (4294967296:ℝ)≤(value reflection:ℝ)+(value transmission:ℝ) := by
  have hs := finiteBranchKernel_sound reflection transmission kernel hk
  apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun w _ => ?_)) (by norm_num))
    ((branchEvent_word_average reflection transmission kernel hk).le.trans hs.2.2.2.2.2)
  cases hp : makeAtomicBranchPacket reflection transmission eta (UInt32.ofNat w) radiance with
  | none =>
    simp only [atomicBranchPower,hp,branchEventF32]
    split_ifs
    · exact hs.2.2.2.1
    · exact hs.2.2.2.2.1
  | some out =>
    have ho := makeAtomicBranchPacket_sound reflection transmission eta (UInt32.ofNat w) radiance out hp
    have he : out.kernel=kernel := Option.some.inj (ho.1.symm.trans hk)
    simpa only [atomicBranchPower,hp,he] using ho.2.2.2.2.2.2.2.2.2.2.1

end MtlxSpec.Certified
