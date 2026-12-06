import MtlxSpec.AnisotropicLocalNull
import MtlxSpec.IndexMatchedPacket

/-! Exact eta=1 is a deterministic unit-mass atom, selected before reading
roughness or half-vector data. Nonmatched preparation remains unchanged. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000

inductive AnisotropicLocalIndexedPrepared where
  | prior (proposal : AnisotropicLocalPrepared)
  | matched (view : BitVec3)

def prepareAnisotropicLocalIndexed (ax ay eta : Bits) (view half : BitVec3) : Option AnisotropicLocalIndexedPrepared :=
  if eta=oneBits then do
    let _ ← indexMatchedPacket oneBits localPositiveNormal view
    some (.matched view)
  else (prepareAnisotropicLocalEvent ax ay eta view half).map AnisotropicLocalIndexedPrepared.prior

inductive AnisotropicLocalIndexedEvent where
  | prior (event : AnisotropicLocalEvent)
  | atom (direction : BitVec3)

def sampleAnisotropicLocalIndexed (out : AnisotropicLocalIndexedPrepared) (word : UInt32) : AnisotropicLocalIndexedEvent :=
  match out with
  | .prior p => .prior (sampleAnisotropicLocalEvent p word)
  | .matched view => .atom (indexMatchedDirection view)

def anisotropicLocalIndexedWeight : AnisotropicLocalIndexedEvent → Bits
  | .prior e => anisotropicLocalEventWeight e
  | .atom _ => oneBits

def anisotropicLocalIndexedAtomic : AnisotropicLocalIndexedEvent → Bool
  | .prior _ => false
  | .atom _ => true

def anisotropicLocalIndexedMass : AnisotropicLocalIndexedEvent → Option Bits
  | .prior _ => none
  | .atom _ => some oneBits

theorem prepareAnisotropicLocalIndexed_regular (ax ay eta : Bits) (view half : BitVec3) (he : eta≠oneBits) :
    prepareAnisotropicLocalIndexed ax ay eta view half=
      (prepareAnisotropicLocalEvent ax ay eta view half).map AnisotropicLocalIndexedPrepared.prior := by
  simp [prepareAnisotropicLocalIndexed,he]

theorem prepareAnisotropicLocalIndexed_matched_independent (ax ay ax' ay' : Bits) (view half half' : BitVec3) :
    prepareAnisotropicLocalIndexed ax ay oneBits view half=
      prepareAnisotropicLocalIndexed ax' ay' oneBits view half' := by
  simp [prepareAnisotropicLocalIndexed]

theorem prepareAnisotropicLocalIndexed_matched_source (ax ay eta : Bits) (view half outView : BitVec3)
    (h : prepareAnisotropicLocalIndexed ax ay eta view half=some (.matched outView)) :
    eta=oneBits ∧ outView=view ∧ ∃ packet, indexMatchedPacket oneBits localPositiveNormal view=some packet := by
  unfold prepareAnisotropicLocalIndexed at h
  split_ifs at h with he
  · obtain ⟨packet,hp,h⟩ := bindSome_exists _ _ _ h
    cases AnisotropicLocalIndexedPrepared.matched.inj (Option.some.inj h)
    exact ⟨he,rfl,packet,hp⟩
  · cases hp : prepareAnisotropicLocalEvent ax ay eta view half <;> simp [hp] at h

theorem prepareAnisotropicLocalIndexed_matched_geometry (ax ay eta : Bits) (view half outView : BitVec3)
    (h : prepareAnisotropicLocalIndexed ax ay eta view half=some (.matched outView)) :
    (indexMatchedDirection outView).Finite ∧
    (indexMatchedDirection outView).realVector= -view.realVector ∧
    |(indexMatchedDirection outView).normSquared-1|≤1/(1048576:ℝ) := by
  obtain ⟨he,hv,packet,hp⟩ := prepareAnisotropicLocalIndexed_matched_source ax ay eta view half outView h
  subst outView
  have hs := indexMatchedPacket_sound oneBits localPositiveNormal view packet hp
  have hd := indexMatchedDirection_sound view hs.2.1
  refine ⟨hd.1,hd.2.2,?_⟩
  unfold indexMatchedPacket at hp
  obtain ⟨n,hn,hp⟩ := bindSome_exists _ _ _ hp
  obtain ⟨v,hv,hp⟩ := bindSome_exists _ _ _ hp
  split_ifs at hp with hb
  have hv' := vectorNormBand_sound view v (1/1048576) hv hb.2.1
  rw [hd.2.1]
  simpa using hv'.2

theorem sampleAnisotropicLocalIndexed_matched (view : BitVec3) (word : UInt32) :
    sampleAnisotropicLocalIndexed (.matched view) word=.atom (indexMatchedDirection view) := rfl

theorem sampleAnisotropicLocalIndexed_matched_words (view : BitVec3) (word word' : UInt32) :
    sampleAnisotropicLocalIndexed (.matched view) word=sampleAnisotropicLocalIndexed (.matched view) word' := rfl

theorem sampleAnisotropicLocalIndexed_atom_contract (view : BitVec3) (word : UInt32) :
    anisotropicLocalIndexedAtomic (sampleAnisotropicLocalIndexed (.matched view) word)=true ∧
    anisotropicLocalIndexedMass (sampleAnisotropicLocalIndexed (.matched view) word)=some oneBits ∧
    anisotropicLocalIndexedWeight (sampleAnisotropicLocalIndexed (.matched view) word)=oneBits := by
  exact ⟨rfl,rfl,rfl⟩

theorem sampleAnisotropicLocalIndexed_unit (out : AnisotropicLocalIndexedPrepared) (word : UInt32) :
    exponent (anisotropicLocalIndexedWeight (sampleAnisotropicLocalIndexed out word))<255 ∧
    0≤(value (anisotropicLocalIndexedWeight (sampleAnisotropicLocalIndexed out word)):ℝ) ∧
    (value (anisotropicLocalIndexedWeight (sampleAnisotropicLocalIndexed out word)):ℝ)≤1 := by
  cases out with
  | prior p => exact sampleAnisotropicLocalEvent_unit p word
  | matched view =>
    change exponent oneBits<255 ∧ (0:ℝ)≤(value oneBits:ℝ) ∧ (value oneBits:ℝ)≤1
    constructor
    · norm_num [oneBits,exponent,magnitude]
    · norm_num [oneBits_value]

noncomputable def anisotropicLocalIndexedExpected : AnisotropicLocalIndexedPrepared → ℝ
  | .prior p => anisotropicLocalPreparedExpected p
  | .matched _ => 1

theorem prepareAnisotropicLocalIndexed_budget (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalIndexedPrepared) (h : prepareAnisotropicLocalIndexed ax ay eta view half=some out) :
    anisotropicLocalIndexedExpected out≤1 := by
  unfold prepareAnisotropicLocalIndexed at h
  split_ifs at h with he
  · obtain ⟨packet,hp,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    norm_num [anisotropicLocalIndexedExpected]
  · cases hp : prepareAnisotropicLocalEvent ax ay eta view half with
    | none => simp [hp] at h
    | some p =>
      simp only [hp,Option.map_some] at h
      cases Option.some.inj h
      exact prepareAnisotropicLocalEvent_budget ax ay eta view half p hp

theorem prepareAnisotropicLocalIndexed_preserves (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalPrepared) (he : eta≠oneBits)
    (h : prepareAnisotropicLocalEvent ax ay eta view half=some out) :
    prepareAnisotropicLocalIndexed ax ay eta view half=some (.prior out) := by
  simp [prepareAnisotropicLocalIndexed,he,h]

theorem prepareAnisotropicLocalIndexed_matched_accept (ax ay : Bits) (view half : BitVec3)
    (packet : WorldSurfacePacket) (h : indexMatchedPacket oneBits localPositiveNormal view=some packet) :
    prepareAnisotropicLocalIndexed ax ay oneBits view half=some (.matched view) := by
  simp [prepareAnisotropicLocalIndexed,h]

end MtlxSpec.Certified
