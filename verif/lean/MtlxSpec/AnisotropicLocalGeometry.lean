import MtlxSpec.AnisotropicSinglePower
import MtlxSpec.CheckedOutgoing

/-! Local-frame candidate adapter. The caller supplies a half vector; this does
not assert that a VNDF sampler has the matching density. Both regular branches
must pass geometry and power certification before any branch word is used. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000

def localPositiveNormal : BitVec3 := ⟨0,0,oneBits⟩

def anisotropicLocalScalars (ax ay eta : Bits) (view half reflection transmission : BitVec3) :
    AnisotropicPowerScalars := ![ax,ay,eta,clampUnitF32 (half.dotF32 view),
      view.x,view.y,view.z,reflection.x,reflection.y,reflection.z,
      transmission.x,transmission.y,negate transmission.z]

structure AnisotropicLocalProposal where
  reflection : CheckedDirection
  transmission : CheckedDirection
  scalars : AnisotropicPowerScalars
  power : AnisotropicSingleProposal

def prepareAnisotropicLocal (ax ay eta : Bits) (view half : BitVec3) : Option AnisotropicLocalProposal := do
  if eta=oneBits then none else do
    let r ← checkedOutgoing localPositiveNormal view half eta true
    let t ← checkedOutgoing localPositiveNormal view half eta false
    let scalars := anisotropicLocalScalars ax ay eta view half r.direction t.direction
    let p ← prepareAnisotropicSingleProposal scalars
    some ⟨r,t,scalars,p⟩

theorem prepareAnisotropicLocal_sources (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalProposal) (h : prepareAnisotropicLocal ax ay eta view half=some out) :
    eta≠oneBits ∧
    checkedOutgoing localPositiveNormal view half eta true=some out.reflection ∧
    checkedOutgoing localPositiveNormal view half eta false=some out.transmission ∧
    out.scalars=anisotropicLocalScalars ax ay eta view half out.reflection.direction out.transmission.direction ∧
    prepareAnisotropicSingleProposal out.scalars=some out.power := by
  unfold prepareAnisotropicLocal at h
  split_ifs at h with he
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨t,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨p,hp,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨he,hr,ht,rfl,hp⟩

theorem prepareAnisotropicLocal_geometry (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalProposal) (h : prepareAnisotropicLocal ax ay eta view half=some out) :
    out.reflection.direction.Finite ∧ out.transmission.direction.Finite ∧
    |out.reflection.direction.normSquared-1|≤1/(2048:ℝ) ∧
    |out.transmission.direction.normSquared-1|≤1/(2048:ℝ) ∧
    0<Transport.dot out.reflection.direction.realVector localPositiveNormal.realVector ∧
    Transport.dot out.transmission.direction.realVector localPositiveNormal.realVector<0 := by
  have hs := prepareAnisotropicLocal_sources ax ay eta view half out h
  have hr := checkedOutgoing_direction_sound _ _ _ _ true _ hs.2.1
  have ht := checkedOutgoing_direction_sound _ _ _ _ false _ hs.2.2.1
  exact ⟨hr.1,ht.1,hr.2.1,ht.2.1,hr.2.2,ht.2.2⟩

theorem prepareAnisotropicLocal_budget (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalProposal) (h : prepareAnisotropicLocal ax ay eta view half=some out) :
    branchKernelExpected out.power.kernel≤1 :=
  prepareAnisotropicSingleProposal_budget _ _ (prepareAnisotropicLocal_sources ax ay eta view half out h).2.2.2.2

theorem prepareAnisotropicLocal_roundoff (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalProposal) (h : prepareAnisotropicLocal ax ay eta view half=some out) :
    (value out.power.power.allocation.reflection:ℝ)+(value out.power.power.allocation.transmission:ℝ)≤
      anisotropicReflectionPowerExpr.real (fun i => (value (anisotropicPowerEnv out.scalars i):ℝ))+
      anisotropicTransmissionPowerExpr.real (fun i => (value (anisotropicPowerEnv out.scalars i):ℝ))+1/(32768:ℝ) :=
  prepareAnisotropicSingleProposal_roundoff_reserve _ _ (prepareAnisotropicLocal_sources ax ay eta view half out h).2.2.2.2

def sampleAnisotropicLocal (out : AnisotropicLocalProposal) (word : UInt32) : BitVec3 × Bits :=
  let reflected := word.toNat/256<out.power.kernel.threshold
  (if reflected then out.reflection.direction else out.transmission.direction,
    anisotropicSingleEventF32 out.power word)

end MtlxSpec.Certified
