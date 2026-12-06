import MtlxSpec.AnisotropicLocalTir

/-! Certified reflection below the local horizon permits a transmission-only
proposal. Both the decoded real expression and rounded reflected Z must be
nonpositive. Failed reflection alone never establishes absence. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000

structure AnisotropicLocalHorizon where
  transmission : CheckedDirection
  reflectionNorm : Enclosure
  reflectionZ : Enclosure
  scalars : AnisotropicPowerScalars
  power : AnisotropicSingleProposal

def prepareAnisotropicLocalHorizon (ax ay eta : Bits) (view half : BitVec3) : Option AnisotropicLocalHorizon := do
  if eta=oneBits then none else do
    let t ← checkedOutgoing localPositiveNormal view half eta false
    let norm ← vectorNormRange (reflectedF32 half view)
    if normBand norm (1/2048) then do
      let box ← exactProgramBounds (reflectedComponentExpr 2) (outgoingEnv half view 0 0)
      if value box.upper≤0 then do
        let scalars := anisotropicLocalScalars ax ay eta view half ⟨0,0,0⟩ t.direction
        let p ← prepareAnisotropicSingleProposal scalars
        if p.kernel.threshold=0 then some ⟨t,norm,box,scalars,p⟩ else none
      else none
    else none

theorem prepareAnisotropicLocalHorizon_sources (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalHorizon) (h : prepareAnisotropicLocalHorizon ax ay eta view half=some out) :
    eta≠oneBits ∧ checkedOutgoing localPositiveNormal view half eta false=some out.transmission ∧
    vectorNormRange (reflectedF32 half view)=some out.reflectionNorm ∧ normBand out.reflectionNorm (1/2048) ∧
    exactProgramBounds (reflectedComponentExpr 2) (outgoingEnv half view 0 0)=some out.reflectionZ ∧
    value out.reflectionZ.upper≤0 ∧
    out.scalars=anisotropicLocalScalars ax ay eta view half ⟨0,0,0⟩ out.transmission.direction ∧
    prepareAnisotropicSingleProposal out.scalars=some out.power ∧ out.power.kernel.threshold=0 := by
  unfold prepareAnisotropicLocalHorizon at h
  split_ifs at h with he
  obtain ⟨t,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨norm,hn,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hb
  obtain ⟨box,hbox,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hz
  obtain ⟨p,hp,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hk
  cases Option.some.inj h
  exact ⟨he,ht,hn,hb,hbox,hz,rfl,hp,hk⟩

private theorem checkedOutgoing_input_finite (normal view half : BitVec3) (eta : Bits) (reflected : Bool)
    (out : CheckedDirection) (h : checkedOutgoing normal view half eta reflected=some out) :
    view.Finite ∧ half.Finite := by
  unfold checkedOutgoing at h
  obtain ⟨u,hi,h⟩ := bindSome_exists _ _ _ h
  cases u
  have hs := outgoingInputs_sound normal view half eta hi
  exact ⟨hs.2.1,hs.2.2.1⟩

private theorem reflectionEnv_finite (view half : BitVec3) (hv : view.Finite) (hh : half.Finite) :
    ∀ i, exponent (outgoingEnv half view 0 0 i)<255 := by
  intro i
  unfold outgoingEnv
  split_ifs
  · exact vecComponent_finite half hh _
  · exact vecComponent_finite view hv _
  · norm_num [exponent,magnitude]
  · norm_num [exponent,magnitude]

theorem prepareAnisotropicLocalHorizon_absent (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalHorizon) (h : prepareAnisotropicLocalHorizon ax ay eta view half=some out) :
    (reflectedComponentExpr 2).real (fun i => (value (outgoingEnv half view 0 0 i):ℝ))≤0 ∧
    (value (reflectedF32 half view).z:ℝ)≤0 := by
  have hs := prepareAnisotropicLocalHorizon_sources ax ay eta view half out h
  have hf := checkedOutgoing_input_finite _ _ _ _ false _ hs.2.1
  have hb := exactProgramBounds_sound (reflectedComponentExpr 2) _
    (reflectionEnv_finite view half hf.1 hf.2) out.reflectionZ hs.2.2.2.2.1
  have hz : (value out.reflectionZ.upper:ℝ)≤0 := by exact_mod_cast hs.2.2.2.2.2.1
  exact ⟨hb.2.1.2.2.trans hz,hb.2.2.2.2.trans hz⟩

theorem prepareAnisotropicLocalHorizon_reflection_norm (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalHorizon) (h : prepareAnisotropicLocalHorizon ax ay eta view half=some out) :
    (reflectedF32 half view).Finite ∧ |(reflectedF32 half view).normSquared-1|≤1/(2048:ℝ) := by
  have hs := prepareAnisotropicLocalHorizon_sources ax ay eta view half out h
  simpa using vectorNormBand_sound _ _ _ hs.2.2.1 hs.2.2.2.1

theorem prepareAnisotropicLocalHorizon_budget (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalHorizon) (h : prepareAnisotropicLocalHorizon ax ay eta view half=some out) :
    branchKernelExpected out.power.kernel≤1 :=
  prepareAnisotropicSingleProposal_budget _ _
    (prepareAnisotropicLocalHorizon_sources ax ay eta view half out h).2.2.2.2.2.2.2.1

def sampleAnisotropicLocalHorizon (out : AnisotropicLocalHorizon) (word : UInt32) : BitVec3 × Bits :=
  (out.transmission.direction,anisotropicSingleEventF32 out.power word)

theorem prepareAnisotropicLocalHorizon_all_words_transmitted (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalHorizon) (h : prepareAnisotropicLocalHorizon ax ay eta view half=some out) (word : UInt32) :
    ¬word.toNat/256<out.power.kernel.threshold := by
  rw [(prepareAnisotropicLocalHorizon_sources ax ay eta view half out h).2.2.2.2.2.2.2.2]
  omega

theorem anisotropicMask_zero_of_horizon (ax ay vx vy cv lx ly cl : ℝ) (hc : cl≤0) :
    anisotropicMask ax ay vx vy cv lx ly cl=0 := by
  simp [anisotropicMask,hc]

theorem prepareAnisotropicLocalHorizon_geometry (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalHorizon) (h : prepareAnisotropicLocalHorizon ax ay eta view half=some out) :
    out.transmission.direction.Finite ∧ |out.transmission.direction.normSquared-1|≤1/(2048:ℝ) ∧
    Transport.dot out.transmission.direction.realVector localPositiveNormal.realVector<0 := by
  exact checkedOutgoing_direction_sound _ _ _ _ false _
    (prepareAnisotropicLocalHorizon_sources ax ay eta view half out h).2.1

theorem prepareAnisotropicLocalHorizon_event_independent (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalHorizon) (h : prepareAnisotropicLocalHorizon ax ay eta view half=some out) (word : UInt32) :
    sampleAnisotropicLocalHorizon out word=
      (out.transmission.direction,clampUnitF32 out.power.kernel.transmissionWeight) := by
  have hk := prepareAnisotropicLocalHorizon_all_words_transmitted ax ay eta view half out h word
  simp [sampleAnisotropicLocalHorizon,anisotropicSingleEventF32,branchEventF32,hk]

inductive AnisotropicLocalRouted where
  | prior (proposal : AnisotropicLocalTyped)
  | horizon (proposal : AnisotropicLocalHorizon)

def prepareAnisotropicLocalRouted (ax ay eta : Bits) (view half : BitVec3) : Option AnisotropicLocalRouted :=
  match prepareAnisotropicLocalTyped ax ay eta view half with
  | some prior => some (.prior prior)
  | none => (prepareAnisotropicLocalHorizon ax ay eta view half).map AnisotropicLocalRouted.horizon

theorem prepareAnisotropicLocalRouted_preserves (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalTyped) (h : prepareAnisotropicLocalTyped ax ay eta view half=some out) :
    prepareAnisotropicLocalRouted ax ay eta view half=some (.prior out) := by
  simp [prepareAnisotropicLocalRouted,h]

def sampleAnisotropicLocalRouted (out : AnisotropicLocalRouted) (word : UInt32) : BitVec3 × Bits :=
  match out with
  | .prior p => sampleAnisotropicLocalTyped p word
  | .horizon p => sampleAnisotropicLocalHorizon p word

theorem sampleAnisotropicLocalRouted_unit (out : AnisotropicLocalRouted) (word : UInt32) :
    exponent (sampleAnisotropicLocalRouted out word).2<255 ∧
    0≤(value (sampleAnisotropicLocalRouted out word).2:ℝ) ∧
    (value (sampleAnisotropicLocalRouted out word).2:ℝ)≤1 := by
  cases out with
  | prior p => exact sampleAnisotropicLocalTyped_unit p word
  | horizon p => exact anisotropicSingleEvent_unit p.power word

theorem prepareAnisotropicLocalHorizon_ideal_mask_zero (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalHorizon) (h : prepareAnisotropicLocalHorizon ax ay eta view half=some out) (lx ly : ℝ) :
    anisotropicMask (value ax) (value ay) (value view.x) (value view.y) (value view.z) lx ly
      ((reflectedComponentExpr 2).real (fun i => (value (outgoingEnv half view 0 0 i):ℝ)))=0 :=
  anisotropicMask_zero_of_horizon _ _ _ _ _ _ _ _ (prepareAnisotropicLocalHorizon_absent ax ay eta view half out h).1

theorem prepareAnisotropicLocalHorizon_actual_mask_zero (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalHorizon) (h : prepareAnisotropicLocalHorizon ax ay eta view half=some out) :
    anisotropicMask (value ax) (value ay) (value view.x) (value view.y) (value view.z)
      (value (reflectedF32 half view).x) (value (reflectedF32 half view).y) (value (reflectedF32 half view).z)=0 :=
  anisotropicMask_zero_of_horizon _ _ _ _ _ _ _ _ (prepareAnisotropicLocalHorizon_absent ax ay eta view half out h).2

theorem prepareAnisotropicLocalRouted_budget (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalRouted) (h : prepareAnisotropicLocalRouted ax ay eta view half=some out) :
    (match out with
      | .prior (.regular p) => branchKernelExpected p.power.kernel
      | .prior (.tir p) => branchKernelExpected p.power.kernel
      | .horizon p => branchKernelExpected p.power.kernel)≤1 := by
  unfold prepareAnisotropicLocalRouted at h
  cases hp : prepareAnisotropicLocalTyped ax ay eta view half with
  | some p =>
    simp only [hp] at h
    cases Option.some.inj h
    have hb := prepareAnisotropicLocalTyped_budget ax ay eta view half p hp
    cases p <;> exact hb
  | none =>
    simp only [hp] at h
    cases ht : prepareAnisotropicLocalHorizon ax ay eta view half with
    | none => simp [ht] at h
    | some p =>
      simp only [ht,Option.map_some] at h
      cases Option.some.inj h
      exact prepareAnisotropicLocalHorizon_budget ax ay eta view half p ht

end MtlxSpec.Certified
