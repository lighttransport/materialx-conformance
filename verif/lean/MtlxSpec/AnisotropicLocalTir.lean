import MtlxSpec.AnisotropicLocalGeometry

/-! Certified TIR is a physical absent transmission branch. Numerical failure
alone never establishes absence. The finite grid threshold is certified before
sampling, so no word can select the absent candidate. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000

structure AnisotropicLocalTir where
  reflection : CheckedDirection
  discriminant : Enclosure
  scalars : AnisotropicPowerScalars
  power : AnisotropicSingleProposal

def prepareAnisotropicLocalTir (ax ay eta : Bits) (view half : BitVec3) : Option AnisotropicLocalTir := do
  if exponent eta<255 ∧ 0<value eta ∧ eta≠oneBits then do
    let box ← outgoingDiscriminantRange eta (clampUnitF32 (half.dotF32 view))
    if value box.upper≤0 then do
      let r ← checkedOutgoing localPositiveNormal view half eta true
      let scalars := anisotropicLocalScalars ax ay eta view half r.direction ⟨0,0,0⟩
      let p ← prepareAnisotropicSingleProposal scalars
      if p.kernel.threshold=16777216 then some ⟨r,box,scalars,p⟩ else none
    else none
  else none

theorem prepareAnisotropicLocalTir_sources (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalTir) (h : prepareAnisotropicLocalTir ax ay eta view half=some out) :
    exponent eta<255 ∧ 0<value eta ∧ eta≠oneBits ∧
    outgoingDiscriminantRange eta (clampUnitF32 (half.dotF32 view))=some out.discriminant ∧
    value out.discriminant.upper≤0 ∧
    checkedOutgoing localPositiveNormal view half eta true=some out.reflection ∧
    out.scalars=anisotropicLocalScalars ax ay eta view half out.reflection.direction ⟨0,0,0⟩ ∧
    prepareAnisotropicSingleProposal out.scalars=some out.power ∧ out.power.kernel.threshold=16777216 := by
  unfold prepareAnisotropicLocalTir at h
  split_ifs at h with he
  obtain ⟨box,hbox,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hb
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨p,hp,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hk
  cases Option.some.inj h
  exact ⟨he.1,he.2.1,he.2.2,hbox,hb,hr,rfl,hp,hk⟩

theorem prepareAnisotropicLocalTir_discriminant (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalTir) (h : prepareAnisotropicLocalTir ax ay eta view half=some out) :
    1-(value eta:ℝ)^2*(1-(value (clampUnitF32 (half.dotF32 view)):ℝ)^2)≤0 := by
  have hs := prepareAnisotropicLocalTir_sources ax ay eta view half out h
  have hb := outgoingDiscriminantRange_sound eta _ hs.1
    (clampUnitF32_range _).1 out.discriminant hs.2.2.2.1
  exact hb.2.2.trans (by exact_mod_cast hs.2.2.2.2.1)

theorem prepareAnisotropicLocalTir_budget (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalTir) (h : prepareAnisotropicLocalTir ax ay eta view half=some out) :
    branchKernelExpected out.power.kernel≤1 :=
  prepareAnisotropicSingleProposal_budget _ _
    (prepareAnisotropicLocalTir_sources ax ay eta view half out h).2.2.2.2.2.2.2.1

def sampleAnisotropicLocalTir (out : AnisotropicLocalTir) (word : UInt32) : BitVec3 × Bits :=
  (out.reflection.direction,anisotropicSingleEventF32 out.power word)

theorem prepareAnisotropicLocalTir_all_words_reflected (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalTir) (h : prepareAnisotropicLocalTir ax ay eta view half=some out) (word : UInt32) :
    word.toNat/256<out.power.kernel.threshold := by
  have hk := (prepareAnisotropicLocalTir_sources ax ay eta view half out h).2.2.2.2.2.2.2.2
  rw [hk]
  have hw := word.toNat_lt
  omega

theorem prepareAnisotropicLocalTir_event_independent (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalTir) (h : prepareAnisotropicLocalTir ax ay eta view half=some out) (word : UInt32) :
    sampleAnisotropicLocalTir out word=
      (out.reflection.direction,clampUnitF32 out.power.kernel.reflectionWeight) := by
  have hk := prepareAnisotropicLocalTir_all_words_reflected ax ay eta view half out h word
  simp [sampleAnisotropicLocalTir,anisotropicSingleEventF32,branchEventF32,hk]

theorem prepareAnisotropicLocalTir_geometry (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalTir) (h : prepareAnisotropicLocalTir ax ay eta view half=some out) :
    out.reflection.direction.Finite ∧ |out.reflection.direction.normSquared-1|≤1/(2048:ℝ) ∧
    0<Transport.dot out.reflection.direction.realVector localPositiveNormal.realVector := by
  exact checkedOutgoing_direction_sound _ _ _ _ true _
    (prepareAnisotropicLocalTir_sources ax ay eta view half out h).2.2.2.2.2.1

inductive AnisotropicLocalTyped where
  | regular (proposal : AnisotropicLocalProposal)
  | tir (proposal : AnisotropicLocalTir)

def prepareAnisotropicLocalTyped (ax ay eta : Bits) (view half : BitVec3) : Option AnisotropicLocalTyped :=
  match prepareAnisotropicLocal ax ay eta view half with
  | some regular => some (.regular regular)
  | none => (prepareAnisotropicLocalTir ax ay eta view half).map AnisotropicLocalTyped.tir

theorem prepareAnisotropicLocalTyped_preserves (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalProposal) (h : prepareAnisotropicLocal ax ay eta view half=some out) :
    prepareAnisotropicLocalTyped ax ay eta view half=some (.regular out) := by
  simp [prepareAnisotropicLocalTyped,h]

def sampleAnisotropicLocalTyped (out : AnisotropicLocalTyped) (word : UInt32) : BitVec3 × Bits :=
  match out with
  | .regular p => sampleAnisotropicLocal p word
  | .tir p => sampleAnisotropicLocalTir p word

theorem sampleAnisotropicLocalTyped_unit (out : AnisotropicLocalTyped) (word : UInt32) :
    exponent (sampleAnisotropicLocalTyped out word).2<255 ∧
    0≤(value (sampleAnisotropicLocalTyped out word).2:ℝ) ∧
    (value (sampleAnisotropicLocalTyped out word).2:ℝ)≤1 := by
  cases out with
  | regular p => exact anisotropicSingleEvent_unit p.power word
  | tir p => exact anisotropicSingleEvent_unit p.power word

theorem prepareAnisotropicLocalTyped_budget (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalTyped) (h : prepareAnisotropicLocalTyped ax ay eta view half=some out) :
    (match out with | .regular p => branchKernelExpected p.power.kernel
                    | .tir p => branchKernelExpected p.power.kernel)≤1 := by
  unfold prepareAnisotropicLocalTyped at h
  cases hp : prepareAnisotropicLocal ax ay eta view half with
  | some p =>
    simp only [hp] at h
    cases Option.some.inj h
    exact prepareAnisotropicLocal_budget ax ay eta view half p hp
  | none =>
    simp only [hp] at h
    cases ht : prepareAnisotropicLocalTir ax ay eta view half with
    | none => simp [ht] at h
    | some p =>
      simp only [ht,Option.map_some] at h
      cases Option.some.inj h
      exact prepareAnisotropicLocalTir_budget ax ay eta view half p ht

end MtlxSpec.Certified
