import MtlxSpec.AnisotropicLocalHorizon

/-! A typed null event requires certified reflection horizon absence AND
certified TIR. It is distinct from an unresolved numerical proposal. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000

structure AnisotropicLocalNull where
  reflectionNorm : Enclosure
  reflectionZ : Enclosure
  discriminant : Enclosure

def prepareAnisotropicLocalNull (ax ay eta : Bits) (view half : BitVec3) : Option AnisotropicLocalNull := do
  if exponent ax<255 ∧ 0<value ax ∧ value ax≤1 ∧ exponent ay<255 ∧ 0<value ay ∧ value ay≤1 ∧ eta≠oneBits then do
    let _ ← outgoingInputs localPositiveNormal view half eta
    let norm ← vectorNormRange (reflectedF32 half view)
    if normBand norm (1/2048) then do
      let box ← exactProgramBounds (reflectedComponentExpr 2) (outgoingEnv half view 0 0)
      if value box.upper≤0 then do
        let disc ← outgoingDiscriminantRange eta (clampUnitF32 (half.dotF32 view))
        if value disc.upper≤0 then some ⟨norm,box,disc⟩ else none
      else none
    else none
  else none

theorem prepareAnisotropicLocalNull_sources (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalNull) (h : prepareAnisotropicLocalNull ax ay eta view half=some out) :
    eta≠oneBits ∧ outgoingInputs localPositiveNormal view half eta=some () ∧
    vectorNormRange (reflectedF32 half view)=some out.reflectionNorm ∧ normBand out.reflectionNorm (1/2048) ∧
    exactProgramBounds (reflectedComponentExpr 2) (outgoingEnv half view 0 0)=some out.reflectionZ ∧ value out.reflectionZ.upper≤0 ∧
    outgoingDiscriminantRange eta (clampUnitF32 (half.dotF32 view))=some out.discriminant ∧ value out.discriminant.upper≤0 := by
  unfold prepareAnisotropicLocalNull at h
  split_ifs at h with hr
  obtain ⟨u,hi,h⟩ := bindSome_exists _ _ _ h
  cases u
  obtain ⟨norm,hn,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hb
  obtain ⟨box,hbox,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hz
  obtain ⟨disc,hd,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with ht
  cases Option.some.inj h
  exact ⟨hr.2.2.2.2.2.2,hi,hn,hb,hbox,hz,hd,ht⟩

private theorem reflectionEnvFinite (view half : BitVec3) (hv : view.Finite) (hh : half.Finite) :
    ∀ i, exponent (outgoingEnv half view 0 0 i)<255 := by
  intro i
  unfold outgoingEnv
  split_ifs
  · exact vecComponent_finite half hh _
  · exact vecComponent_finite view hv _
  · norm_num [exponent,magnitude]
  · norm_num [exponent,magnitude]

theorem prepareAnisotropicLocalNull_absent (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalNull) (h : prepareAnisotropicLocalNull ax ay eta view half=some out) :
    (reflectedComponentExpr 2).real (fun i => (value (outgoingEnv half view 0 0 i):ℝ))≤0 ∧
    (value (reflectedF32 half view).z:ℝ)≤0 ∧
    1-(value eta:ℝ)^2*(1-(value (clampUnitF32 (half.dotF32 view)):ℝ)^2)≤0 := by
  have hs := prepareAnisotropicLocalNull_sources ax ay eta view half out h
  have hi := outgoingInputs_sound _ _ _ _ hs.2.1
  have hz := exactProgramBounds_sound _ _ (reflectionEnvFinite view half hi.2.1 hi.2.2.1) out.reflectionZ hs.2.2.2.2.1
  have hb : (value out.reflectionZ.upper:ℝ)≤0 := by exact_mod_cast hs.2.2.2.2.2.1
  have hd := outgoingDiscriminantRange_sound eta _ hi.2.2.2.1 (clampUnitF32_range _).1 out.discriminant hs.2.2.2.2.2.2.1
  exact ⟨hz.2.1.2.2.trans hb,hz.2.2.2.2.trans hb,hd.2.2.trans (by exact_mod_cast hs.2.2.2.2.2.2.2)⟩

theorem prepareAnisotropicLocalNull_geometry (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalNull) (h : prepareAnisotropicLocalNull ax ay eta view half=some out) :
    view.Finite ∧ half.Finite ∧ (reflectedF32 half view).Finite ∧
    |(reflectedF32 half view).normSquared-1|≤1/(2048:ℝ) := by
  have hs := prepareAnisotropicLocalNull_sources ax ay eta view half out h
  have hi := outgoingInputs_sound _ _ _ _ hs.2.1
  have hn := vectorNormBand_sound _ _ _ hs.2.2.1 hs.2.2.2.1
  exact ⟨hi.2.1,hi.2.2.1,hn.1,by simpa using hn.2⟩

/-- The decoded-reference R+T power is exactly zero for any transmission mask. -/
theorem prepareAnisotropicLocalNull_power_zero (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalNull) (h : prepareAnisotropicLocalNull ax ay eta view half=some out) (lx ly mt : ℝ) :
    nativeDielectricPowerFresnel (value eta) (value (clampUnitF32 (half.dotF32 view)))*
      anisotropicMask (value ax) (value ay) (value view.x) (value view.y) (value view.z) lx ly
        ((reflectedComponentExpr 2).real (fun i => (value (outgoingEnv half view 0 0 i):ℝ)))+
    (1-nativeDielectricPowerFresnel (value eta) (value (clampUnitF32 (half.dotF32 view))))*mt=0 := by
  have ha := prepareAnisotropicLocalNull_absent ax ay eta view half out h
  rw [anisotropicMask_zero_of_horizon _ _ _ _ _ _ _ _ ha.1,Transport.tir_fresnel _ _ ha.2.2]
  ring

inductive AnisotropicLocalPrepared where
  | scatter (proposal : AnisotropicLocalRouted)
  | null (certificate : AnisotropicLocalNull)

def prepareAnisotropicLocalEvent (ax ay eta : Bits) (view half : BitVec3) : Option AnisotropicLocalPrepared :=
  match prepareAnisotropicLocalRouted ax ay eta view half with
  | some p => some (.scatter p)
  | none => (prepareAnisotropicLocalNull ax ay eta view half).map AnisotropicLocalPrepared.null

inductive AnisotropicLocalEvent where
  | scatter (direction : BitVec3) (weight : Bits)
  | terminated

def sampleAnisotropicLocalEvent (out : AnisotropicLocalPrepared) (word : UInt32) : AnisotropicLocalEvent :=
  match out with
  | .scatter p => let s := sampleAnisotropicLocalRouted p word; .scatter s.1 s.2
  | .null _ => .terminated

def anisotropicLocalEventWeight : AnisotropicLocalEvent → Bits
  | .scatter _ weight => weight
  | .terminated => 0

theorem sampleAnisotropicLocalEvent_unit (out : AnisotropicLocalPrepared) (word : UInt32) :
    exponent (anisotropicLocalEventWeight (sampleAnisotropicLocalEvent out word))<255 ∧
    0≤(value (anisotropicLocalEventWeight (sampleAnisotropicLocalEvent out word)):ℝ) ∧
    (value (anisotropicLocalEventWeight (sampleAnisotropicLocalEvent out word)):ℝ)≤1 := by
  cases out with
  | scatter p => exact sampleAnisotropicLocalRouted_unit p word
  | null p => norm_num [sampleAnisotropicLocalEvent,anisotropicLocalEventWeight,exponent,magnitude,value,toRat,sign,magnitudeRat]

theorem prepareAnisotropicLocalEvent_preserves (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalRouted) (h : prepareAnisotropicLocalRouted ax ay eta view half=some out) :
    prepareAnisotropicLocalEvent ax ay eta view half=some (.scatter out) := by
  simp [prepareAnisotropicLocalEvent,h]

theorem sampleAnisotropicLocalEvent_null (out : AnisotropicLocalNull) (word : UInt32) :
    sampleAnisotropicLocalEvent (.null out) word=.terminated := rfl

theorem prepareAnisotropicLocalEvent_null_source (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalNull) (h : prepareAnisotropicLocalEvent ax ay eta view half=some (.null out)) :
    prepareAnisotropicLocalRouted ax ay eta view half=none ∧
    prepareAnisotropicLocalNull ax ay eta view half=some out := by
  unfold prepareAnisotropicLocalEvent at h
  cases hp : prepareAnisotropicLocalRouted ax ay eta view half with
  | some p => simp [hp] at h
  | none =>
    cases hn : prepareAnisotropicLocalNull ax ay eta view half with
    | none => simp [hp,hn] at h
    | some n =>
      simp only [hp,hn,Option.map_some] at h
      cases AnisotropicLocalPrepared.null.inj (Option.some.inj h)
      exact ⟨rfl,rfl⟩

noncomputable def anisotropicLocalPreparedExpected : AnisotropicLocalPrepared → ℝ
  | .scatter (.prior (.regular p)) => branchKernelExpected p.power.kernel
  | .scatter (.prior (.tir p)) => branchKernelExpected p.power.kernel
  | .scatter (.horizon p) => branchKernelExpected p.power.kernel
  | .null _ => 0

theorem prepareAnisotropicLocalEvent_budget (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalPrepared) (h : prepareAnisotropicLocalEvent ax ay eta view half=some out) :
    anisotropicLocalPreparedExpected out≤1 := by
  unfold prepareAnisotropicLocalEvent at h
  cases hp : prepareAnisotropicLocalRouted ax ay eta view half with
  | some p =>
    simp only [hp] at h
    cases Option.some.inj h
    have hb := prepareAnisotropicLocalRouted_budget ax ay eta view half p hp
    cases p with
    | prior p => cases p <;> exact hb
    | horizon p => exact hb
  | none =>
    cases hn : prepareAnisotropicLocalNull ax ay eta view half with
    | none => simp [hp,hn] at h
    | some n =>
      simp only [hp,hn,Option.map_some] at h
      cases Option.some.inj h
      norm_num [anisotropicLocalPreparedExpected]

end MtlxSpec.Certified
