import MtlxSpec.AnisotropicLocalMatched

/-! Non-TIR refraction above the macro horizon has zero transmission masking.
The ideal raw norm is certified positive before interpreting its direction. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 3000000

def transmittedRawNormExpr : Expr :=
  .add (.add (exprSquare (transmittedComponentExpr 0)) (exprSquare (transmittedComponentExpr 1)))
    (exprSquare (transmittedComponentExpr 2))

theorem transmittedRawNormExpr_f32 (half view : BitVec3) (eta cosine : Bits) :
    transmittedRawNormExpr.f32 (outgoingEnv half view eta cosine)=
      (transmittedRawF32 half view eta cosine).normSquaredF32 := rfl

structure TransmissionHorizonGeometry where
  reflection : CheckedDirection
  direction : BitVec3
  discriminant : Enclosure
  rawNorm : Enclosure
  norm : Enclosure
  z : Enclosure

def prepareTransmissionHorizonGeometry (eta : Bits) (view half : BitVec3) : Option TransmissionHorizonGeometry := do
  if eta=oneBits then none else do
    let r ← checkedOutgoing localPositiveNormal view half eta true
    let cosine := clampUnitF32 (half.dotF32 view)
    let env := outgoingEnv half view eta cosine
    let disc ← outgoingDiscriminantRange eta cosine
    let sinSquared := outgoingSinSquaredExpr.f32 env
    if 0<value disc.lower ∧ exponent sinSquared<255 ∧ 0≤value sinSquared ∧ value sinSquared<1 then do
      let rawNorm ← exactProgramBounds transmittedRawNormExpr env
      if 0<value rawNorm.lower then do
        let direction := transmittedF32 half view eta cosine
        let norm ← vectorNormRange direction
        if normBand norm (1/32768) ∧ 0≤value direction.z then do
          let z ← exactProgramBounds (transmittedComponentExpr 2) env
          if 0≤value z.lower then some ⟨r,direction,disc,rawNorm,norm,z⟩ else none
        else none
      else none
    else none

theorem prepareTransmissionHorizonGeometry_sources (eta : Bits) (view half : BitVec3)
    (out : TransmissionHorizonGeometry) (h : prepareTransmissionHorizonGeometry eta view half=some out) :
    eta≠oneBits ∧ checkedOutgoing localPositiveNormal view half eta true=some out.reflection ∧
    out.direction=transmittedF32 half view eta (clampUnitF32 (half.dotF32 view)) ∧
    outgoingDiscriminantRange eta (clampUnitF32 (half.dotF32 view))=some out.discriminant ∧ 0<value out.discriminant.lower ∧
    exactProgramBounds transmittedRawNormExpr (outgoingEnv half view eta (clampUnitF32 (half.dotF32 view)))=some out.rawNorm ∧
    0<value out.rawNorm.lower ∧ vectorNormRange out.direction=some out.norm ∧ normBand out.norm (1/32768) ∧
    0≤value out.direction.z ∧
    exactProgramBounds (transmittedComponentExpr 2) (outgoingEnv half view eta (clampUnitF32 (half.dotF32 view)))=some out.z ∧ 0≤value out.z.lower := by
  unfold prepareTransmissionHorizonGeometry at h
  split_ifs at h with he
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨disc,hd,h⟩ := bindSome_exists _ _ _ h
  dsimp only at h
  split_ifs at h with hdpos
  obtain ⟨rawNorm,hq,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hqpos
  obtain ⟨norm,hn,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hb
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hzpos
  cases Option.some.inj h
  exact ⟨he,hr,rfl,hd,hdpos.1,hq,hqpos,hn,hb.1,hb.2,hz,hzpos⟩

private theorem reflectionInputs (eta : Bits) (view half : BitVec3) (out : CheckedDirection)
    (h : checkedOutgoing localPositiveNormal view half eta true=some out) :
    view.Finite ∧ half.Finite ∧ exponent eta<255 := by
  unfold checkedOutgoing at h
  obtain ⟨u,hi,h⟩ := bindSome_exists _ _ _ h
  cases u
  have hs := outgoingInputs_sound _ _ _ _ hi
  exact ⟨hs.2.1,hs.2.2.1,hs.2.2.2.1⟩

private theorem envFinite (eta : Bits) (view half : BitVec3) (hf : view.Finite ∧ half.Finite ∧ exponent eta<255) :
    ∀ i, exponent (outgoingEnv half view eta (clampUnitF32 (half.dotF32 view)) i)<255 := by
  intro i
  unfold outgoingEnv
  split_ifs
  · exact vecComponent_finite half hf.2.1 _
  · exact vecComponent_finite view hf.1 _
  · exact hf.2.2
  · exact (clampUnitF32_range _).1

theorem prepareTransmissionHorizonGeometry_sound (eta : Bits) (view half : BitVec3)
    (out : TransmissionHorizonGeometry) (h : prepareTransmissionHorizonGeometry eta view half=some out) :
    out.reflection.direction.Finite ∧ out.direction.Finite ∧
    |out.direction.normSquared-1|≤1/(32768:ℝ) ∧
    0<1-(value eta:ℝ)^2*(1-(value (clampUnitF32 (half.dotF32 view)):ℝ)^2) ∧
    0<transmittedRawNormExpr.real (fun i => (value (outgoingEnv half view eta (clampUnitF32 (half.dotF32 view)) i):ℝ)) ∧
    0≤(transmittedComponentExpr 2).real (fun i => (value (outgoingEnv half view eta (clampUnitF32 (half.dotF32 view)) i):ℝ)) ∧
    0≤(value out.direction.z:ℝ) := by
  rcases prepareTransmissionHorizonGeometry_sources eta view half out h with ⟨he,hr,hdir,hd,hdpos,hq,hqpos,hn,hband,hactual,hz,hz0⟩
  have hf := reflectionInputs eta view half out.reflection hr
  have hd' := outgoingDiscriminantRange_sound eta _ hf.2.2 (clampUnitF32_range _).1 out.discriminant hd
  have hq' := exactProgramBounds_sound _ _ (envFinite eta view half hf) out.rawNorm hq
  have hz' := exactProgramBounds_sound _ _ (envFinite eta view half hf) out.z hz
  have hn' := vectorNormBand_sound out.direction out.norm (1/32768) hn hband
  exact ⟨(checkedOutgoing_direction_sound _ _ _ _ true _ hr).1,hn'.1,by simpa using hn'.2,
    (by exact_mod_cast hdpos : (0:ℝ)<(value out.discriminant.lower:ℝ)).trans_le hd'.2.1,
    (by exact_mod_cast hqpos : (0:ℝ)<(value out.rawNorm.lower:ℝ)).trans_le hq'.2.1.2.1,
    (by exact_mod_cast hz0 : (0:ℝ)≤(value out.z.lower:ℝ)).trans hz'.2.1.2.1,by exact_mod_cast hactual⟩

structure AnisotropicTransmissionHorizon where
  geometry : TransmissionHorizonGeometry
  scalars : AnisotropicPowerScalars
  power : AnisotropicSingleProposal

def prepareAnisotropicTransmissionHorizon (ax ay eta : Bits) (view half : BitVec3) : Option AnisotropicTransmissionHorizon := do
  let geometry ← prepareTransmissionHorizonGeometry eta view half
  let scalars := anisotropicLocalScalars ax ay eta view half geometry.reflection.direction ⟨0,0,0⟩
  let power ← prepareAnisotropicSingleProposal scalars
  if power.kernel.threshold=16777216 then some ⟨geometry,scalars,power⟩ else none

theorem prepareAnisotropicTransmissionHorizon_sources (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicTransmissionHorizon) (h : prepareAnisotropicTransmissionHorizon ax ay eta view half=some out) :
    prepareTransmissionHorizonGeometry eta view half=some out.geometry ∧
    out.scalars=anisotropicLocalScalars ax ay eta view half out.geometry.reflection.direction ⟨0,0,0⟩ ∧
    prepareAnisotropicSingleProposal out.scalars=some out.power ∧ out.power.kernel.threshold=16777216 := by
  obtain ⟨geometry,hg,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨power,hp,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hk
  cases Option.some.inj h
  exact ⟨hg,rfl,hp,hk⟩

theorem prepareAnisotropicTransmissionHorizon_budget (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicTransmissionHorizon) (h : prepareAnisotropicTransmissionHorizon ax ay eta view half=some out) :
    branchKernelExpected out.power.kernel≤1 :=
  prepareAnisotropicSingleProposal_budget _ _ (prepareAnisotropicTransmissionHorizon_sources ax ay eta view half out h).2.2.1

theorem prepareAnisotropicTransmissionHorizon_all_words_reflected (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicTransmissionHorizon) (h : prepareAnisotropicTransmissionHorizon ax ay eta view half=some out) (word : UInt32) :
    word.toNat/256<out.power.kernel.threshold := by
  rw [(prepareAnisotropicTransmissionHorizon_sources ax ay eta view half out h).2.2.2]
  have hw := word.toNat_lt
  omega

theorem prepareTransmissionHorizonGeometry_mask_zero (eta : Bits) (view half : BitVec3)
    (out : TransmissionHorizonGeometry) (h : prepareTransmissionHorizonGeometry eta view half=some out)
    (ax ay lx ly : ℝ) :
    anisotropicMask ax ay (value view.x) (value view.y) (value view.z) lx ly
      (-((transmittedComponentExpr 2).real (fun i => (value (outgoingEnv half view eta (clampUnitF32 (half.dotF32 view)) i):ℝ))/
        Real.sqrt (transmittedRawNormExpr.real (fun i => (value (outgoingEnv half view eta (clampUnitF32 (half.dotF32 view)) i):ℝ)))))=0 ∧
    anisotropicMask ax ay (value view.x) (value view.y) (value view.z)
      (value out.direction.x) (value out.direction.y) (-(value out.direction.z:ℝ))=0 := by
  rcases prepareTransmissionHorizonGeometry_sound eta view half out h with ⟨hrf,htf,hn,hd,hq,hz,ha⟩
  constructor
  · apply anisotropicMask_zero_of_horizon
    exact neg_nonpos.mpr (div_nonneg hz (Real.sqrt_nonneg _))
  · exact anisotropicMask_zero_of_horizon _ _ _ _ _ _ _ _ (neg_nonpos.mpr ha)

inductive AnisotropicLocalExtendedPrepared where
  | prior (proposal : AnisotropicLocalIndexedPrepared)
  | transmissionHorizon (proposal : AnisotropicTransmissionHorizon)

def prepareAnisotropicLocalExtended (ax ay eta : Bits) (view half : BitVec3) : Option AnisotropicLocalExtendedPrepared :=
  match prepareAnisotropicLocalIndexed ax ay eta view half with
  | some p => some (.prior p)
  | none => (prepareAnisotropicTransmissionHorizon ax ay eta view half).map AnisotropicLocalExtendedPrepared.transmissionHorizon

def sampleAnisotropicLocalExtended (out : AnisotropicLocalExtendedPrepared) (word : UInt32) : AnisotropicLocalIndexedEvent :=
  match out with
  | .prior p => sampleAnisotropicLocalIndexed p word
  | .transmissionHorizon p => .prior (.scatter p.geometry.reflection.direction (anisotropicSingleEventF32 p.power word))

theorem prepareAnisotropicLocalExtended_preserves (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalIndexedPrepared) (h : prepareAnisotropicLocalIndexed ax ay eta view half=some out) :
    prepareAnisotropicLocalExtended ax ay eta view half=some (.prior out) := by
  simp [prepareAnisotropicLocalExtended,h]

theorem sampleAnisotropicLocalExtended_unit (out : AnisotropicLocalExtendedPrepared) (word : UInt32) :
    exponent (anisotropicLocalIndexedWeight (sampleAnisotropicLocalExtended out word))<255 ∧
    0≤(value (anisotropicLocalIndexedWeight (sampleAnisotropicLocalExtended out word)):ℝ) ∧
    (value (anisotropicLocalIndexedWeight (sampleAnisotropicLocalExtended out word)):ℝ)≤1 := by
  cases out with
  | prior p => exact sampleAnisotropicLocalIndexed_unit p word
  | transmissionHorizon p => exact anisotropicSingleEvent_unit p.power word

noncomputable def anisotropicLocalExtendedExpected : AnisotropicLocalExtendedPrepared → ℝ
  | .prior p => anisotropicLocalIndexedExpected p
  | .transmissionHorizon p => branchKernelExpected p.power.kernel

theorem prepareAnisotropicLocalExtended_budget (ax ay eta : Bits) (view half : BitVec3)
    (out : AnisotropicLocalExtendedPrepared) (h : prepareAnisotropicLocalExtended ax ay eta view half=some out) :
    anisotropicLocalExtendedExpected out≤1 := by
  unfold prepareAnisotropicLocalExtended at h
  cases hp : prepareAnisotropicLocalIndexed ax ay eta view half with
  | some p =>
    simp only [hp] at h
    cases Option.some.inj h
    exact prepareAnisotropicLocalIndexed_budget ax ay eta view half p hp
  | none =>
    cases ht : prepareAnisotropicTransmissionHorizon ax ay eta view half with
    | none => simp [hp,ht] at h
    | some p =>
      simp only [hp,ht,Option.map_some] at h
      cases Option.some.inj h
      exact prepareAnisotropicTransmissionHorizon_budget ax ay eta view half p ht

theorem transmittedRawNormExpr_real (env : Nat → ℝ) :
    transmittedRawNormExpr.real env=
      ((transmittedComponentExpr 0).real env)^2+((transmittedComponentExpr 1).real env)^2+((transmittedComponentExpr 2).real env)^2 := by
  simp only [transmittedRawNormExpr,Expr.real,exprSquare_real]

theorem prepareTransmissionHorizonGeometry_reference_normalization (eta : Bits) (view half : BitVec3)
    (out : TransmissionHorizonGeometry) (h : prepareTransmissionHorizonGeometry eta view half=some out) :
    0<Real.sqrt (transmittedRawNormExpr.real (fun i => (value (outgoingEnv half view eta (clampUnitF32 (half.dotF32 view)) i):ℝ))) := by
  rcases prepareTransmissionHorizonGeometry_sound eta view half out h with ⟨hrf,htf,hn,hd,hq,hz,ha⟩
  exact Real.sqrt_pos.mpr hq

end MtlxSpec.Certified
