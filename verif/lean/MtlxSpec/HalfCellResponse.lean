import MtlxSpec.HalfCellTransmission

/-! Assemble geometric half-box coverage into anisotropic joint power boxes.
SPEC: MaterialX.PBRSpec.md L319-350
This is regular prepared joint power, not a density-matching or integral claim.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def outgoingResponseBox (ax ay eta : Bits) (view : BitVec3)
    (g : HalfTransmissionCellCertificate) (negativeZ : Enclosure) : AnisotropicResponseBox :=
  ![⟨ax,ax⟩,⟨ay,ay⟩,⟨eta,eta⟩,g.reflection.incidence,
    ⟨view.x,view.x⟩,⟨view.y,view.y⟩,⟨view.z,view.z⟩,
    g.reflection.x,g.reflection.y,g.reflection.z,g.x,g.y,negativeZ]

structure HalfResponseCellCertificate where
  geometry : HalfTransmissionCellCertificate
  negativeZ : Enclosure
  response : AnisotropicResponseCellCertificate

def certifyHalfResponseCell (box : HalfCellBox) (view : BitVec3) (ax ay eta : Bits) : Option HalfResponseCellCertificate := do
  if exponent ax<255 ∧ exponent ay<255 then do
    let g ← certifyHalfTransmissionCell box view eta
    let nz ← rangeNeg g.z
    let r ← certifyAnisotropicResponseCell (outgoingResponseBox ax ay eta view g nz)
    some ⟨g,nz,r⟩
  else none

theorem certifyHalfResponseCell_sources (box : HalfCellBox) (view : BitVec3) (ax ay eta : Bits)
    (out : HalfResponseCellCertificate) (h : certifyHalfResponseCell box view ax ay eta=some out) :
    exponent ax<255 ∧ exponent ay<255 ∧ certifyHalfTransmissionCell box view eta=some out.geometry ∧
    rangeNeg out.geometry.z=some out.negativeZ ∧
    certifyAnisotropicResponseCell (outgoingResponseBox ax ay eta view out.geometry out.negativeZ)=some out.response := by
  unfold certifyHalfResponseCell at h
  split_ifs at h with hf
  obtain ⟨g,hg,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨nz,hn,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hf.1,hf.2,hg,hn,hr⟩

noncomputable def halfCellIdealScalars (ax ay eta : Bits) (view : BitVec3) (half : Vec) : Fin 13 → ℝ :=
  preparedIdealResponseScalars ax ay eta view (dot view.realVector half)
    (reflected view.realVector half) (normalizedReal (transmitted (value eta) view.realVector half))

theorem halfResponseCell_real_inputs (box : HalfCellBox) (view : BitVec3) (ax ay eta : Bits)
    (out : HalfResponseCellCertificate) (h : certifyHalfResponseCell box view ax ay eta=some out)
    (half : Vec) (hh : ∀ k, (box k).Contains (half k)) :
    ∀ i, (outgoingResponseBox ax ay eta view out.geometry out.negativeZ i).Contains
      (halfCellIdealScalars ax ay eta view half i) := by
  have hs := certifyHalfResponseCell_sources box view ax ay eta out h
  have hg := certifyHalfTransmissionCell_sources box view eta out.geometry hs.2.2.1
  have hgr := certifyHalfReflectionCell_sources box view out.geometry.reflection hg.2.1
  have hr := halfReflectionCell_real box view out.geometry.reflection hg.2.1 half hh
  have ht := halfTransmissionCell_real box view eta out.geometry hs.2.2.1 half hh
  have hn := rangeNeg_sound _ _ _ ht.2.2 hs.2.2.2.1
  intro i
  fin_cases i <;> dsimp only [outgoingResponseBox,halfCellIdealScalars,preparedIdealResponseScalars]
  · exact ⟨⟨hs.1,hs.1⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hs.2.1,hs.2.1⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hg.1,hg.1⟩,le_rfl,le_rfl⟩
  · exact hr.1
  · exact ⟨⟨hgr.1.1,hgr.1.1⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hgr.1.2.1,hgr.1.2.1⟩,le_rfl,le_rfl⟩
  · exact ⟨⟨hgr.1.2.2,hgr.1.2.2⟩,le_rfl,le_rfl⟩
  · exact hr.2.1
  · exact hr.2.2.1
  · exact hr.2.2.2
  · exact ht.1
  · exact ht.2.1
  · exact hn

theorem halfResponseCell_real (box : HalfCellBox) (view : BitVec3) (ax ay eta : Bits)
    (out : HalfResponseCellCertificate) (h : certifyHalfResponseCell box view ax ay eta=some out)
    (half : Vec) (hh : ∀ k, (box k).Contains (half k)) :
    out.response.joint.Contains
      (anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))+
       anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))) := by
  have hs := certifyHalfResponseCell_sources box view ax ay eta out h
  have he := halfResponseCell_real_inputs box view ax ay eta out h half hh
  exact (anisotropicResponseCell_real _ out.response hs.2.2.2.2 _
    (fun i => he ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)).2.2

def halfCellFiniteScalars (ax ay eta : Bits) (view half : BitVec3) : AnisotropicPowerScalars :=
  anisotropicLocalScalars ax ay eta view half (reflectedF32 half view)
    (transmittedF32 half view eta (snellCosineF32 half view))

theorem halfResponseCell_f32_inputs (box : HalfCellBox) (view : BitVec3) (ax ay eta : Bits)
    (out : HalfResponseCellCertificate) (h : certifyHalfResponseCell box view ax ay eta=some out)
    (half : BitVec3) (hf : half.Finite) (hh : ∀ k, (box k).Contains (half.realVector k)) :
    (∀ i, exponent (halfCellFiniteScalars ax ay eta view half i)<255) ∧
    ∀ i, (outgoingResponseBox ax ay eta view out.geometry out.negativeZ i).Contains
      (value (halfCellFiniteScalars ax ay eta view half i):ℝ) := by
  have hs := certifyHalfResponseCell_sources box view ax ay eta out h
  have hg := certifyHalfTransmissionCell_sources box view eta out.geometry hs.2.2.1
  have hgr := certifyHalfReflectionCell_sources box view out.geometry.reflection hg.2.1
  have hr := halfReflectionCell_f32 box view out.geometry.reflection hg.2.1 half hf hh
  have ht := halfTransmissionCell_f32 box view eta out.geometry hs.2.2.1 half hf hh
  have hn := rangeNeg_float _ _ _ ht.1.2.2 ht.2.2.2.2 hs.2.2.2.1
  have hi : out.geometry.reflection.incidence.Contains (value (snellCosineF32 half view):ℝ) := by
    unfold snellCosineF32
    rw [halfReflectionCell_clamp_inactive box view out.geometry.reflection hg.2.1 half hf hh]
    exact hr.2.1
  constructor
  · intro i
    fin_cases i <;> dsimp only [halfCellFiniteScalars,anisotropicLocalScalars]
    · exact hs.1
    · exact hs.2.1
    · exact hg.1
    · exact (clampUnitF32_range _).1
    · exact hgr.1.1
    · exact hgr.1.2.1
    · exact hgr.1.2.2
    · exact hr.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2
    · exact ht.1.1
    · exact ht.1.2.1
    · exact hn.1
  · intro i
    fin_cases i <;> dsimp only [outgoingResponseBox,halfCellFiniteScalars,anisotropicLocalScalars]
    · exact ⟨⟨hs.1,hs.1⟩,le_rfl,le_rfl⟩
    · exact ⟨⟨hs.2.1,hs.2.1⟩,le_rfl,le_rfl⟩
    · exact ⟨⟨hg.1,hg.1⟩,le_rfl,le_rfl⟩
    · exact hi
    · exact ⟨⟨hgr.1.1,hgr.1.1⟩,le_rfl,le_rfl⟩
    · exact ⟨⟨hgr.1.2.1,hgr.1.2.1⟩,le_rfl,le_rfl⟩
    · exact ⟨⟨hgr.1.2.2,hgr.1.2.2⟩,le_rfl,le_rfl⟩
    · exact hr.2.2.1
    · exact hr.2.2.2.1
    · exact hr.2.2.2.2.1
    · exact ht.2.2.1
    · exact ht.2.2.2.1
    · exact hn.2

theorem halfResponseCell_f32 (box : HalfCellBox) (view : BitVec3) (ax ay eta : Bits)
    (out : HalfResponseCellCertificate) (h : certifyHalfResponseCell box view ax ay eta=some out)
    (half : BitVec3) (hf : half.Finite) (hh : ∀ k, (box k).Contains (half.realVector k)) :
    exponent (anisotropicJointResponseExpr.f32 (anisotropicPowerEnv (halfCellFiniteScalars ax ay eta view half)))<255 ∧
    out.response.joint.Contains (value (anisotropicJointResponseExpr.f32
      (anisotropicPowerEnv (halfCellFiniteScalars ax ay eta view half))):ℝ) := by
  have hs := certifyHalfResponseCell_sources box view ax ay eta out h
  have he := halfResponseCell_f32_inputs box view ax ay eta out h half hf hh
  have ht := anisotropicResponseCell_f32 _ out.response hs.2.2.2.2
    (anisotropicPowerEnv (halfCellFiniteScalars ax ay eta view half))
    (fun i => he.1 ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)
    (fun i => he.2 ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)
  exact ⟨ht.2.2.1,ht.2.2.2.2.2⟩

theorem halfResponseCell_real_budget (box : HalfCellBox) (view : BitVec3) (ax ay eta : Bits)
    (out : HalfResponseCellCertificate) (h : certifyHalfResponseCell box view ax ay eta=some out)
    (half : Vec) (hh : ∀ k, (box k).Contains (half k)) :
    let env := preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half)
    0 ≤ anisotropicReflectionPowerExpr.real env ∧ 0 ≤ anisotropicTransmissionPowerExpr.real env ∧
    anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env ≤ (responseCellRealUpperQ out.response:ℝ) := by
  have hs := certifyHalfResponseCell_sources box view ax ay eta out h
  have he := halfResponseCell_real_inputs box view ax ay eta out h half hh
  exact anisotropicResponseCell_real_unit _ out.response hs.2.2.2.2 _
    (fun i => he ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)

end MtlxSpec.Certified
