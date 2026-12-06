import MtlxSpec.HalfCellReflection

/-! Whole-half-box regular normalized transmission coverage.
SPEC: MaterialX.PBRSpec.md L319-350
Input-box coverage is supplied by the geometric cell producer. TIR, delta and
uncertified critical/zero-length boxes reject through separate checked guards.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def halfTransmissionBoxEnv (box : HalfCellBox) (view : BitVec3) (eta : Bits) (incidence : Enclosure)
    (i : Nat) : Enclosure :=
  if i<6 then halfReflectionBoxEnv box view i else if i=6 then ⟨eta,eta⟩ else incidence

noncomputable def halfTransmissionRealEnv (half : Vec) (view : BitVec3) (eta : Bits) (i : Nat) : ℝ :=
  if i<6 then halfReflectionRealEnv half view i else if i=6 then value eta else dot view.realVector half

structure HalfTransmissionCellCertificate where
  reflection : HalfReflectionCellCertificate
  discriminant : Enclosure
  length : Enclosure
  x : Enclosure
  y : Enclosure
  z : Enclosure

def certifyHalfTransmissionCell (box : HalfCellBox) (view : BitVec3) (eta : Bits) : Option HalfTransmissionCellCertificate := do
  if exponent eta<255 ∧ 0<value eta ∧ eta≠oneBits then do
    let r ← certifyHalfReflectionCell box view
    let env := halfTransmissionBoxEnv box view eta r.incidence
    let d ← outgoingDiscriminantExpr.range env
    if 0<value d.lower then do
      let length ← transmissionLengthExpr.range env
      if 0<value length.lower then do
        let x ← (normalizedTransmissionComponentExpr 0).range env
        let y ← (normalizedTransmissionComponentExpr 1).range env
        let z ← (normalizedTransmissionComponentExpr 2).range env
        some ⟨r,d,length,x,y,z⟩
      else none
    else none
  else none

theorem certifyHalfTransmissionCell_sources (box : HalfCellBox) (view : BitVec3) (eta : Bits)
    (out : HalfTransmissionCellCertificate) (h : certifyHalfTransmissionCell box view eta=some out) :
    exponent eta<255 ∧ certifyHalfReflectionCell box view=some out.reflection ∧
    outgoingDiscriminantExpr.range (halfTransmissionBoxEnv box view eta out.reflection.incidence)=some out.discriminant ∧
    0<value out.discriminant.lower ∧
    transmissionLengthExpr.range (halfTransmissionBoxEnv box view eta out.reflection.incidence)=some out.length ∧
    0<value out.length.lower ∧
    (normalizedTransmissionComponentExpr 0).range (halfTransmissionBoxEnv box view eta out.reflection.incidence)=some out.x ∧
    (normalizedTransmissionComponentExpr 1).range (halfTransmissionBoxEnv box view eta out.reflection.incidence)=some out.y ∧
    (normalizedTransmissionComponentExpr 2).range (halfTransmissionBoxEnv box view eta out.reflection.incidence)=some out.z := by
  unfold certifyHalfTransmissionCell at h
  split_ifs at h with he
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨d,hd,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hp
  obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hlen
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨he.1,hr,hd,hp,hl,hlen,hx,hy,hz⟩

theorem normalizedTransmissionComponentExpr_real (env : Nat → ℝ) (k : Fin 3)
    (hc : env 7=dot ![env 3,env 4,env 5] ![env 0,env 1,env 2])
    (hg : 0 ≤ 1-(env 6)^2*(1-(env 7)^2)) :
    (normalizedTransmissionComponentExpr k).real env=
      normalizedReal (transmitted (env 6) ![env 3,env 4,env 5] ![env 0,env 1,env 2]) k := by
  have hr := transmittedVectorExpr_real env hc hg
  have hl := transmissionLengthExpr_real env
  rw [hr] at hl
  have hk : (transmittedComponentExpr k).real env=transmitted (env 6) ![env 3,env 4,env 5] ![env 0,env 1,env 2] k := by
    have hh := congrFun hr k
    fin_cases k <;> exact hh
  simp only [normalizedTransmissionComponentExpr,Expr.real,exprOne_real,hl,hk,normalizedReal]
  ring

theorem halfTransmissionCell_real_inputs (box : HalfCellBox) (view : BitVec3) (eta : Bits)
    (out : HalfTransmissionCellCertificate) (h : certifyHalfTransmissionCell box view eta=some out)
    (half : Vec) (hh : ∀ k, (box k).Contains (half k)) :
    ∀ i, (halfTransmissionBoxEnv box view eta out.reflection.incidence i).Contains (halfTransmissionRealEnv half view eta i) := by
  have hs := certifyHalfTransmissionCell_sources box view eta out h
  have hv := (certifyHalfReflectionCell_sources box view out.reflection hs.2.1).1
  have hr := halfReflectionRealEnv_contains box view half hv hh
  have hi := (halfReflectionCell_real box view out.reflection hs.2.1 half hh).1
  intro i
  unfold halfTransmissionBoxEnv halfTransmissionRealEnv
  split_ifs
  · exact hr i
  · exact ⟨⟨hs.1,hs.1⟩,le_rfl,le_rfl⟩
  · exact hi

private theorem realEnv_transmission_identity (half : Vec) (view : BitVec3) (eta : Bits) (k : Fin 3)
    (hg : 0 ≤ outgoingDiscriminantExpr.real (halfTransmissionRealEnv half view eta)) :
    (normalizedTransmissionComponentExpr k).real (halfTransmissionRealEnv half view eta)=
      normalizedReal (transmitted (value eta) view.realVector half) k := by
  have hc : halfTransmissionRealEnv half view eta 7=dot
      ![halfTransmissionRealEnv half view eta 3,halfTransmissionRealEnv half view eta 4,halfTransmissionRealEnv half view eta 5]
      ![halfTransmissionRealEnv half view eta 0,halfTransmissionRealEnv half view eta 1,halfTransmissionRealEnv half view eta 2] := by
    simp [halfTransmissionRealEnv,halfReflectionRealEnv,BitVec3.realVector,vecComponent,dot]
  have he := normalizedTransmissionComponentExpr_real (halfTransmissionRealEnv half view eta) k hc
    (by simpa only [outgoingDiscriminantExpr_real] using hg)
  have hv : ![halfTransmissionRealEnv half view eta 3,halfTransmissionRealEnv half view eta 4,halfTransmissionRealEnv half view eta 5]=view.realVector := by
    ext i;fin_cases i <;> simp [halfTransmissionRealEnv,halfReflectionRealEnv,BitVec3.realVector,vecComponent]
  have hh : ![halfTransmissionRealEnv half view eta 0,halfTransmissionRealEnv half view eta 1,halfTransmissionRealEnv half view eta 2]=half := by
    ext i;fin_cases i <;> simp [halfTransmissionRealEnv,halfReflectionRealEnv]
  rw [hv,hh] at he
  exact he

theorem halfTransmissionCell_real (box : HalfCellBox) (view : BitVec3) (eta : Bits)
    (out : HalfTransmissionCellCertificate) (h : certifyHalfTransmissionCell box view eta=some out)
    (half : Vec) (hh : ∀ k, (box k).Contains (half k)) :
    out.x.Contains (normalizedReal (transmitted (value eta) view.realVector half) 0) ∧
    out.y.Contains (normalizedReal (transmitted (value eta) view.realVector half) 1) ∧
    out.z.Contains (normalizedReal (transmitted (value eta) view.realVector half) 2) := by
  have hs := certifyHalfTransmissionCell_sources box view eta out h
  have he := halfTransmissionCell_real_inputs box view eta out h half hh
  have hd := Expr.range_sound _ _ _ he _ hs.2.2.1
  have hp : (0:ℝ)<(value out.discriminant.lower:ℝ) := by exact_mod_cast hs.2.2.2.1
  have hg := hp.trans_le hd.2.1
  have hx := Expr.range_sound _ _ _ he _ hs.2.2.2.2.2.2.1
  have hy := Expr.range_sound _ _ _ he _ hs.2.2.2.2.2.2.2.1
  have hz := Expr.range_sound _ _ _ he _ hs.2.2.2.2.2.2.2.2
  exact ⟨(congrArg out.x.Contains (realEnv_transmission_identity half view eta 0 hg.le)).mp hx,
    (congrArg out.y.Contains (realEnv_transmission_identity half view eta 1 hg.le)).mp hy,
    (congrArg out.z.Contains (realEnv_transmission_identity half view eta 2 hg.le)).mp hz⟩

theorem halfTransmissionCell_f32_inputs (box : HalfCellBox) (view : BitVec3) (eta : Bits)
    (out : HalfTransmissionCellCertificate) (h : certifyHalfTransmissionCell box view eta=some out)
    (half : BitVec3) (hf : half.Finite) (hh : ∀ k, (box k).Contains (half.realVector k)) :
    (∀ i, exponent (outgoingEnv half view eta (snellCosineF32 half view) i)<255) ∧
    ∀ i, (halfTransmissionBoxEnv box view eta out.reflection.incidence i).Contains
      (value (outgoingEnv half view eta (snellCosineF32 half view) i):ℝ) := by
  have hs := certifyHalfTransmissionCell_sources box view eta out h
  have hv := (certifyHalfReflectionCell_sources box view out.reflection hs.2.1).1
  have hi := (halfReflectionCell_f32 box view out.reflection hs.2.1 half hf hh).2.1
  have hcos : out.reflection.incidence.Contains (value (snellCosineF32 half view):ℝ) := by
    unfold snellCosineF32
    rw [halfReflectionCell_clamp_inactive box view out.reflection hs.2.1 half hf hh]
    exact hi
  constructor
  · intro i
    unfold outgoingEnv
    split_ifs
    · exact vecComponent_finite half hf _
    · exact vecComponent_finite view hv _
    · exact hs.1
    · exact (clampUnitF32_range _).1
  · intro i
    by_cases h3 : i<3
    · have ht := hh ⟨i,h3⟩
      have hcomp : (value (vecComponent half i):ℝ)=half.realVector ⟨i,h3⟩ := by interval_cases i <;> rfl
      rw [← hcomp] at ht
      simpa [halfTransmissionBoxEnv,halfReflectionBoxEnv,outgoingEnv,h3,show i<6 by omega] using ht
    · by_cases h6 : i<6
      · have f := vecComponent_finite view hv (i-3)
        have ht : (Enclosure.mk (vecComponent view (i-3)) (vecComponent view (i-3))).Contains
            (value (vecComponent view (i-3)):ℝ) := ⟨⟨f,f⟩,le_rfl,le_rfl⟩
        simpa [halfTransmissionBoxEnv,halfReflectionBoxEnv,outgoingEnv,h3,h6] using ht
      · by_cases he : i=6
        · subst i
          simpa [halfTransmissionBoxEnv,outgoingEnv] using
            (show (Enclosure.mk eta eta).Contains (value eta:ℝ) from ⟨⟨hs.1,hs.1⟩,le_rfl,le_rfl⟩)
        · simpa [halfTransmissionBoxEnv,outgoingEnv,h3,h6,he] using hcos

theorem halfTransmissionCell_f32 (box : HalfCellBox) (view : BitVec3) (eta : Bits)
    (out : HalfTransmissionCellCertificate) (h : certifyHalfTransmissionCell box view eta=some out)
    (half : BitVec3) (hf : half.Finite) (hh : ∀ k, (box k).Contains (half.realVector k)) :
    (transmittedF32 half view eta (snellCosineF32 half view)).Finite ∧
    0<(value (transmittedRawF32 half view eta (snellCosineF32 half view)).lengthF32:ℝ) ∧
    out.x.Contains (value (transmittedF32 half view eta (snellCosineF32 half view)).x:ℝ) ∧
    out.y.Contains (value (transmittedF32 half view eta (snellCosineF32 half view)).y:ℝ) ∧
    out.z.Contains (value (transmittedF32 half view eta (snellCosineF32 half view)).z:ℝ) := by
  have hs := certifyHalfTransmissionCell_sources box view eta out h
  have he := halfTransmissionCell_f32_inputs box view eta out h half hf hh
  have hl := Expr.range_f32_sound _ _ _ he.1 he.2 _ hs.2.2.2.2.1
  have hx := Expr.range_f32_sound _ _ _ he.1 he.2 _ hs.2.2.2.2.2.2.1
  have hy := Expr.range_f32_sound _ _ _ he.1 he.2 _ hs.2.2.2.2.2.2.2.1
  have hz := Expr.range_f32_sound _ _ _ he.1 he.2 _ hs.2.2.2.2.2.2.2.2
  have hp : (0:ℝ)<(value out.length.lower:ℝ) := by exact_mod_cast hs.2.2.2.2.2.1
  have hlen : transmissionLengthExpr.f32 (outgoingEnv half view eta (snellCosineF32 half view))=
      (transmittedRawF32 half view eta (snellCosineF32 half view)).lengthF32 := rfl
  rw [hlen] at hl
  exact ⟨⟨hx.1,hy.1,hz.1⟩,hp.trans_le hl.2.2.1,hx.2,hy.2,hz.2⟩

theorem halfTransmissionCell_real_length_positive (box : HalfCellBox) (view : BitVec3) (eta : Bits)
    (out : HalfTransmissionCellCertificate) (h : certifyHalfTransmissionCell box view eta=some out)
    (half : Vec) (hh : ∀ k, (box k).Contains (half k)) :
    0<transmissionLengthExpr.real (halfTransmissionRealEnv half view eta) := by
  have hs := certifyHalfTransmissionCell_sources box view eta out h
  have he := halfTransmissionCell_real_inputs box view eta out h half hh
  have hl := Expr.range_sound _ _ _ he _ hs.2.2.2.2.1
  have hp : (0:ℝ)<(value out.length.lower:ℝ) := by exact_mod_cast hs.2.2.2.2.2.1
  exact hp.trans_le hl.2.1

end MtlxSpec.Certified
