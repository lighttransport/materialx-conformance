import MtlxSpec.CheckedTransmissionScalars

/-! Checked reconstructed half vector and full native Jacobian program on
near-unit finite N/V/wi. eta=1 is rejected by this regular evaluator. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

structure TransmissionGeometry where
  half : BitVec3
  rawNorm : Bits
  jacobian : Bits
  jacobianBox : Enclosure
  deriving Repr, DecidableEq

def checkTransmissionGeometry (normal view outgoing : BitVec3) (alpha eta : Bits) : Option TransmissionGeometry := do
  let n ← vectorNormRange normal
  let v ← vectorNormRange view
  let w ← vectorNormRange outgoing
  if normBand n (1/1048576) ∧ normBand v (1/1048576) ∧ normBand w (1/32768) ∧
      exponent alpha<255 ∧ 0<value alpha ∧ value alpha≤1 ∧ exponent eta<255 ∧ 0<value eta ∧ eta≠oneBits then
    let nv ← vectorDotRange view normal
    let wn ← vectorDotRange outgoing normal
    if 0<value nv.lower ∧ value wn.upper<0 then
      let env := transmissionInput normal view outgoing alpha eta
      let jac ← transmissionJacobianExpr.range (fun i => ⟨env i,env i⟩)
      if 0<value jac.lower then
        let half := transmissionHalfF32 normal view outgoing alpha eta
        let hnorm ← vectorNormRange half
        if normBand hnorm (1/32768) then
          some ⟨half,transmissionRawNormExpr.f32 env,transmissionJacobianExpr.f32 env,jac⟩
        else none
      else none
    else none
  else none

theorem transmissionInput_finite (normal view outgoing : BitVec3) (alpha eta : Bits)
    (hn : normal.Finite) (hv : view.Finite) (hw : outgoing.Finite)
    (ha : exponent alpha<255) (he : exponent eta<255) (i : Nat) :
    exponent (transmissionInput normal view outgoing alpha eta i)<255 := by
  unfold transmissionInput
  split_ifs
  · exact vecComponent_finite normal hn _
  · exact vecComponent_finite view hv _
  · exact vecComponent_finite outgoing hw _
  · exact ha
  · exact he

theorem checkTransmissionGeometry_sound (normal view outgoing : BitVec3) (alpha eta : Bits)
    (out : TransmissionGeometry) (h : checkTransmissionGeometry normal view outgoing alpha eta=some out) :
    normal.Finite ∧ view.Finite ∧ outgoing.Finite ∧ out.half.Finite ∧
    |out.half.normSquared-1|≤1/(32768:ℝ) ∧ eta≠oneBits ∧
    exponent out.jacobian<255 ∧ 0<(value out.jacobian:ℝ) ∧
    out.jacobianBox.Contains (value out.jacobian:ℝ) ∧
    out.jacobianBox.Contains (transmissionJacobianExpr.real
      (fun i => (value (transmissionInput normal view outgoing alpha eta i):ℝ))) := by
  unfold checkTransmissionGeometry at h
  obtain ⟨n,hn,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨w,hw,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hg
  obtain ⟨nv,hnv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨wn,hwn,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hside
  obtain ⟨jac,hjac,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hjpos
  obtain ⟨hnorm,hh,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hnormbound
  cases Option.some.inj h
  have hn' := vectorNormBand_sound normal n _ hn hg.1
  have hv' := vectorNormBand_sound view v _ hv hg.2.1
  have hw' := vectorNormBand_sound outgoing w _ hw hg.2.2.1
  have hh' := vectorNormBand_sound _ hnorm _ hh hnormbound
  have hfin := transmissionInput_finite normal view outgoing alpha eta hn'.1 hv'.1 hw'.1 hg.2.2.2.1 hg.2.2.2.2.2.2.1
  let env := transmissionInput normal view outgoing alpha eta
  have hi (i : Nat) : (Enclosure.mk (env i) (env i)).Contains (value (env i):ℝ) :=
    ⟨⟨hfin i,hfin i⟩,le_rfl,le_rfl⟩
  have hf := transmissionJacobianExpr.range_f32_sound _ env hfin hi jac hjac
  have hr := transmissionJacobianExpr.range_sound _ (fun i => (value (env i):ℝ)) hi jac hjac
  refine ⟨hn'.1,hv'.1,hw'.1,hh'.1,by simpa using hh'.2,hg.2.2.2.2.2.2.2.2,
    hf.1,?_,hf.2,hr⟩
  exact (by exact_mod_cast hjpos : (0:ℝ)<(value jac.lower:ℝ)).trans_le hf.2.2.1

theorem checkTransmissionGeometry_schedule (normal view outgoing : BitVec3) (alpha eta : Bits)
    (out : TransmissionGeometry) (h : checkTransmissionGeometry normal view outgoing alpha eta=some out) :
    out.half=transmissionHalfF32 normal view outgoing alpha eta ∧
    out.rawNorm=transmissionRawNormExpr.f32 (transmissionInput normal view outgoing alpha eta) ∧
    out.jacobian=transmissionJacobianExpr.f32 (transmissionInput normal view outgoing alpha eta) := by
  unfold checkTransmissionGeometry at h
  obtain ⟨n,hn,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨w,hw,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hg
  obtain ⟨nv,hnv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨wn,hwn,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hside
  obtain ⟨jac,hjac,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hjpos
  obtain ⟨hnorm,hh,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hnormbound
  cases Option.some.inj h
  exact ⟨rfl,rfl,rfl⟩

def preparedTransmissionScalars (normal view outgoing : BitVec3) (alpha eta mixture glass : Bits)
    (geometry : TransmissionGeometry) : TransmissionScalars :=
  let nh := normal.dotF32 geometry.half
  ![alpha,eta,normal.dotF32 view,(normal.dotF32 outgoing) ^^^ 0x80000000,
    nh,view.dotF32 geometry.half,outgoing.dotF32 geometry.half,geometry.rawNorm,
    clampUnitF32 (mul nh nh).bits,mixture,glass]

theorem preparedTransmissionJacobian_eq (normal view outgoing : BitVec3) (alpha eta mixture glass : Bits)
    (geometry : TransmissionGeometry) (h : checkTransmissionGeometry normal view outgoing alpha eta=some geometry) :
    transmissionScalarF32 evalTransmissionJacobianExpr
      (preparedTransmissionScalars normal view outgoing alpha eta mixture glass geometry)=geometry.jacobian := by
  have hs := checkTransmissionGeometry_schedule normal view outgoing alpha eta geometry h
  rw [hs.2.2]
  simp only [transmissionScalarF32,transmissionScalarEnv,evalTransmissionJacobianExpr,
    preparedTransmissionScalars,exprSquare,Expr.f32]
  rw [hs.1,hs.2.1]
  rfl

structure CheckedTransmissionEval where
  geometry : TransmissionGeometry
  scalar : TransmissionScalarEval
  deriving Repr, DecidableEq

def checkTransmissionEval (normal view outgoing : BitVec3) (alpha eta mixture glass : Bits) : Option CheckedTransmissionEval := do
  let geometry ← checkTransmissionGeometry normal view outgoing alpha eta
  let scalar ← checkTransmissionScalars (preparedTransmissionScalars normal view outgoing alpha eta mixture glass geometry)
  some ⟨geometry,scalar⟩

theorem checkTransmissionEval_sound (normal view outgoing : BitVec3) (alpha eta mixture glass : Bits)
    (out : CheckedTransmissionEval) (h : checkTransmissionEval normal view outgoing alpha eta mixture glass=some out) :
    out.geometry.half.Finite ∧ eta≠oneBits ∧ exponent out.scalar.pdf<255 ∧
    exponent out.scalar.bsdf<255 ∧ exponent out.scalar.power<255 ∧
    0<(value out.scalar.pdf:ℝ) ∧ 0≤(value out.scalar.bsdf:ℝ) ∧ 0≤(value out.scalar.power:ℝ) ∧
    out.scalar.powerBox.Contains (value out.scalar.power:ℝ) := by
  unfold checkTransmissionEval at h
  obtain ⟨geometry,hg,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨scalar,hs,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hgeo := checkTransmissionGeometry_sound normal view outgoing alpha eta geometry hg
  have hscalar := checkTransmissionScalars_sound _ scalar hs
  exact ⟨hgeo.2.2.2.1,hgeo.2.2.2.2.2.1,hscalar.1,hscalar.2.1,hscalar.2.2.1,
    hscalar.2.2.2.2.1,hscalar.2.2.2.2.2.1,hscalar.2.2.2.2.2.2.1,hscalar.2.2.2.2.2.2.2.2.2.2.1⟩

theorem checkTransmissionEval_jacobian (normal view outgoing : BitVec3) (alpha eta mixture glass : Bits)
    (out : CheckedTransmissionEval) (h : checkTransmissionEval normal view outgoing alpha eta mixture glass=some out) :
    out.scalar.jacobian=out.geometry.jacobian := by
  unfold checkTransmissionEval at h
  obtain ⟨geometry,hg,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨scalar,hs,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  rw [checkTransmissionScalars_jacobian _ scalar hs]
  exact preparedTransmissionJacobian_eq normal view outgoing alpha eta mixture glass geometry hg

end MtlxSpec.Certified
