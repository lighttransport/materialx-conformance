import MtlxSpec.ScaledTransmissionExpr
import MtlxSpec.CheckedTransmissionGeometry

/-! Scaled reconstruction certificates cover the common real geometry and the
new actual rounded result separately; no unproved interval/f32 shortcut is used. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def exactProgramBounds (expr : Expr) (env : Nat → Bits) : Option Enclosure := do
  let ideal ← expr.exactRange (fun i => ⟨env i,env i⟩)
  let actual ← rangePoint (expr.f32 env)
  some (hull ideal actual)

theorem exactProgramBounds_sound (expr : Expr) (env : Nat → Bits)
    (hf : ∀ i, exponent (env i)<255) (out : Enclosure) (h : exactProgramBounds expr env=some out) :
    exponent (expr.f32 env)<255 ∧ out.Contains (expr.real (fun i => (value (env i):ℝ))) ∧
      out.Contains (value (expr.f32 env):ℝ) := by
  obtain ⟨ideal,hi,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨actual,ha,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hs := expr.exactRange_sound _ _ (fun i => ⟨⟨hf i,hf i⟩,le_rfl,le_rfl⟩) ideal hi
  have hp := rangePoint_sound _ actual ha
  exact ⟨hp.1,hull_contains_left ideal actual _ hs hp.2.1,hull_contains_right ideal actual _ hs.1 hp.2⟩

def checkScaledTransmissionGeometry (normal view outgoing : BitVec3) (alpha eta : Bits) : Option TransmissionGeometry := do
  let n ← vectorNormRange normal
  let v ← vectorNormRange view
  let w ← vectorNormRange outgoing
  if normBand n (1/1048576) ∧ normBand v (1/1048576) ∧ normBand w (1/32768) ∧
      exponent alpha<255 ∧ 0<value alpha ∧ value alpha≤1 ∧ exponent eta<255 ∧ 0<value eta ∧ eta≠oneBits then
    let nv ← vectorDotRange view normal
    let wn ← vectorDotRange outgoing normal
    if 0<value nv.lower ∧ value wn.upper<0 then
      let env := transmissionInput normal view outgoing alpha eta
      let norm ← scaledTransmissionNormExpr.exactRange (fun i => ⟨env i,env i⟩)
      if 0<value norm.lower then
        let jac ← exactProgramBounds scaledTransmissionJacobianExpr env
        if 0<value jac.lower then
          let half := scaledTransmissionHalfExpr.f32 env
          let hnorm ← vectorNormRange half
          if normBand hnorm (1/32768) then
            some ⟨half,scaledTransmissionSourceNormExpr.f32 env,scaledTransmissionJacobianExpr.f32 env,jac⟩
          else none
        else none
      else none
    else none
  else none

theorem checkScaledTransmissionGeometry_sound (normal view outgoing : BitVec3) (alpha eta : Bits)
    (out : TransmissionGeometry) (h : checkScaledTransmissionGeometry normal view outgoing alpha eta=some out) :
    normal.Finite ∧ view.Finite ∧ outgoing.Finite ∧ out.half.Finite ∧
    |out.half.normSquared-1|≤1/(32768:ℝ) ∧ eta≠oneBits ∧
    exponent out.jacobian<255 ∧ 0<(value out.jacobian:ℝ) ∧
    out.jacobianBox.Contains (value out.jacobian:ℝ) ∧
    out.jacobianBox.Contains (transmissionJacobianExpr.real
      (fun i => (value (transmissionInput normal view outgoing alpha eta i):ℝ))) := by
  unfold checkScaledTransmissionGeometry at h
  obtain ⟨n,hn,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨w,hw,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hg
  obtain ⟨nv,hnv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨wn,hwn,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hside
  obtain ⟨norm,hnorm,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hnormpos
  obtain ⟨jac,hjac,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hjpos
  obtain ⟨halfNorm,hh,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hband
  cases Option.some.inj h
  have hn' := vectorNormBand_sound normal n _ hn hg.1
  have hv' := vectorNormBand_sound view v _ hv hg.2.1
  have hw' := vectorNormBand_sound outgoing w _ hw hg.2.2.1
  have hh' := vectorNormBand_sound _ halfNorm _ hh hband
  have hf := transmissionInput_finite normal view outgoing alpha eta hn'.1 hv'.1 hw'.1 hg.2.2.2.1 hg.2.2.2.2.2.2.1
  let env := transmissionInput normal view outgoing alpha eta
  have hs := exactProgramBounds_sound scaledTransmissionJacobianExpr env hf jac hjac
  have hq := scaledTransmissionNormExpr.exactRange_sound (fun i => ⟨env i,env i⟩)
    (fun i => (value (env i):ℝ)) (fun i => ⟨⟨hf i,hf i⟩,le_rfl,le_rfl⟩) norm hnorm
  have he : (0:ℝ)<(value eta:ℝ) := by exact_mod_cast hg.2.2.2.2.2.2.2.1
  have hqpos : 0<scaledTransmissionNormExpr.real (fun i => (value (env i):ℝ)) :=
    (by exact_mod_cast hnormpos : (0:ℝ)<(value norm.lower:ℝ)).trans_le hq.2.1
  have hraw : 0<transmissionRawNormExpr.real (fun i => (value (env i):ℝ)) := by
    rw [scaledTransmissionNorm_real _ he.ne'] at hqpos
    exact pos_of_mul_pos_right hqpos (sq_nonneg _)
  have hr := hs.2.1
  rw [scaledTransmissionJacobian_real_eq _ he hraw] at hr
  exact ⟨hn'.1,hv'.1,hw'.1,hh'.1,by simpa using hh'.2,hg.2.2.2.2.2.2.2.2,
    hs.1,(by exact_mod_cast hjpos : (0:ℝ)<(value jac.lower:ℝ)).trans_le hs.2.2.2.1,hs.2.2,hr⟩

theorem checkScaledTransmissionGeometry_schedule (normal view outgoing : BitVec3) (alpha eta : Bits)
    (out : TransmissionGeometry) (h : checkScaledTransmissionGeometry normal view outgoing alpha eta=some out) :
    out.half=scaledTransmissionHalfExpr.f32 (transmissionInput normal view outgoing alpha eta) ∧
    out.rawNorm=scaledTransmissionSourceNormExpr.f32 (transmissionInput normal view outgoing alpha eta) ∧
    out.jacobian=scaledTransmissionJacobianExpr.f32 (transmissionInput normal view outgoing alpha eta) := by
  unfold checkScaledTransmissionGeometry at h
  obtain ⟨n,hn,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨w,hw,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  obtain ⟨nv,hnv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨wn,hwn,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  obtain ⟨norm,hnorm,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  obtain ⟨jac,hjac,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  obtain ⟨halfNorm,hh,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  cases Option.some.inj h
  exact ⟨rfl,rfl,rfl⟩

theorem preparedScaledTransmissionJacobian_eq (normal view outgoing : BitVec3) (alpha eta mixture glass : Bits)
    (geometry : TransmissionGeometry) (h : checkScaledTransmissionGeometry normal view outgoing alpha eta=some geometry) :
    transmissionScalarF32 evalTransmissionJacobianExpr
      (preparedTransmissionScalars normal view outgoing alpha eta mixture glass geometry)=geometry.jacobian := by
  have hs := checkScaledTransmissionGeometry_schedule normal view outgoing alpha eta geometry h
  rw [hs.2.2]
  simp only [transmissionScalarF32,transmissionScalarEnv,evalTransmissionJacobianExpr,
    preparedTransmissionScalars,exprSquare,Expr.f32]
  rw [hs.1,hs.2.1]
  rfl

def checkScaledTransmissionEval (normal view outgoing : BitVec3) (alpha eta mixture glass : Bits) : Option CheckedTransmissionEval := do
  let geometry ← checkScaledTransmissionGeometry normal view outgoing alpha eta
  let scalar ← checkTransmissionScalars (preparedTransmissionScalars normal view outgoing alpha eta mixture glass geometry)
  some ⟨geometry,scalar⟩

end MtlxSpec.Certified
