import MtlxSpec.WorldTransmissionPacket

/-! Reflection half reconstruction, conditional NDF PDF and paired BSDF.
The geometric normalization uses eta=1 only to reuse V+wi; this is not a
transmission Jacobian or a delta classification. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def reflectionJacobianExpr : Expr :=
  .divide exprOne (.mul (.lit 0x40800000) transmissionOhExpr)
def reflectionNdfPdfExpr : Expr :=
  .divide (.mul (.var 9) (.mul evalGgxDExpr (.var 4))) (.mul (.lit 0x40800000) (.var 5))
def reflectionBsdfExpr : Expr :=
  .divide (.mul (.mul evalGgxDExpr evalG2Expr) evalFresnelExpr)
    (.mul (.mul (.lit 0x40800000) (.var 2)) (.var 3))

theorem reflectionJacobianExpr_real (env : Nat → ℝ) :
    reflectionJacobianExpr.real env=1/(4*transmissionOhExpr.real env) := by
  have hfour : value (0x40800000:Bits)=4 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
  simp [reflectionJacobianExpr,Expr.real,hfour]

theorem reflectionBsdfExpr_real (env : Nat → ℝ) :
    reflectionBsdfExpr.real env=Transport.reflectionKernel (evalGgxDExpr.real env)
      (evalFresnelExpr.real env) (evalG2Expr.real env) (env 2) (env 3) := by
  have hfour : value (0x40800000:Bits)=4 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
  simp only [reflectionBsdfExpr,Transport.reflectionKernel,Expr.real,hfour,Rat.cast_ofNat]
  ring

def checkReflectionGeometry (normal view outgoing : BitVec3) (alpha : Bits) : Option TransmissionGeometry := do
  let n ← vectorNormRange normal
  let v ← vectorNormRange view
  let w ← vectorNormRange outgoing
  if normBand n (1/1048576) ∧ normBand v (1/1048576) ∧ normBand w (1/2048) ∧
      exponent alpha<255 ∧ 0<value alpha ∧ value alpha≤1 then
    let nv ← vectorDotRange view normal
    let wn ← vectorDotRange outgoing normal
    if 0<value nv.lower ∧ 0<value wn.lower then
      let env := transmissionInput normal view outgoing alpha oneBits
      let jac ← reflectionJacobianExpr.range (fun i => ⟨env i,env i⟩)
      if 0<value jac.lower then
        let half := transmissionHalfF32 normal view outgoing alpha oneBits
        let hnorm ← vectorNormRange half
        if normBand hnorm (1/32768) then
          some ⟨half,transmissionRawNormExpr.f32 env,reflectionJacobianExpr.f32 env,jac⟩
        else none
      else none
    else none
  else none

theorem checkReflectionGeometry_sound (normal view outgoing : BitVec3) (alpha : Bits)
    (out : TransmissionGeometry) (h : checkReflectionGeometry normal view outgoing alpha=some out) :
    out.half.Finite ∧ |out.half.normSquared-1|≤1/(32768:ℝ) ∧
    exponent out.jacobian<255 ∧ 0<(value out.jacobian:ℝ) ∧
    out.jacobianBox.Contains (value out.jacobian:ℝ) ∧
    out.jacobianBox.Contains (reflectionJacobianExpr.real
      (fun i => (value (transmissionInput normal view outgoing alpha oneBits i):ℝ))) := by
  unfold checkReflectionGeometry at h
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
  have ho : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]
  have hfin := transmissionInput_finite normal view outgoing alpha oneBits hn'.1 hv'.1 hw'.1 hg.2.2.2.1 ho
  let env := transmissionInput normal view outgoing alpha oneBits
  have hi (i : Nat) : (Enclosure.mk (env i) (env i)).Contains (value (env i):ℝ) :=
    ⟨⟨hfin i,hfin i⟩,le_rfl,le_rfl⟩
  have hf := reflectionJacobianExpr.range_f32_sound _ env hfin hi jac hjac
  have hr := reflectionJacobianExpr.range_sound _ (fun i => (value (env i):ℝ)) hi jac hjac
  exact ⟨hh'.1,by simpa using hh'.2,hf.1,
    (by exact_mod_cast hjpos : (0:ℝ)<(value jac.lower:ℝ)).trans_le hf.2.2.1,hf.2,hr⟩

def reflectionBranchProbability (k : Nat) : Bits :=
  if k=16777216 then oneBits else uniform24Bits k

theorem reflectionBranchProbability_spec (k : Nat) (hk : k≤16777216) :
    exponent (reflectionBranchProbability k)<255 ∧
    value (reflectionBranchProbability k)=(k:Rat)/16777216 := by
  unfold reflectionBranchProbability
  split_ifs with he
  · subst k
    norm_num [oneBits,exponent,magnitude,value,toRat,sign,magnitudeRat,pow2]
  · have ht : k<16777216 := by omega
    simpa only [Nat.mod_eq_of_lt ht] using uniform24Bits_spec k

def preparedReflectionScalars (normal view outgoing : BitVec3) (alpha eta probability : Bits)
    (geometry : TransmissionGeometry) : TransmissionScalars :=
  let nh := normal.dotF32 geometry.half
  ![alpha,eta,normal.dotF32 view,normal.dotF32 outgoing,nh,view.dotF32 geometry.half,
    outgoing.dotF32 geometry.half,geometry.rawNorm,clampUnitF32 (mul nh nh).bits,probability,oneBits]

def pairedWorldReflection (factor alpha eta : Bits) (normal : BitVec3) (azimuth cosine : Bits)
    (word : UInt32) : Option WorldTransmissionPacket := do
  let scatter ← checkedWorldScatter factor alpha eta normal azimuth cosine word
  if scatter.kind=0 then
    let kernel ← checkedWorldKernel factor alpha eta normal azimuth cosine
    if 0<kernel.threshold ∧ kernel.threshold≤16777216 then
      let probability := reflectionBranchProbability kernel.threshold
      let geometry ← checkReflectionGeometry normal normal scatter.direction alpha
      let values := preparedReflectionScalars normal normal scatter.direction alpha eta probability geometry
      let pdfBox ← transmissionScalarRange reflectionNdfPdfExpr values
      if 0<value pdfBox.lower then
        let pdf := transmissionScalarF32 reflectionNdfPdfExpr values
        let outgoingCosine := values 3
        let pair ← makeBsdfPowerPacket scatter.weight pdf outgoingCosine eta false
        some ⟨scatter,pdf,outgoingCosine,pair⟩
      else none
    else none
  else none

theorem pairedWorldReflection_accepted (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (out : WorldTransmissionPacket)
    (h : pairedWorldReflection factor alpha eta normal azimuth cosine word=some out) :
    checkedWorldScatter factor alpha eta normal azimuth cosine word=some out.scatter ∧
    exponent out.pair.bsdf<255 ∧ exponent out.pair.power<255 ∧
    0≤(value out.pair.bsdf:ℝ) ∧ 0≤(value out.pair.power:ℝ) ∧
    (value out.pair.power:ℝ)≤(value out.scatter.weight:ℝ) ∧
    (value out.pair.bsdf:ℝ)*(value out.cosine:ℝ)/(value out.pdf:ℝ)≤(value out.scatter.weight:ℝ) := by
  unfold pairedWorldReflection at h
  obtain ⟨scatter,hs,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hkind
  obtain ⟨kernel,hk,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hthreshold
  obtain ⟨geometry,hg,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨pdfBox,hpdf,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hpos
  obtain ⟨pair,hpair,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hp := makeBsdfPowerPacket_sound _ _ _ _ false pair hpair
  refine ⟨hs,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,?_⟩
  simpa using hp.2.2.2.2.2

end MtlxSpec.Certified
