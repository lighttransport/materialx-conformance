import MtlxSpec.GenericGeometryCell
import MtlxSpec.NdfGeometryFactor
import MtlxSpec.FiniteBranchEvent

/-! Transfer the existing checked partition to accepted world cosines. The local
value on world rejection is an enclosure witness, not renderer fallback policy. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def worldProxyCos (normal : BitVec3) (azimuth cosine : Bits) : Bits :=
  match checkedWorldHalf normal azimuth cosine with
  | none => directionCosFromScalar azimuth cosine
  | some out => out.cosine

theorem worldProxyCos_properties (normal : BitVec3) (azimuth cosine : Bits) (hc : UnitF32 cosine) :
    UnitF32 (worldProxyCos normal azimuth cosine) ∧
    |(value (worldProxyCos normal azimuth cosine):ℝ)-(value cosine:ℝ)|≤1/(131072:ℝ) := by
  unfold worldProxyCos
  split
  next h => exact directionCosFromScalar_properties azimuth cosine hc
  next out h =>
    have hs := checkedWorldHalf_sound normal azimuth cosine out h
    exact ⟨hs.2.2.1,hs.2.2.2.2.2⟩

theorem geometryPartition_generic (alpha eta start : Bits) (stops : List Bits) (response : Bits → Bits)
    (hresponse : ∀ c, UnitF32 c → UnitF32 (response c) ∧
      |(value (response c):ℝ)-(value c:ℝ)|≤1/(131072:ℝ))
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (out : FixedIntegralBounds) (hc : geometryPartition alpha eta start stops=some out) :
    out.toRational.Contains (∫ t in (value start:ℝ)..1, 2*t*geometryGenericResponse response alpha eta t) :=
  geometryPartition_integral alpha eta start stops _ (geometryGenericResponse_measurable response alpha eta)
    (fun t _ => geometryGenericResponse_range response alpha eta t)
    (fun a b hfa hfb ha0 hab hb1 => FixedIntegralBounds.ofRational_contains _ _
      (geometryCell_generic alpha eta a b response hresponse hfAlpha hfEta hfa hfb ha ha1 he ha0 hab hb1)) out hc

theorem geometryFactoryCertificate_generic (alpha eta : Bits) (depth : Nat) (response : Bits → Bits)
    (hresponse : ∀ c, UnitF32 c → UnitF32 (response c) ∧
      |(value (response c):ℝ)-(value c:ℝ)|≤1/(131072:ℝ))
    (out : FixedIntegralBounds) (hc : geometryFactoryCertificate alpha eta depth=some out) :
    out.toRational.Contains (∫ t in (0:ℝ)..1, 2*t*geometryGenericResponse response alpha eta t) := by
  unfold geometryFactoryCertificate at hc
  split_ifs at hc with hp
  obtain ⟨bounds,hb,hc⟩ := bindSome_exists _ _ _ hc
  split_ifs at hc with hw
  cases Option.some.inj hc
  rw [geometryPartitionTail_eq] at hb
  have hf := geometryPartition_generic alpha eta 0 _ response hresponse hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 out hb
  have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
  simpa only [hz,Rat.cast_zero] using hf

theorem worldProxyFactoryFactor_budget (alpha eta : Bits) (depth : Nat) (reserve : Bits)
    (normal : BitVec3) (azimuth : Bits) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth reserve=some out) :
    0≤(value out.lower:ℝ) ∧
    (value out.lower:ℝ)*(∫ t in (0:ℝ)..1, 2*t*geometryGenericResponse (worldProxyCos normal azimuth) alpha eta t)≤1-(value reserve:ℝ) := by
  obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
  have hi := geometryFactoryCertificate_generic alpha eta depth (worldProxyCos normal azimuth)
    (worldProxyCos_properties normal azimuth) certificate hc
  have hb := (FixedIntegralBounds.binary32Upper_sound certificate _ hi upper hu).2
  exact ⟨(jointFactor_sound upper reserve out hf).2.2.2.1,jointFactor_budget upper reserve out _ hf hb⟩

theorem worldProxyFactoryFactor_scaled_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (azimuth : Bits) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    (∫ t in (0:ℝ)..1, 2*t*scaledPowerResponse out.lower
      (fun t => sampledCosPowerF32 alpha eta (worldProxyCos normal azimuth (stagedNdf24Cos alpha t))) t)≤1 := by
  have hb := worldProxyFactoryFactor_budget alpha eta depth powerScaleReserve normal azimuth out h
  have hfinite : exponent out.lower<255 := by
    obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
    exact (jointFactor_sound upper powerScaleReserve out hf).2.2.2.2.1.1
  have hp : Measurable (unitPowerResponse
      (fun t => sampledCosPowerF32 alpha eta (worldProxyCos normal azimuth (stagedNdf24Cos alpha t)))) :=
    geometryGenericResponse_measurable (worldProxyCos normal azimuth) alpha eta
  have hs : Measurable (scaledPowerResponse out.lower
      (fun t => sampledCosPowerF32 alpha eta (worldProxyCos normal azimuth (stagedNdf24Cos alpha t)))) :=
    stagedNdf24Cos_response_measurable alpha
      (fun c => (value (scaleUnitF32 out.lower (sampledCosPowerF32 alpha eta (worldProxyCos normal azimuth c))):ℝ))
  have hb' : (value out.lower:ℝ)*
      (∫ t in (0:ℝ)..1, 2*t*unitPowerResponse
        (fun t => sampledCosPowerF32 alpha eta (worldProxyCos normal azimuth (stagedNdf24Cos alpha t))) t)≤
        1-(pow2 (-23):ℝ) := by
    simpa only [unitPowerResponse,geometryGenericResponse,powerScaleReserve_value] using hb.2
  exact scaleUnitF32_integral_budget out.lower _ hfinite (by exact_mod_cast hb.1) hp hs hb'

theorem worldProxyFactoryFactor_word_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (azimuth : Bits) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ word ∈ Finset.range 4294967296, (value (scaleUnitF32 out.lower
      (sampledCosPowerF32 alpha eta (worldProxyCos normal azimuth (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat word)))))):ℝ))/(4294967296:ℝ))≤1 := by
  rw [pcgWord_uniform_average (fun u => (value (scaleUnitF32 out.lower
    (sampledCosPowerF32 alpha eta (worldProxyCos normal azimuth (ggxNdfCosF32 alpha u)))):ℝ))]
  rw [ndf24_discrete_cdf_transport alpha (fun c => (value (scaleUnitF32 out.lower
    (sampledCosPowerF32 alpha eta (worldProxyCos normal azimuth c))):ℝ))]
  exact worldProxyFactoryFactor_scaled_budget alpha eta depth normal azimuth out h

end MtlxSpec.Certified
