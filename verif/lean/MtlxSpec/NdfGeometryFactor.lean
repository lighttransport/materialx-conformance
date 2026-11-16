import MtlxSpec.NdfGeometryFactory
import MtlxSpec.Ndf24WordLaw

/-! The checked normalized-cosine geometry factory feeds the existing shared factor
and the proved reserve for final rounded projected-power scaling. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def geometryFactoryFactor (alpha eta : Bits) (depth : Nat) (reserve : Bits) : Option Enclosure := do
  let certificate ← geometryFactoryCertificate alpha eta depth
  let upper ← certificate.binary32Upper
  jointFactor upper reserve

theorem geometryFactoryFactor_budget (alpha eta : Bits) (depth : Nat) (reserve : Bits)
    (azimuthWord : UInt32) (out : Enclosure) (h : geometryFactoryFactor alpha eta depth reserve=some out) :
    0≤(value out.lower:ℝ) ∧
    (value out.lower:ℝ)*(∫ t in (0:ℝ)..1, 2*t*geometryUnitPowerResponse alpha eta azimuthWord t)≤1-(value reserve:ℝ) := by
  obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
  have hi := (geometryFactoryCertificate_sound alpha eta depth certificate hc).2.1 azimuthWord
  have hb := (FixedIntegralBounds.binary32Upper_sound certificate _ hi upper hu).2
  exact ⟨(jointFactor_sound upper reserve out hf).2.2.2.1,jointFactor_budget upper reserve out _ hf hb⟩

theorem geometryFactoryFactor_scaled_budget (alpha eta : Bits) (depth : Nat)
    (azimuthWord : UInt32) (out : Enclosure) (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    (∫ t in (0:ℝ)..1, 2*t*scaledPowerResponse out.lower
      (fun t => sampledCosPowerF32 alpha eta (stagedGeometryCos alpha azimuthWord t)) t)≤1 := by
  have hb := geometryFactoryFactor_budget alpha eta depth powerScaleReserve azimuthWord out h
  have hfinite : exponent out.lower<255 := by
    obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
    exact (jointFactor_sound upper powerScaleReserve out hf).2.2.2.2.1.1
  have hp : Measurable (unitPowerResponse
      (fun t => sampledCosPowerF32 alpha eta (stagedGeometryCos alpha azimuthWord t))) :=
    geometryUnitPowerResponse_measurable alpha eta azimuthWord
  have hs : Measurable (scaledPowerResponse out.lower
      (fun t => sampledCosPowerF32 alpha eta (stagedGeometryCos alpha azimuthWord t))) :=
    stagedGeometryCos_response_measurable alpha azimuthWord
      (fun c => (value (scaleUnitF32 out.lower (sampledCosPowerF32 alpha eta c)):ℝ))
  have hb' : (value out.lower:ℝ)*
      (∫ t in (0:ℝ)..1, 2*t*unitPowerResponse
        (fun t => sampledCosPowerF32 alpha eta (stagedGeometryCos alpha azimuthWord t)) t)≤
        1-(pow2 (-23):ℝ) := by
    simpa only [unitPowerResponse,geometryUnitPowerResponse,powerScaleReserve_value] using hb.2
  exact scaleUnitF32_integral_budget out.lower _ hfinite (by exact_mod_cast hb.1) hp hs hb'

theorem geometryFactoryFactor_discrete_budget (alpha eta : Bits) (depth : Nat)
    (azimuthWord : UInt32) (out : Enclosure) (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ k ∈ Finset.range 16777216, (value (scaleUnitF32 out.lower
      (sampledCosPowerF32 alpha eta (directionCosFromScalar azimuthWord (ggxNdfCosF32 alpha (uniform24Bits k))))):ℝ))/(16777216:ℝ))≤1 := by
  rw [ndf24_discrete_cdf_transport alpha (fun c => (value (scaleUnitF32 out.lower (sampledCosPowerF32 alpha eta (directionCosFromScalar azimuthWord c))):ℝ))]
  exact geometryFactoryFactor_scaled_budget alpha eta depth azimuthWord out h

theorem geometryFactoryFactor_word_budget (alpha eta : Bits) (depth : Nat)
    (azimuthWord : UInt32) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ word ∈ Finset.range 4294967296, (value (scaleUnitF32 out.lower
      (sampledCosPowerF32 alpha eta (ndf24HalfCosF32 alpha azimuthWord (UInt32.ofNat word)))):ℝ))/(4294967296:ℝ))≤1 := by
  simp only [← directionCosFromScalar_word]
  rw [pcgWord_uniform_average (fun u => (value (scaleUnitF32 out.lower
    (sampledCosPowerF32 alpha eta (directionCosFromScalar azimuthWord (ggxNdfCosF32 alpha u)))):ℝ))]
  exact geometryFactoryFactor_discrete_budget alpha eta depth azimuthWord out h

/-- The same certificate covers the finite product law of two uniform words.
This is a counting statement, not a claim that successive PRNG states are independent. -/
theorem geometryFactoryFactor_two_word_budget (alpha eta : Bits) (depth : Nat)
    (out : Enclosure) (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ az ∈ Finset.range 4294967296,
      ((∑ radial ∈ Finset.range 4294967296, (value (scaleUnitF32 out.lower
        (sampledCosPowerF32 alpha eta (ndf24HalfCosF32 alpha (UInt32.ofNat az) (UInt32.ofNat radial)))):ℝ))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  apply (div_le_one (by norm_num : (0:ℝ)<4294967296)).2
  calc
    _ ≤ ∑ _az ∈ Finset.range 4294967296, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro az _
      exact geometryFactoryFactor_word_budget alpha eta depth (UInt32.ofNat az) out h
    _ = _ := by simp

end MtlxSpec.Certified
