import MtlxSpec.Ndf24Transport

/-! The checked concrete NDF scalar factory feeds the existing shared factor
and the proved reserve for final rounded projected-power scaling. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def ndf24FactoryFactor (alpha eta : Bits) (depth : Nat) (reserve : Bits) : Option Enclosure := do
  let certificate ← ndf24FactoryCertificate alpha eta depth
  let upper ← certificate.binary32Upper
  jointFactor upper reserve

theorem ndf24FactoryFactor_budget (alpha eta : Bits) (depth : Nat) (reserve : Bits)
    (out : Enclosure) (h : ndf24FactoryFactor alpha eta depth reserve=some out) :
    0≤(value out.lower:ℝ) ∧
    (value out.lower:ℝ)*(∫ t in (0:ℝ)..1, 2*t*ndf24UnitPowerResponse alpha eta t)≤1-(value reserve:ℝ) := by
  obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
  have hi := (ndf24FactoryCertificate_sound alpha eta depth certificate hc).2.1
  have hb := (FixedIntegralBounds.binary32Upper_sound certificate _ hi upper hu).2
  exact ⟨(jointFactor_sound upper reserve out hf).2.2.2.1,jointFactor_budget upper reserve out _ hf hb⟩

theorem ndf24FactoryFactor_scaled_budget (alpha eta : Bits) (depth : Nat)
    (out : Enclosure) (h : ndf24FactoryFactor alpha eta depth powerScaleReserve=some out) :
    (∫ t in (0:ℝ)..1, 2*t*scaledPowerResponse out.lower
      (fun t => sampledCosPowerF32 alpha eta (stagedNdf24Cos alpha t)) t)≤1 := by
  have hb := ndf24FactoryFactor_budget alpha eta depth powerScaleReserve out h
  have hfinite : exponent out.lower<255 := by
    obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
    exact (jointFactor_sound upper powerScaleReserve out hf).2.2.2.2.1.1
  have hp : Measurable (unitPowerResponse
      (fun t => sampledCosPowerF32 alpha eta (stagedNdf24Cos alpha t))) :=
    ndf24UnitPowerResponse_measurable alpha eta
  have hs : Measurable (scaledPowerResponse out.lower
      (fun t => sampledCosPowerF32 alpha eta (stagedNdf24Cos alpha t))) :=
    stagedNdf24Cos_response_measurable alpha
      (fun c => (value (scaleUnitF32 out.lower (sampledCosPowerF32 alpha eta c)):ℝ))
  have hb' : (value out.lower:ℝ)*
      (∫ t in (0:ℝ)..1, 2*t*unitPowerResponse
        (fun t => sampledCosPowerF32 alpha eta (stagedNdf24Cos alpha t)) t)≤
        1-(pow2 (-23):ℝ) := by
    simpa only [unitPowerResponse,ndf24UnitPowerResponse,powerScaleReserve_value] using hb.2
  exact scaleUnitF32_integral_budget out.lower _ hfinite (by exact_mod_cast hb.1) hp hs hb'

theorem ndf24FactoryFactor_discrete_budget (alpha eta : Bits) (depth : Nat)
    (out : Enclosure) (h : ndf24FactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ k ∈ Finset.range 16777216, (value (scaleUnitF32 out.lower
      (sampledCosPowerF32 alpha eta (ggxNdfCosF32 alpha (uniform24Bits k)))):ℝ))/(16777216:ℝ))≤1 := by
  rw [ndf24_discrete_cdf_transport alpha (fun c => (value (scaleUnitF32 out.lower (sampledCosPowerF32 alpha eta c)):ℝ))]
  exact ndf24FactoryFactor_scaled_budget alpha eta depth out h

end MtlxSpec.Certified
