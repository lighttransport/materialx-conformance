import MtlxSpec.FiniteNormalize

/-! Strict local NDF half-vector construction, matching reciprocal/scaling
normalization. World frames and outgoing reflection/refraction remain separate. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def ndf24HalfF32 (alpha azimuthWord radialWord : Bits) : BitVec3 :=
  (ndf24RawHalfF32 alpha azimuthWord radialWord).normalizeF32

def ndf24HalfCosF32 (alpha azimuthWord radialWord : Bits) : Bits :=
  clampUnitF32 (ndf24HalfF32 alpha azimuthWord radialWord).z

theorem ndf24Half_properties (alpha azimuthWord radialWord : Bits)
    (hf : exponent alpha<255) (h0 : 0≤value alpha) (h1 : value alpha≤1) :
    (ndf24HalfF32 alpha azimuthWord radialWord).Finite ∧
    |(ndf24HalfF32 alpha azimuthWord radialWord).normSquared-1|≤1/(32768:ℝ) ∧
    UnitF32 (ndf24HalfCosF32 alpha azimuthWord radialWord) ∧
    |(value (ndf24HalfCosF32 alpha azimuthWord radialWord):ℝ)-
      (value (ggxNdfCosF32 alpha (pcgUniform24Bits radialWord)):ℝ)|≤1/(131072:ℝ) := by
  let raw := ndf24RawHalfF32 alpha azimuthWord radialWord
  have hc := ggxNdfCosF32_word_finite_unit alpha radialWord hf h0 h1
  have hp := ndf24RawHalf_properties alpha azimuthWord radialWord hf h0 h1
  have hz : 0≤value raw.z ∧ value raw.z≤1 := hc.2
  have hn := rawVector_normalize_properties raw hp.1 hp.2.1 hp.2.2.1 hz hp.2.2.2
  have hcR : (0:ℝ)≤(value raw.z:ℝ) ∧ (value raw.z:ℝ)≤1 :=
    ⟨by exact_mod_cast hz.1,by exact_mod_cast hz.2⟩
  have hproj := clampUnitF32_error_le raw.normalizeF32.z (value raw.z:ℝ) hcR hn.1.2.2
  exact ⟨hn.1,hn.2.2,clampUnitF32_range _,hproj.trans hn.2.1⟩

end MtlxSpec.Certified
