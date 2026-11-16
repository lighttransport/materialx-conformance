import MtlxSpec.NormalizedCosInterval

/-! The energy response consumes the normalized local half cosine, not the
pre-normalization scalar. Azimuth is fixed but arbitrary in each CDF integral. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def directionCosFromScalar (azimuthWord cosine : Bits) : Bits :=
  clampUnitF32 ((polarRawF32 cosine (ndf24PhaseF32 azimuthWord)).normalizeF32.z)

theorem directionCosFromScalar_word (alpha azimuthWord radialWord : Bits) :
    directionCosFromScalar azimuthWord (ggxNdfCosF32 alpha (pcgUniform24Bits radialWord))=
      ndf24HalfCosF32 alpha azimuthWord radialWord := by
  simp only [directionCosFromScalar,ndf24HalfCosF32,ndf24HalfF32,ndf24RawHalfF32]

theorem directionCosFromScalar_properties (azimuthWord cosine : Bits) (hc : UnitF32 cosine) :
    UnitF32 (directionCosFromScalar azimuthWord cosine) ∧
      |(value (directionCosFromScalar azimuthWord cosine):ℝ)-(value cosine:ℝ)|≤1/(131072:ℝ) := by
  let raw := polarRawF32 cosine (ndf24PhaseF32 azimuthWord)
  have hp := polarRawF32_properties cosine _ hc (ndf24Phase_finite azimuthWord)
  have hz : 0≤value raw.z ∧ value raw.z≤1 := hc.2
  have hn := rawVector_normalize_properties raw hp.1 hp.2.1 hp.2.2.1 hz hp.2.2.2
  have hcR : (0:ℝ)≤(value raw.z:ℝ) ∧ (value raw.z:ℝ)≤1 :=
    ⟨by exact_mod_cast hz.1,by exact_mod_cast hz.2⟩
  have hproj := clampUnitF32_error_le raw.normalizeF32.z (value raw.z:ℝ) hcR hn.1.2.2
  exact ⟨clampUnitF32_range _,hproj.trans hn.2.1⟩

noncomputable def stagedGeometryCos (alpha azimuthWord : Bits) (t : ℝ) : Bits :=
  directionCosFromScalar azimuthWord (stagedNdf24Cos alpha t)

theorem stagedGeometryCos_response_measurable (alpha azimuthWord : Bits) (response : Bits → ℝ) :
    Measurable (fun t => response (stagedGeometryCos alpha azimuthWord t)) :=
  stagedNdf24Cos_response_measurable alpha (fun c => response (directionCosFromScalar azimuthWord c))

theorem stagedGeometryCos_properties (alpha azimuthWord : Bits) (t : ℝ)
    (hf : exponent alpha<255) (h0 : 0≤value alpha) (h1 : value alpha≤1) :
    UnitF32 (stagedGeometryCos alpha azimuthWord t) ∧
      |(value (stagedGeometryCos alpha azimuthWord t):ℝ)-(value (stagedNdf24Cos alpha t):ℝ)|≤1/(131072:ℝ) := by
  have hi := uniformGridIndex_lt 16777216 (by norm_num) (1-t^2)
  have hc := ggxNdfCosF32_grid_finite_unit alpha _ hf h0 h1 hi
  exact directionCosFromScalar_properties azimuthWord _ hc

end MtlxSpec.Certified
