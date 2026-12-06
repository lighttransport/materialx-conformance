import MtlxSpec.RealBinary32Input

/-! A concrete real RNE input removes the earlier abstract measurability and
cell-compatibility hypotheses from the normal projected-power theorem. This
still does not identify a native sampler or an outgoing BRDF/PDF schedule. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem roundUnit_normalResponse_measurable (alpha eta : Bits) :
    Measurable (normalUnitResponse alpha eta roundUnitReal) := by
  change Measurable (fun t => (value (normalUnitPowerF32 (pack false (unitInputIndex t)) alpha eta):ℝ))
  exact unitInput_response_measurable (fun n => (value (normalUnitPowerF32 (pack false n) alpha eta):ℝ))

theorem roundUnit_scaledResponse_measurable (alpha eta factor : Bits) :
    Measurable (scaledPowerResponse factor (fun t => normalPowerF32 (roundUnitReal t) alpha eta)) := by
  change Measurable (fun t => (value (scaleUnitF32 factor (normalPowerF32 (pack false (unitInputIndex t)) alpha eta)):ℝ))
  exact unitInput_response_measurable (fun n => (value (scaleUnitF32 factor (normalPowerF32 (pack false n) alpha eta)):ℝ))

theorem fixedPartition_roundUnit_compatible (alpha eta start : Bits) (stops : List Bits)
    (out : FixedIntegralBounds) (h : fixedNormalPartitionBounds alpha eta start stops=some out) :
    partitionInputCompatible roundUnitReal start stops := by
  induction stops generalizing start out with
  | nil => trivial
  | cons stop rest ih =>
    simp only [fixedNormalPartitionBounds] at h
    split_ifs at h with hs
    · obtain ⟨tail,ht,_⟩ := bindSome_exists _ _ _ h
      exact ⟨roundUnitReal_inputCompatible start stop hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2,
        ih stop tail ht⟩

theorem fixedCertificate_roundUnit_compatible (alpha eta : Bits) (stops : List Bits)
    (out : FixedIntegralBounds) (h : fixedNormalAlbedoCertificate alpha eta stops=some out) :
    partitionInputCompatible roundUnitReal 0 stops := by
  unfold fixedNormalAlbedoCertificate at h
  simp only [fixedNormalPartitionTail_eq] at h
  split_ifs at h
  · obtain ⟨bounds,hb,_⟩ := bindSome_exists _ _ _ h
    exact fixedPartition_roundUnit_compatible alpha eta 0 stops bounds hb

theorem fixedCertificate_roundUnit_sound (alpha eta : Bits) (stops : List Bits)
    (out : FixedIntegralBounds) (h : fixedNormalAlbedoCertificate alpha eta stops=some out) :
    out.toRational.Contains (∫ t in (0:ℝ)..1, 2*t*normalUnitResponse alpha eta roundUnitReal t) ∧
      (out.toRational.upper:ℝ)-(out.toRational.lower:ℝ)≤(1:ℝ)/5000 :=
  fixedNormalCertificate_hybrid_sound alpha eta stops roundUnitReal
    (roundUnit_normalResponse_measurable alpha eta) out h
    (fixedCertificate_roundUnit_compatible alpha eta stops out h)

theorem fixedCertificate_roundUnit_error (alpha eta : Bits) (stops : List Bits)
    (out : FixedIntegralBounds) (h : fixedNormalAlbedoCertificate alpha eta stops=some out) :
    |(∫ t in (0:ℝ)..1, 2*t*normalUnitResponse alpha eta roundUnitReal t)-
      (∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t)|≤(1:ℝ)/5000 :=
  fixedNormalCertificate_hybrid_error alpha eta stops roundUnitReal
    (roundUnit_normalResponse_measurable alpha eta) out h
    (fixedCertificate_roundUnit_compatible alpha eta stops out h)

theorem normalJointFactor_roundUnit_scaled_budget (alpha eta : Bits) (stops : List Bits)
    (out : Enclosure) (h : normalJointFactor alpha eta stops powerScaleReserve=some out) :
    (∫ t in (0:ℝ)..1, 2*t*scaledPowerResponse out.lower
      (fun t => normalPowerF32 (roundUnitReal t) alpha eta) t)≤1 := by
  have hc : ∃ certificate, fixedNormalAlbedoCertificate alpha eta stops=some certificate := by
    obtain ⟨certificate,hc,_⟩ := bindSome_exists _ _ _ h
    exact ⟨certificate,hc⟩
  obtain ⟨certificate,hc⟩ := hc
  exact normalJointFactor_scaled_hybrid_budget alpha eta stops roundUnitReal
    (roundUnit_normalResponse_measurable alpha eta) out h
    (fixedCertificate_roundUnit_compatible alpha eta stops certificate hc)
    (roundUnit_scaledResponse_measurable alpha eta out.lower)

end MtlxSpec.Certified
