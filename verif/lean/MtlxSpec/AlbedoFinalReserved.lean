import MtlxSpec.AlbedoHeadroom
import MtlxSpec.AlbedoNativeEnergyFinal

/-! Final native energy with the specular/libm reserve cap.

This packages A4's regular composition with the reserve-capped allocation from
`AlbedoSpecularReserve` and the certificate-up headroom reduction from
`AlbedoHeadroom`. -/

namespace MtlxSpec.AlbedoTableCert
open Binary32 AlbedoTableLookup MeasureTheory Transport

set_option maxHeartbeats 1000000

/-- Certified native domain with the reserve cap and certificate-side headroom. -/
structure CertifiedNativeDomainReserved where
  opaqueShare : Bits
  glass : Bits
  reserve : Bits
  matched : Bool
  passive : ℝ
  up : Rat
  reflResp : (ℝ × ℝ) → ℝ
  transResp : (ℝ × ℝ) → ℝ
  idealRefl : (ℝ × ℝ) → ℝ
  idealTrans : (ℝ × ℝ) → ℝ
  errorR : ℝ
  errorT : ℝ
  hp1 : passive ≤ 1
  hr : Integrable reflResp outgoingCosineMeasure
  ht : Integrable transResp outgoingCosineMeasure
  hir : Integrable idealRefl outgoingCosineMeasure
  hit : Integrable idealTrans outgoingCosineMeasure
  hR : ∀ᵐ x ∂outgoingCosineMeasure,
    reflResp x ≤ nativeCastScale up * idealRefl x + errorR
  hT : ∀ᵐ x ∂outgoingCosineMeasure,
    transResp x ≤ nativeCastScale up * idealTrans x + errorT
  herrors : errorR + errorT ≤ (scaleReserve : ℝ) / 8
  hup : (1 : Rat) / 2 ≤ up
  -- Integrated specular envelope bound.  This is the physically meaningful
  -- quantity (F0/F90/coat/sheen), not the certificate's upper bound `up`,
  -- which can be near one and would force an impossible opaque allocation.
  E : ℝ
  hideal : (∫ x, idealRefl x ∂outgoingCosineMeasure) +
      (∫ x, idealTrans x ∂outgoingCosineMeasure) ≤ E
  huphead : nativeCastScale up * E + (scaleReserve : ℝ) / 2 ≤
      (value (Certified.clampUnitF32 reserve) : ℝ)
  hMatchedReflectionZero : matched = true →
    (∫ x, reflResp x ∂outgoingCosineMeasure) = 0
  hMatchedAtom : matched = true →
    (∫ x, transResp x ∂outgoingCosineMeasure) ≤
      (value (Certified.clampUnitF32 glass) : ℝ)

/-- General-domain headroom instantiated from `headroom_of_energy_and_reserve`. -/
theorem CertifiedNativeDomainReserved.headroom (D : CertifiedNativeDomainReserved) :
    nativeCastScale D.up *
        ((∫ x, D.idealRefl x ∂outgoingCosineMeasure) +
          (∫ x, D.idealTrans x ∂outgoingCosineMeasure)) +
        (scaleReserve : ℝ) / 2 ≤
      1 - (value (nativeReservedOpaqueAllocation D.opaqueShare D.glass D.reserve) : ℝ) := by
  have halloc : (value (nativeReservedOpaqueAllocation D.opaqueShare D.glass D.reserve) : ℝ) +
      (value (Certified.clampUnitF32 D.reserve) : ℝ) ≤ 1 := by
    exact_mod_cast (nativeReservedOpaqueAllocation_budget D.opaqueShare D.glass D.reserve).2.2.2.1
  exact headroom_of_energy_and_reserve D.up D.E
    (value (Certified.clampUnitF32 D.reserve) : ℝ)
    (value (nativeReservedOpaqueAllocation D.opaqueShare D.glass D.reserve) : ℝ)
    D.idealRefl D.idealTrans D.hup D.hideal D.huphead halloc

/-- Final total energy theorem for the reserve-capped matched path. -/
theorem final_reserved_native_energy (D : CertifiedNativeDomainReserved) :
    (∫ _ : ℝ × ℝ, D.passive *
      (value (nativeReservedLambertCoefficient D.opaqueShare D.glass D.reserve) : ℝ)
      ∂outgoingCosineMeasure) +
      (∫ x, D.reflResp x ∂outgoingCosineMeasure) +
      (∫ x, D.transResp x ∂outgoingCosineMeasure) ≤ 1 := by
  have _hglass0 : 0 ≤ (value (Certified.clampUnitF32 D.glass) : ℝ) := by
    exact_mod_cast (Certified.clampUnitF32_range D.glass).2.1
  have hdiff := nativeReserved_diffuse_integral_le_allocation D.opaqueShare D.glass
    D.reserve D.passive D.hp1
  have hallocGlass : (value (nativeReservedOpaqueAllocation D.opaqueShare D.glass D.reserve) : ℝ) +
      (value (Certified.clampUnitF32 D.glass) : ℝ) ≤ 1 := by
    exact_mod_cast (nativeReservedOpaqueAllocation_budget D.opaqueShare D.glass D.reserve).2.2.1
  by_cases hm : D.matched = true
  · have hr0 := D.hMatchedReflectionZero hm
    have ht_le := D.hMatchedAtom hm
    rw [hr0]
    linarith
  · have hhead := D.headroom
    have hrt := regular_lobes_headroom D.up D.reflResp D.transResp
      D.idealRefl D.idealTrans D.errorR D.errorT
      (value (nativeReservedOpaqueAllocation D.opaqueShare D.glass D.reserve) : ℝ)
      D.hr D.ht D.hir D.hit D.hR D.hT D.herrors hhead
    linarith

end MtlxSpec.AlbedoTableCert
