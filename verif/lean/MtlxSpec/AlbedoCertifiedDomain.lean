import MtlxSpec.AlbedoErrorSumBound
import MtlxSpec.AlbedoFinalReserved
import MtlxSpec.AlbedoMatchedAtomModel

/-! Certified-domain constructor that discharges `herrors` from the explicit
amplitude, enclosure-width and scale restrictions, and `hMatchedAtom` from an
explicit matched-atom model instead of the unaudited `hpost` inequality. -/

namespace MtlxSpec.AlbedoTableCert
open Binary32 AlbedoTableLookup MeasureTheory Transport
open scoped ENNReal

set_option maxHeartbeats 4000000

/-- Certified domain data with all fields except the derived `herrors`. -/
structure CertifiedNativeDomainData where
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
  hup : (1 : Rat) / 2 ≤ up
  E : ℝ
  hideal : (∫ x, idealRefl x ∂outgoingCosineMeasure) +
      (∫ x, idealTrans x ∂outgoingCosineMeasure) ≤ E
  huphead : nativeCastScale up * E + (scaleReserve : ℝ) / 2 ≤
      (value (Certified.clampUnitF32 reserve) : ℝ)
  hMatchedReflectionZero : matched = true →
    (∫ x, reflResp x ∂outgoingCosineMeasure) = 0
  -- Explicit matched-atom model.  On the matched branch the single-scatter
  -- transmission response is the concrete delta atom, whose integral is the
  -- clamped glass share.  This replaces the unaudited `hpost` inequality with
  -- a structural statement about the response function.
  matchedAtomModel : matched = true →
    transResp = matchedIndexAtomResponse glass

/-- Build a full certified domain when the herrors restrictions are met. -/
def CertifiedNativeDomainData.toCertifiedDomain (D : CertifiedNativeDomainData)
    (alpha hx hy hz nv nl fresnel tint : Bits) (out : Certified.CheckedTransmissionEval)
    (hscale : nativeCastScale D.up ≤ 1 + (pow2 (-24) : ℝ) + (scaleReserve : ℝ) / 16)
    (hamp : reflectionPrecastAmplitude alpha hx hy hz nv nl fresnel tint D.up ≤ 1)
    (hwidth : castAmplify * (binary64NativeScale D.up : ℝ) *
        (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ) ≤ (scaleReserve : ℝ) / 32)
    (herrR : D.errorR = reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint D.up)
    (herrT : D.errorT = nativeTransmissionError out D.up) :
    CertifiedNativeDomainReserved where
  opaqueShare := D.opaqueShare
  glass := D.glass
  reserve := D.reserve
  matched := D.matched
  passive := D.passive
  up := D.up
  reflResp := D.reflResp
  transResp := D.transResp
  idealRefl := D.idealRefl
  idealTrans := D.idealTrans
  errorR := D.errorR
  errorT := D.errorT
  hp1 := D.hp1
  hr := D.hr
  ht := D.ht
  hir := D.hir
  hit := D.hit
  hR := D.hR
  hT := D.hT
  herrors := by
    rw [herrR, herrT]
    exact error_sum_le_reserve_of_bounds alpha hx hy hz nv nl fresnel tint
      D.up out D.hup hscale hamp hwidth
  hup := D.hup
  E := D.E
  hideal := D.hideal
  huphead := D.huphead
  hMatchedReflectionZero := D.hMatchedReflectionZero
  hMatchedAtom := by
    intro hm
    rw [D.matchedAtomModel hm]
    exact matchedIndexAtomResponse_satisfies_hMatchedAtom D.glass

end MtlxSpec.AlbedoTableCert
