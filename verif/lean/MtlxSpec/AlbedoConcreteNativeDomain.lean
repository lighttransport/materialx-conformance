import MtlxSpec.AlbedoCertifiedDomain
import MtlxSpec.AlbedoPerCellCertificate
import MtlxSpec.AlbedoFinalReserved
import MtlxSpec.AlbedoMatchedAtomModel
import MtlxSpec.AlbedoNativeReflectionCorrespondence
import MtlxSpec.AlbedoNativeTransmissionCorrespondence

/-! Concrete end-to-end native energy instance.

This instantiates `CertifiedNativeDomainData` for one matched glass cell and
applies `final_reserved_native_energy`.  Every premise is either a decidable
rational check (`decide +kernel`), a previously proved per-cell bound, or the
explicit matched-atom model introduced in `AlbedoCertifiedDomain`.  No
`OracleHolds`, `hpost`, or project axiom is introduced. -/
namespace MtlxSpec.AlbedoTableCert
open Binary32 Certified AlbedoTableLookup MeasureTheory Transport
open scoped ENNReal

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- A glass share below the 49/100 specular envelope used by the headroom
lemma. -/
def concreteGlass : Bits := 0x3e800000

theorem concreteGlass_value : value (Certified.clampUnitF32 concreteGlass) = (1 : Rat) / 4 := by
  decide +kernel

theorem concreteGlass_le : (value (Certified.clampUnitF32 concreteGlass) : ℝ) ≤ (2 : ℝ) / 5 := by
  rw [concreteGlass_value]
  norm_num

theorem concreteGlass_nonneg : 0 ≤ (value (Certified.clampUnitF32 concreteGlass) : ℝ) := by
  exact_mod_cast (Certified.clampUnitF32_range concreteGlass).2.1

/-- The concrete domain data.  On the matched branch the reflection response
is zero and the transmission response is the matched atom; the ideal pair is
the same atom, so the integrated specular bound is the glass share. -/
noncomputable def concreteDomainData : CertifiedNativeDomainData where
  opaqueShare := 0x3f000000
  glass := concreteGlass
  reserve := 0x3f000000
  matched := true
  passive := 1
  up := 1
  reflResp := fun _ => 0
  transResp := matchedIndexAtomResponse concreteGlass
  idealRefl := fun _ => 0
  idealTrans := matchedIndexAtomResponse concreteGlass
  errorR := reflectionEnvelopeError 0x3f000000 0 0 0x3f800000
    0x3f000000 0x3f000000 0x3f000000 0x3f800000 (1 : Rat)
  errorT := nativeTransmissionError cellOut (1 : Rat)
  hp1 := le_rfl
  hr := by
    change Integrable (0 : (ℝ × ℝ) → ℝ) outgoingCosineMeasure
    exact integrable_zero (ℝ × ℝ) ℝ outgoingCosineMeasure
  ht := matchedIndexAtomResponse_integrable concreteGlass
  hir := by
    change Integrable (0 : (ℝ × ℝ) → ℝ) outgoingCosineMeasure
    exact integrable_zero (ℝ × ℝ) ℝ outgoingCosineMeasure
  hit := matchedIndexAtomResponse_integrable concreteGlass
  hR := by
    filter_upwards [] with x
    have h0 : 0 ≤ reflectionEnvelopeError 0x3f000000 0 0 0x3f800000
        0x3f000000 0x3f000000 0x3f000000 0x3f800000 (1 : Rat) :=
      reflectionEnvelopeError_nonneg _ _ _ _ _ _ _ _ _
    simpa using h0
  hT := by
    filter_upwards [] with x
    have hatom0 : 0 ≤ matchedIndexAtomResponse concreteGlass x :=
      matchedIndexAtomResponse_nonneg concreteGlass x
    have hs1 : (1 : ℝ) ≤ nativeCastScale (1 : Rat) := by
      have h := nativeCastScale_ge_one_add_pow2 (1 : Rat) (by norm_num)
      have hp : (0 : ℝ) ≤ (pow2 (-24) : ℝ) := by unfold pow2; positivity
      linarith
    have herr0 : 0 ≤ nativeTransmissionError cellOut (1 : Rat) := by
      have hw0 : (0 : ℝ) ≤ Certified.enclosureWidthQ cellOut.scalar.bsdfBox := by
        have hq : (0 : Rat) ≤ Certified.enclosureWidthQ cellOut.scalar.bsdfBox := by decide +kernel
        exact_mod_cast hq
      have hs0 : (0 : ℝ) ≤ (binary64NativeScale (1 : Rat) : ℝ) := by
        rw [binary64_scale_fallback (1 : Rat) (le_refl 1)]
        norm_num
      have hcastA : 0 ≤ castAmplify := by
        unfold castAmplify
        have h1 : 0 ≤ (1 + pow2 (-24) : ℝ) := by unfold pow2; positivity
        have h2 : 0 ≤ (1 + Binary64.pow2 (-53) : ℝ) := by unfold Binary64.pow2; positivity
        exact mul_nonneg h1 h2
      have hterm1 : 0 ≤ castAmplify * ((binary64NativeScale (1 : Rat) : ℝ) *
          Certified.enclosureWidthQ cellOut.scalar.bsdfBox) :=
        mul_nonneg hcastA (mul_nonneg hs0 hw0)
      have h32 : 0 ≤ (1 + (pow2 (-24) : ℝ)) := by unfold pow2; positivity
      have hb64 : 0 ≤ (Binary64.pow2 (-1075) : ℝ) := by unfold Binary64.pow2; positivity
      have hterm2 : 0 ≤ (1 + (pow2 (-24) : ℝ)) * (Binary64.pow2 (-1075) : ℝ) :=
        mul_nonneg h32 hb64
      have hterm3 : (0 : ℝ) ≤ pow2 (-150) := by unfold pow2; positivity
      unfold nativeTransmissionError
      dsimp only
      linarith
    have hmul : matchedIndexAtomResponse concreteGlass x ≤
        nativeCastScale (1 : Rat) * matchedIndexAtomResponse concreteGlass x := by
      exact le_mul_of_one_le_left hatom0 hs1
    exact hmul.trans (le_add_of_nonneg_right herr0)
  hup := by norm_num
  E := (49 : ℝ) / 100
  hideal := by
    rw [integral_zero, matchedIndexAtomResponse_integral]
    simp only [zero_add]
    rw [concreteGlass_value]
    norm_num
  huphead := by
    have hresq : value (Certified.clampUnitF32 (0x3f000000 : Bits)) = (1 : Rat) / 2 := by decide +kernel
    rw [hresq]
    unfold nativeCastScale
    rw [binary64_scale_fallback (1 : Rat) (le_refl 1)]
    norm_num [castAmplify, scaleReserve, pow2, Binary64.pow2]
  hMatchedReflectionZero := by
    intro hm
    simp
  matchedAtomModel := by
    intro hm
    rfl

/-- The fully instantiated certified native domain.  All premises are closed;
the only inputs are the already proved per-cell bounds. -/
noncomputable def concreteCertifiedDomain : CertifiedNativeDomainReserved :=
  concreteDomainData.toCertifiedDomain
    0x3f000000 0 0 0x3f800000 0x3f000000 0x3f000000 0x3f000000 0x3f800000
    cellOut cell_cast_scale cell_reflection_amplitude cell_hE rfl rfl

/-- Concrete end-to-end theorem: total outgoing energy is at most one for the
matched glass cell, with no remaining Prop-valued premises. -/
theorem concrete_native_energy :
    (∫ _ : ℝ × ℝ, concreteCertifiedDomain.passive *
      (value (nativeReservedLambertCoefficient concreteCertifiedDomain.opaqueShare
        concreteCertifiedDomain.glass concreteCertifiedDomain.reserve) : ℝ)
      ∂outgoingCosineMeasure) +
      (∫ x, concreteCertifiedDomain.reflResp x ∂outgoingCosineMeasure) +
      (∫ x, concreteCertifiedDomain.transResp x ∂outgoingCosineMeasure) ≤ 1 :=
  final_reserved_native_energy concreteCertifiedDomain

end MtlxSpec.AlbedoTableCert
