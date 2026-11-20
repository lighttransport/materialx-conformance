import MtlxSpec.AlbedoFinalReserved
import MtlxSpec.AlbedoNativeEnergyFinal

/-! Matched-index transmission atom model.

On the exact matched-index branch the native sampler uses a delta transmission
along the antipodal view with throughput `glass`.  The outgoing-cosine envelope
of that delta atom is the constant chart function `glass / pi`, whose integral
is exactly `glass`.  This supplies `CertifiedNativeDomain.hMatchedAtom` without
routing the matched branch through the rough-transmission check, which rejects
`eta = 1` by design. -/

namespace MtlxSpec.AlbedoTableCert
open Binary32 MeasureTheory Transport
open scoped ENNReal

set_option maxHeartbeats 1000000

/-- Constant chart envelope of the matched delta transmission atom. -/
noncomputable def matchedIndexAtomResponse (glass : Bits) : (ℝ × ℝ) → ℝ :=
  fun _ => (value (Certified.clampUnitF32 glass) : ℝ) / Real.pi

theorem matchedIndexAtomResponse_integrable (glass : Bits) :
    Integrable (matchedIndexAtomResponse glass) outgoingCosineMeasure := by
  unfold matchedIndexAtomResponse
  exact integrable_const _

/-- The matched atom carries exactly the passive glass share. -/
theorem matchedIndexAtomResponse_integral (glass : Bits) :
    (∫ x, matchedIndexAtomResponse glass x ∂outgoingCosineMeasure) =
      (value (Certified.clampUnitF32 glass) : ℝ) := by
  unfold matchedIndexAtomResponse
  rw [integral_const, measureReal_def, outgoingCosineMeasure_univ,
    ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  field_simp [ne_of_gt Real.pi_pos]

/-- The matched atom satisfies the A4 `hMatchedAtom` predicate with equality. -/
theorem matchedIndexAtomResponse_satisfies_hMatchedAtom (glass : Bits) :
    (∫ x, matchedIndexAtomResponse glass x ∂outgoingCosineMeasure) ≤
      (value (Certified.clampUnitF32 glass) : ℝ) := by
  rw [matchedIndexAtomResponse_integral]

/-- Nonnegativity of the matched atom envelope. -/
theorem matchedIndexAtomResponse_nonneg (glass : Bits) (x : ℝ × ℝ) :
    0 ≤ matchedIndexAtomResponse glass x := by
  unfold matchedIndexAtomResponse
  exact div_nonneg (by exact_mod_cast (Certified.clampUnitF32_range glass).2.1)
    Real.pi_pos.le

/-- Any reserved domain whose transmission response is the concrete matched
atom satisfies the `hMatchedAtom` predicate unconditionally. -/
theorem matched_atom_hMatchedAtom (glass : Bits) (D : CertifiedNativeDomainReserved)
    (hresp : D.transResp = matchedIndexAtomResponse glass)
    (hglass : D.glass = glass) (_hm : D.matched = true) :
    (∫ x, D.transResp x ∂outgoingCosineMeasure) ≤
      (value (Certified.clampUnitF32 D.glass) : ℝ) := by
  rw [hresp, hglass]
  exact matchedIndexAtomResponse_satisfies_hMatchedAtom glass

end MtlxSpec.AlbedoTableCert
