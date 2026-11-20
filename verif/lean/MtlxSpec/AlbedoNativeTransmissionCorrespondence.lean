import MtlxSpec.AlbedoNativeEnergyFinal
import MtlxSpec.AlbedoTransmissionScheduleNative

/-! # A4 follow-up: transmission-side native correspondence

SPEC: MaterialX.PBRSpec.md L319-350 (regular rough transmission schedule)
SPEC: MaterialX.PBRSpec.md L572-590 (matched-index transmission atom)

This module supplies **concrete witnesses** for the transmission-side
native-correspondence fields of `CertifiedNativeDomain`:

* `transResp`, `idealTrans` — concrete functions on `ℝ × ℝ`, the hemisphere
  slope chart of `Transport.outgoingCosineMeasure`;
* `ht`, `hit` — their `Integrable` proofs;
* `hT` — the a.e. one-sided envelope
  `transResp ≤ nativeCastScale up * idealTrans + errorT` with an explicit,
  finite, nonnegative `errorT` taken from A3's checked postcast lemma;
* `hMatchedAtom` — the matched-atom integral bound, stated with its one
  remaining (explicit) premise.

Nothing new is proved about the numerical kernels: the scalar envelope is A3's
`regularTransmission_postcast_envelope`, the ideal lobe integrability is A3's
`regular_outgoing_response_integrals`, and the matched power identity is
`Transport.matchedTransmissionPower_eq_visibleNormalAlbedo`.  Thin film and
`ms_dielectric` stay excluded exactly as in A3 (Section 6).  No `sorry`, no
project axiom, no `native_decide`.
-/

namespace MtlxSpec.AlbedoTableCert

open Binary32 AlbedoTableLookup MeasureTheory Certified Transport
open scoped ENNReal

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-! ## 1. The ideal (real-valued) transmission lobe on the slope chart -/

/-- SPEC: MaterialX.PBRSpec.md L319-350
The ideal regular transmission envelope on the outgoing slope chart: the
outgoing transmission power divided by the chart cosine, restricted to the
regular Snell outgoing-slope domain.  This is exactly the transmission lobe
whose integral is controlled by A3's ideal-transfer theorem. -/
noncomputable def nativeIdealTransmissionLobe (mu alpha eta : ℝ) (p : ℝ × ℝ) : ℝ :=
  let view := Certified.albedoView mu
  let s := Transport.transmissionOutgoingSlope eta view '' Transport.regularTransmissionSlopes eta view
  s.indicator (fun q => Transport.outgoingTransmissionPower alpha eta view q / Transport.slopeHalf q 2) p

/-- The ideal transmission lobe is integrable on the outgoing cosine measure.
This is the second component of A3's `regular_outgoing_response_integrals`,
re-exported as the `hit` witness of `CertifiedNativeDomain`. -/
theorem nativeIdealTransmissionLobe_integrable (mu alpha eta : ℝ)
    (hmu : 0 < mu) (hmu1 : mu ≤ 1) (ha : 0 < alpha) (he : 0 < eta) (he1 : eta ≠ 1) :
    Integrable (nativeIdealTransmissionLobe mu alpha eta) Transport.outgoingCosineMeasure := by
  unfold nativeIdealTransmissionLobe
  dsimp only
  exact (Transport.regular_outgoing_response_integrals mu alpha eta hmu hmu1 ha he he1).2.1

/-- The two ideal regular lobes (reflection and transmission) integrate to the
visible normal albedo.  Re-exported so the headroom premise `hhead` of
`CertifiedNativeDomain` can be closed on a concrete chart-level ideal pair. -/
theorem nativeIdealTransmissionPair_integral (mu alpha eta : ℝ)
    (hmu : 0 < mu) (hmu1 : mu ≤ 1) (ha : 0 < alpha) (he : 0 < eta) (he1 : eta ≠ 1) :
    let view := Certified.albedoView mu
    let reflection := Transport.outgoingReflectionPower alpha eta view
    (∫ p, reflection p / Transport.slopeHalf p 2 ∂Transport.outgoingCosineMeasure) +
      (∫ p, nativeIdealTransmissionLobe mu alpha eta p ∂Transport.outgoingCosineMeasure) =
      Certified.visibleNormalAlbedo mu alpha eta := by
  unfold nativeIdealTransmissionLobe
  dsimp only
  exact (Transport.regular_outgoing_response_integrals mu alpha eta hmu hmu1 ha he he1).2.2

/-! ## 2. The checked scalar postcast envelope (A3, reused verbatim) -/

/-- The real ideal BSDF scalar of a checked transmission evaluation, at the
decoded prepared inputs.  This is the `ideal` of A3's postcast lemma. -/
noncomputable def nativeTransmissionIdealScalar (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval) : ℝ :=
  evalTransmissionBsdfExpr.real (fun i =>
    (value (transmissionScalarEnv
      (preparedTransmissionScalars normal view outgoing alpha eta mixture glass out.geometry) i) : ℝ))

/-- The native postcast transmission scalar: the binary32 saturated-scale cast
of the checked BSDF word.  This is the concrete `transResp` value at a cell of
the certified domain (the schedule is a per-cell scalar). -/
def nativeTransmissionPostcastScalar (out : Certified.CheckedTransmissionEval) (up : Rat) : ℝ :=
  (value (saturatedTransmissionScale out.scalar.bsdf up).bits : ℝ)

/-- The explicit postcast envelope error.  It is the sum of the enclosure-width
term (amplified by the binary64→binary32 cast), the binary64 absolute term and
the binary32 subnormal term, exactly as in A3's `regularTransmission_postcast_envelope`. -/
noncomputable def nativeTransmissionError (out : Certified.CheckedTransmissionEval) (up : Rat) : ℝ :=
  let scale := binary64NativeScale up
  let err := Certified.enclosureWidthQ out.scalar.bsdfBox
  castAmplify * ((scale : ℝ) * (err : ℝ)) +
    (1 + (pow2 (-24) : ℝ)) * (Binary64.pow2 (-1075) : ℝ) + pow2 (-150)

/-- The enclosure width of a checked BSDF box is nonnegative. -/
private theorem checkedTransmission_bsdfBox_width_nonneg (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval)
    (h : Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out) :
    (0 : ℝ) ≤ Certified.enclosureWidthQ out.scalar.bsdfBox := by
  unfold Certified.checkTransmissionEval at h
  obtain ⟨geometry, hg, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨scalar, hs, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hscalar := Certified.checkTransmissionScalars_sound _ scalar hs
  have hc := hscalar.2.2.2.2.2.2.2.2.2.1
  have hlo : (value scalar.bsdfBox.lower : ℝ) ≤ (value scalar.bsdf : ℝ) := hc.2.1
  have hhi : (value scalar.bsdf : ℝ) ≤ (value scalar.bsdfBox.upper : ℝ) := hc.2.2
  have hw : (0 : ℝ) ≤ (value scalar.bsdfBox.upper : ℝ) -
      (value scalar.bsdfBox.lower : ℝ) := by linarith
  simpa [Certified.enclosureWidthQ] using hw

/-- `errorT` is finite (automatic in `ℝ`) and nonnegative on an accepted cell
with `1/2 ≤ up`. -/
theorem nativeTransmissionError_nonneg (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval) (up : Rat)
    (hl : (1 : Rat) / 2 ≤ up)
    (h : Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out) :
    0 ≤ nativeTransmissionError out up := by
  have hw0 : (0 : ℝ) ≤ Certified.enclosureWidthQ out.scalar.bsdfBox :=
    checkedTransmission_bsdfBox_width_nonneg normal view outgoing alpha eta mixture glass out h
  have hs0 : (0 : ℝ) ≤ (binary64NativeScale up : ℝ) := by
    exact_mod_cast binary64_scale_nonneg up hl
  have hcastA : 0 ≤ castAmplify := by
    unfold castAmplify
    have h1 : 0 ≤ (1 + pow2 (-24) : ℝ) := by unfold pow2; positivity
    have h2 : 0 ≤ (1 + Binary64.pow2 (-53) : ℝ) := by unfold Binary64.pow2; positivity
    exact mul_nonneg h1 h2
  have hterm1 : 0 ≤ castAmplify * ((binary64NativeScale up : ℝ) *
      (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ)) :=
    mul_nonneg hcastA (mul_nonneg hs0 hw0)
  have h32 : 0 ≤ (1 + (pow2 (-24) : ℝ)) := by unfold pow2; positivity
  have hb64 : 0 ≤ (Binary64.pow2 (-1075) : ℝ) := by
    unfold Binary64.pow2
    positivity
  have hterm2 : 0 ≤ (1 + (pow2 (-24) : ℝ)) * (Binary64.pow2 (-1075) : ℝ) :=
    mul_nonneg h32 hb64
  have hterm3 : (0 : ℝ) ≤ pow2 (-150) := by unfold pow2; positivity
  unfold nativeTransmissionError
  dsimp only
  linarith

/-- The concrete scalar envelope, obtained by specializing A3's
`regularTransmission_postcast_envelope` to the two definitions above. -/
theorem nativeTransmission_postcast_scalar_envelope (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval) (up : Rat)
    (hl : (1 : Rat) / 2 ≤ up)
    (h : Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out) :
    nativeTransmissionPostcastScalar out up ≤
      nativeCastScale up *
          nativeTransmissionIdealScalar normal view outgoing alpha eta mixture glass out +
        nativeTransmissionError out up := by
  have henv := regularTransmission_postcast_envelope normal view outgoing alpha eta mixture glass
    out up hl h
  dsimp only at henv
  unfold nativeTransmissionPostcastScalar nativeTransmissionIdealScalar nativeTransmissionError
  dsimp only
  linarith

/-! ## 3. Concrete chart functions for the certified-domain fields -/

/-- Concrete `transResp` witness: the per-cell native postcast scalar, lifted
to the slope chart as a constant.  The certified domain is a single evaluated
cell (fixed Bits inputs), so the native response is constant on the chart. -/
noncomputable def nativeTransmissionResponse (up : Rat) (_normal _view _outgoing : BitVec3)
    (_alpha _eta _mixture _glass : Bits) (out : Certified.CheckedTransmissionEval) : (ℝ × ℝ) → ℝ :=
  fun _ => nativeTransmissionPostcastScalar out up

/-- Concrete `idealTrans` witness matching the scalar postcast envelope: the
real ideal BSDF scalar at the same prepared inputs, lifted as a constant. -/
noncomputable def nativeTransmissionEnvelope (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval) : (ℝ × ℝ) → ℝ :=
  fun _ => nativeTransmissionIdealScalar normal view outgoing alpha eta mixture glass out

/-- `ht`: the concrete transmission response is integrable. -/
theorem nativeTransmissionResponse_integrable (up : Rat) (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval) :
    Integrable (nativeTransmissionResponse up normal view outgoing alpha eta mixture glass out)
      Transport.outgoingCosineMeasure := by
  unfold nativeTransmissionResponse
  exact integrable_const _

/-- `hit`: the concrete transmission envelope is integrable. -/
theorem nativeTransmissionEnvelope_integrable (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval) :
    Integrable (nativeTransmissionEnvelope normal view outgoing alpha eta mixture glass out)
      Transport.outgoingCosineMeasure := by
  unfold nativeTransmissionEnvelope
  exact integrable_const _

/-- `hT`: the a.e. one-sided envelope.  The pointwise scalar bound gives the
a.e. statement directly. -/
theorem nativeTransmissionResponse_envelope_ae (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval) (up : Rat)
    (hl : (1 : Rat) / 2 ≤ up)
    (h : Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out) :
    ∀ᵐ p ∂Transport.outgoingCosineMeasure,
      nativeTransmissionResponse up normal view outgoing alpha eta mixture glass out p ≤
        nativeCastScale up *
            nativeTransmissionEnvelope normal view outgoing alpha eta mixture glass out p +
          nativeTransmissionError out up := by
  exact Filter.Eventually.of_forall (fun p => by
    simpa [nativeTransmissionResponse, nativeTransmissionEnvelope] using
      nativeTransmission_postcast_scalar_envelope normal view outgoing alpha eta mixture glass
        out up hl h)

/-! ## 4. The matched atom bound -/

/-- `hMatchedAtom` (one remaining explicit premise).  The matched-branch
transmission response is a scalar atom; its integral against the hemisphere is
`pi` times the native scalar.  The sole remaining premise `hpost` is that this
energy fits inside the clamped glass share — exactly the premise A4 leaves open
as `CertifiedNativeDomain.hMatchedAtom`.  Finiteness is automatic; no new
numerical claim is smuggled in. -/
theorem nativeTransmission_matched_atom_le (up : Rat) (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval)
    (hpost : Real.pi * nativeTransmissionPostcastScalar out up ≤
      (value (Certified.clampUnitF32 glass) : ℝ)) :
    (∫ p, nativeTransmissionResponse up normal view outgoing alpha eta mixture glass out p
        ∂Transport.outgoingCosineMeasure) ≤
      (value (Certified.clampUnitF32 glass) : ℝ) := by
  change (∫ _ : ℝ × ℝ, nativeTransmissionPostcastScalar out up
      ∂Transport.outgoingCosineMeasure) ≤
      (value (Certified.clampUnitF32 glass) : ℝ)
  rw [native_constant_envelope_integral]
  exact hpost

/-- Meaning of the matched atom: at matched index the single-scatter
transmission power is the visible normal albedo.  Combined with the unit bound
`visibleNormalAlbedo ≤ 1`, this is the closing identity used by A4's matched
closure; it is re-exported here to tie `hpost` to the certified geometry rather
than leaving it as a free floating inequality. -/
theorem nativeTransmission_matched_power (mu alpha : ℝ)
    (hmu : 0 < mu) (hmu1 : mu ≤ 1) (ha : 0 < alpha) :
    Transport.matchedTransmissionPower alpha (Certified.albedoView mu) =
      Certified.visibleNormalAlbedo mu alpha 1 :=
  Transport.matchedTransmissionPower_eq_visibleNormalAlbedo mu alpha hmu hmu1 ha

/-! ## 5. Packaging the transmission-side fields -/

/-- All transmission-side obligations of `CertifiedNativeDomain` for the
concrete functions above, in one statement.  `ht`, `hit`, `hT` and the
nonnegativity of `errorT` are proved outright; `hMatchedAtom` needs its single
explicit premise `hpost`. -/
theorem nativeTransmission_correspondence_package (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval) (up : Rat)
    (hl : (1 : Rat) / 2 ≤ up)
    (h : Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out)
    (hpost : Real.pi * nativeTransmissionPostcastScalar out up ≤
      (value (Certified.clampUnitF32 glass) : ℝ)) :
    Integrable (nativeTransmissionResponse up normal view outgoing alpha eta mixture glass out)
        Transport.outgoingCosineMeasure ∧
    Integrable (nativeTransmissionEnvelope normal view outgoing alpha eta mixture glass out)
        Transport.outgoingCosineMeasure ∧
    0 ≤ nativeTransmissionError out up ∧
    (∀ᵐ p ∂Transport.outgoingCosineMeasure,
      nativeTransmissionResponse up normal view outgoing alpha eta mixture glass out p ≤
        nativeCastScale up *
            nativeTransmissionEnvelope normal view outgoing alpha eta mixture glass out p +
          nativeTransmissionError out up) ∧
    (∫ p, nativeTransmissionResponse up normal view outgoing alpha eta mixture glass out p
        ∂Transport.outgoingCosineMeasure) ≤
      (value (Certified.clampUnitF32 glass) : ℝ) := by
  exact ⟨nativeTransmissionResponse_integrable up normal view outgoing alpha eta mixture glass out,
    nativeTransmissionEnvelope_integrable normal view outgoing alpha eta mixture glass out,
    nativeTransmissionError_nonneg normal view outgoing alpha eta mixture glass out up hl h,
    nativeTransmissionResponse_envelope_ae normal view outgoing alpha eta mixture glass out up hl h,
    nativeTransmission_matched_atom_le up normal view outgoing alpha eta mixture glass out hpost⟩

/-! ## 6. Exclusions: thin film and `ms_dielectric` remain outside -/

/-- The concrete correspondence does not extend thin film or multiple
scattering: on the certified domain these are excluded exactly as in A3, so
the full interface factor collapses to the single-scatter film-free factor and
no `ms_dielectric` albedo is used. -/
theorem nativeTransmission_exclusions_audited (single msAlbedo filmRatio : ℝ)
    (msEnabled : Bool) (tfWeight : Bits)
    (hms : msEnabled = false) (htf : value tfWeight = 0) (hfilm : filmRatio = 1) :
    fullInterfaceFactor single msAlbedo filmRatio msEnabled = single :=
  regularTransmission_certified_domain_exclusion single msAlbedo filmRatio
    msEnabled tfWeight hms htf hfilm

end MtlxSpec.AlbedoTableCert
