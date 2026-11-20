import MtlxSpec.AlbedoNativeTransmissionCorrespondence

/-! # A4 follow-up: the matched-atom `hpost` premise

SPEC: MaterialX.PBRSpec.md L572-590 (matched-index transmission atom)
SPEC: MaterialX.PBRSpec.md L319-350 (regular rough transmission schedule)

`CertifiedNativeDomain.hMatchedAtom` (A4) needs, on the matched branch,

    π * nativeTransmissionPostcastScalar out up ≤ value (clampUnitF32 glass).

`MtlxSpec.AlbedoNativeTransmissionCorrespondence` leaves exactly this as the
one explicit premise `hpost` of `nativeTransmission_matched_atom_le`.  This
module discharges it **conditionally**, from the already proved A3 post-cast
envelope, and states the remaining numeric premise explicitly rather than
smuggling it in as an axiom.

What is proved outright here:

* `matched_native_power_unit`: at matched index the transmission atom is the
  visible normal albedo, hence at most one (matched-power theorem + VNDF unit
  bound);
* `nativeTransmission_postcast_energy_le_envelope`: the hemispherical energy
  `π * postcast` is at most `π * (nativeCastScale up * ideal + errorT)`, purely
  from A3's checked post-cast scalar envelope;
* the two conditional `hpost` theorems below turn that energy bound into the
  glass-share bound under one explicit numeric premise each;
* `nativeTransmission_matched_atom_integral_le_glass` is the resulting
  integrable-function bound directly usable for `hMatchedAtom`.

The exact inequality genuinely needs a numeric premise: A3's envelope is a
per-cell scalar bound (no slope-varying native rounding lemma), and the bridge
between the prepared-input ideal BSDF scalar and the matched atom's power is
the documented `doublePrecisionIdealCorrespondence` compiler/libm boundary.
Both possibilities are stated explicitly below.  No new numerical claim is
proved: no `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.AlbedoTableCert

open Binary32 AlbedoTableLookup MeasureTheory Certified Transport
open scoped ENNReal

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-! ## 1. Matched power is the visible normal albedo, hence at most one -/

/-- At exact matched index the single-scatter transmission atom equals the
visible normal albedo, which is a physical power in `[0,1]`.  This re-exports
the matched-power identity of A4's correspondence module together with A1's
VNDF unit bound. -/
theorem matched_native_power_unit (mu alpha : ℝ)
    (hmu : 0 < mu) (hmu1 : mu ≤ 1) (ha : 0 < alpha) :
    Transport.matchedTransmissionPower alpha (Certified.albedoView mu) ≤ 1 := by
  rw [nativeTransmission_matched_power mu alpha hmu hmu1 ha]
  exact (Certified.visibleNormalAlbedo_unit mu alpha 1 hmu ha (by norm_num)).2

/-! ## 2. Hemispherical energy of the post-cast atom -/

/-- The matched atom's hemispherical energy `π * postcast` is bounded by the
A3 post-cast envelope integrated over the hemisphere mass `π`.  This is fully
proved from `nativeTransmission_postcast_scalar_envelope`; the checked-eval
premise is the regular evaluator's certificate (`eta ≠ oneBits` is part of its
soundness), so no contradiction with matched index is introduced here. -/
theorem nativeTransmission_postcast_energy_le_envelope (up : Rat)
    (normal view outgoing : BitVec3) (alpha eta mixture glass : Bits)
    (out : Certified.CheckedTransmissionEval)
    (hl : (1 : Rat) / 2 ≤ up)
    (h : Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out) :
    Real.pi * nativeTransmissionPostcastScalar out up ≤
      Real.pi * (nativeCastScale up *
        nativeTransmissionIdealScalar normal view outgoing alpha eta mixture glass out +
          nativeTransmissionError out up) := by
  exact mul_le_mul_of_nonneg_left
    (nativeTransmission_postcast_scalar_envelope normal view outgoing alpha eta mixture glass
      out up hl h) Real.pi_pos.le

/-! ## 3. Conditional `hpost` directly from the envelope -/

/-- **Conditional `hpost`.**  With the explicit numeric premise that the A3
envelope's hemispherical energy fits the clamped glass share, the matched atom
energy does.  The premise is a per-cell arithmetic check on `up`, `glass` and
the checked BSDF enclosure, exactly the kind of check a certifier discharges;
nothing about it is assumed behind the scenes. -/
theorem nativeTransmission_matched_postcast_le_glass (up : Rat)
    (normal view outgoing : BitVec3) (alpha eta mixture glass : Bits)
    (out : Certified.CheckedTransmissionEval)
    (hl : (1 : Rat) / 2 ≤ up)
    (h : Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out)
    (hnumeric : Real.pi * (nativeCastScale up *
        nativeTransmissionIdealScalar normal view outgoing alpha eta mixture glass out +
          nativeTransmissionError out up) ≤
      (value (Certified.clampUnitF32 glass) : ℝ)) :
    Real.pi * nativeTransmissionPostcastScalar out up ≤
      (value (Certified.clampUnitF32 glass) : ℝ) := by
  exact (nativeTransmission_postcast_energy_le_envelope up normal view outgoing
    alpha eta mixture glass out hl h).trans hnumeric

/-! ## 4. Conditional `hpost` via the matched power -/

/-- **Conditional `hpost`, matched-power form.**  Instead of bounding the
ideal scalar directly, assume the (still explicit) ideal-correspondence
premise `π * ideal ≤ matchedTransmissionPower` and a glass budget stated in
terms of the matched power.  The matched-power identity is used to replace the
power by `visibleNormalAlbedo mu alpha 1`, and the nonnegativity of
`nativeCastScale up` lets the correspondence scale by the native scale.  This
is the form that connects `hpost` to the certified geometry rather than to a
free-floating scalar. -/
theorem nativeTransmission_matched_postcast_le_glass_of_matched_power (up : Rat)
    (mu alpha : ℝ) (hmu : 0 < mu) (hmu1 : mu ≤ 1) (ha : 0 < alpha)
    (normal view outgoing : BitVec3) (alphaB eta mixture glass : Bits)
    (out : Certified.CheckedTransmissionEval)
    (hl : (1 : Rat) / 2 ≤ up)
    (h : Certified.checkTransmissionEval normal view outgoing alphaB eta mixture glass = some out)
    (hideal : Real.pi *
        nativeTransmissionIdealScalar normal view outgoing alphaB eta mixture glass out ≤
      Transport.matchedTransmissionPower alpha (Certified.albedoView mu))
    (hglass : nativeCastScale up * Certified.visibleNormalAlbedo mu alpha 1 +
        Real.pi * nativeTransmissionError out up ≤
      (value (Certified.clampUnitF32 glass) : ℝ)) :
    Real.pi * nativeTransmissionPostcastScalar out up ≤
      (value (Certified.clampUnitF32 glass) : ℝ) := by
  have hpower := nativeTransmission_matched_power mu alpha hmu hmu1 ha
  rw [hpower] at hideal
  have hs0 : 0 ≤ nativeCastScale up := nativeCastScale_nonneg up hl
  have hscaled : nativeCastScale up *
      (Real.pi * nativeTransmissionIdealScalar normal view outgoing alphaB eta mixture glass out) ≤
    nativeCastScale up * Certified.visibleNormalAlbedo mu alpha 1 :=
    mul_le_mul_of_nonneg_left hideal hs0
  have hmid : Real.pi * (nativeCastScale up *
      nativeTransmissionIdealScalar normal view outgoing alphaB eta mixture glass out +
        nativeTransmissionError out up) ≤
      nativeCastScale up * Certified.visibleNormalAlbedo mu alpha 1 +
        Real.pi * nativeTransmissionError out up := by
    calc
      Real.pi * (nativeCastScale up *
          nativeTransmissionIdealScalar normal view outgoing alphaB eta mixture glass out +
            nativeTransmissionError out up)
          = nativeCastScale up *
              (Real.pi * nativeTransmissionIdealScalar
                normal view outgoing alphaB eta mixture glass out) +
            Real.pi * nativeTransmissionError out up := by ring
      _ ≤ nativeCastScale up * Certified.visibleNormalAlbedo mu alpha 1 +
            Real.pi * nativeTransmissionError out up :=
        add_le_add hscaled (le_refl (Real.pi * nativeTransmissionError out up))
  exact (nativeTransmission_postcast_energy_le_envelope up normal view outgoing
    alphaB eta mixture glass out hl h).trans (hmid.trans hglass)

/-! ## 5. Integrable-function bound usable for `hMatchedAtom` -/

/-- The concrete `transResp` integral fits the clamped glass share under the
explicit envelope numeric premise.  This is exactly the
`CertifiedNativeDomain.hMatchedAtom` obligation: it is obtained by composing
the conditional `hpost` above with A4's `nativeTransmission_matched_atom_le`,
so the whole matched-atom branch closes once the numeric check is supplied. -/
theorem nativeTransmission_matched_atom_integral_le_glass (up : Rat)
    (normal view outgoing : BitVec3) (alpha eta mixture glass : Bits)
    (out : Certified.CheckedTransmissionEval)
    (hl : (1 : Rat) / 2 ≤ up)
    (h : Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out)
    (hnumeric : Real.pi * (nativeCastScale up *
        nativeTransmissionIdealScalar normal view outgoing alpha eta mixture glass out +
          nativeTransmissionError out up) ≤
      (value (Certified.clampUnitF32 glass) : ℝ)) :
    (∫ p, nativeTransmissionResponse up normal view outgoing alpha eta mixture glass out p
        ∂Transport.outgoingCosineMeasure) ≤
      (value (Certified.clampUnitF32 glass) : ℝ) := by
  exact nativeTransmission_matched_atom_le up normal view outgoing alpha eta mixture glass out
    (nativeTransmission_matched_postcast_le_glass up normal view outgoing alpha eta mixture
      glass out hl h hnumeric)

/-- The same `hMatchedAtom` obligation in matched-power form. -/
theorem nativeTransmission_matched_atom_integral_le_glass_of_matched_power (up : Rat)
    (mu alpha : ℝ) (hmu : 0 < mu) (hmu1 : mu ≤ 1) (ha : 0 < alpha)
    (normal view outgoing : BitVec3) (alphaB eta mixture glass : Bits)
    (out : Certified.CheckedTransmissionEval)
    (hl : (1 : Rat) / 2 ≤ up)
    (h : Certified.checkTransmissionEval normal view outgoing alphaB eta mixture glass = some out)
    (hideal : Real.pi *
        nativeTransmissionIdealScalar normal view outgoing alphaB eta mixture glass out ≤
      Transport.matchedTransmissionPower alpha (Certified.albedoView mu))
    (hglass : nativeCastScale up * Certified.visibleNormalAlbedo mu alpha 1 +
        Real.pi * nativeTransmissionError out up ≤
      (value (Certified.clampUnitF32 glass) : ℝ)) :
    (∫ p, nativeTransmissionResponse up normal view outgoing alphaB eta mixture glass out p
        ∂Transport.outgoingCosineMeasure) ≤
      (value (Certified.clampUnitF32 glass) : ℝ) := by
  exact nativeTransmission_matched_atom_le up normal view outgoing alphaB eta mixture glass out
    (nativeTransmission_matched_postcast_le_glass_of_matched_power up mu alpha hmu hmu1 ha
      normal view outgoing alphaB eta mixture glass out hl h hideal hglass)

end MtlxSpec.AlbedoTableCert
