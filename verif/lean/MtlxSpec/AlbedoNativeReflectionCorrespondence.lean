import MtlxSpec.AlbedoNativeEnergyFinal

/-! # Reflection-side native correspondence for `CertifiedNativeDomain`

Follow-up to A4.  This module supplies concrete witnesses for the reflection
fields of `MtlxSpec.AlbedoTableCert.CertifiedNativeDomain`:

* `reflResp`  -- the native reflection response,
* `idealRefl` -- the ideal reflection envelope,
* `hr`, `hir` -- their integrability,
* `hR`        -- the a.e. one-sided envelope
                `reflResp ≤ nativeCastScale up * idealRefl + errorR`,
* `hMatchedReflectionZero` -- the matched-index zero channel.

The functions are defined on `ℝ × ℝ`, the hemisphere slope chart used by
`Transport.outgoingCosineMeasure`.  A chart point is not a binary32 direction
triple, so the checked reflection schedule is evaluated at the *prepared*
cosine bits that `Certified.checkInstalledReflection64` computes internally;
the resulting channel is a constant function on the chart.  Constant functions
are integrable because the outgoing-cosine measure is finite.

No new numerical model is introduced.  The response is the value returned by
`saturatedReflection64` (the final cast of `reflectionPrecast64`), which is the
kernel of `saturatedDielectricReflection64` and of
`Certified.checkInstalledReflection64`.  The ideal envelope is the *pre-cast*
double-precision value of the same checked schedule, clipped at zero.  The
one-sided error is the binary32 saturated-cast error of
`saturatedReflection64_upper`, plus an explicit scale-amplification mismatch
term; both are finite and nonnegative by construction.  The matched branch
reuses `saturatedDielectricReflection64_matched_getD_zero` (through the
already checked `matched_reflection_integral_zero`).

## Explicit, non-hidden boundary

The higher correspondence between the checked *double-precision pre-cast*
response (`reflectionPrecast64`) and the abstract real GGX/Fresnel schedule
(`Transport.reflectionPrecastReal`) is **not** proved here.  It is left as an
explicit premise `doublePrecisionIdealCorrespondence` below (compiler/libm
boundary: strict IEEE-754, no FMA / excess precision, RNE `sqrt`, and the
double arithmetic order of `reflectionPrecast64`).  Nothing in this module
assumes it; every theorem above is unconditional or states its premises.

No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.AlbedoTableCert

open Binary32 AlbedoTableLookup MeasureTheory Certified Transport
open scoped ENNReal

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedTactic false

private theorem zero_bits_value : value (0 : Bits) = 0 := by
  decide +kernel

private theorem pow2_neg_150_nonneg : (0 : ℝ) ≤ (pow2 (-150) : ℝ) := by
  norm_num [pow2]

/-! ## 1. Concrete reflection functions on the slope chart -/

/-- Native reflection response: the saturated binary32 channel of the checked
`reflectionPrecast64` schedule at prepared cosine bits and the installed
binary64 lookup scale `binary64NativeScale up`.  The returned function is
constant on the slope chart because the schedule is evaluated at fixed
prepared bits. -/
def nativeReflectionResponse
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) : (ℝ × ℝ) → ℝ :=
  fun _ => (value ((saturatedReflection64 alpha hx hy hz nv nl fresnel tint
    (binary64NativeScale up)).getD 0) : ℝ)

/-- Ideal reflection envelope: the non-clipped pre-cast double-precision
response of the very same checked schedule, before the final binary32 cast.
Clipping at zero is legitimate for a one-sided upper envelope of a nonnegative
energy channel. -/
def idealReflectionEnvelope
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) : (ℝ × ℝ) → ℝ :=
  fun _ => max 0 ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
    (binary64NativeScale up)).getD 0 : ℝ)

/-- Explicit finite nonnegative envelope error.  The `pow2 (-150)` term is the
binary32 saturated-cast absolute budget of `saturatedReflection64_upper`; the
other term absorbs the difference between `1 + 2^-24` (the relative binary32
cast factor) and the amplified native scale `nativeCastScale up`. -/
def reflectionEnvelopeError
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) : ℝ :=
  |1 + (pow2 (-24) : ℝ) - nativeCastScale up| *
      (max 0 ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
        (binary64NativeScale up)).getD 0 : ℝ)) +
    (pow2 (-150) : ℝ)

theorem reflectionEnvelopeError_nonneg
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) :
    0 ≤ reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up := by
  unfold reflectionEnvelopeError
  exact add_nonneg
    (mul_nonneg (abs_nonneg _) (le_max_left (0 : ℝ) _))
    pow2_neg_150_nonneg

/-! ## 2. Integrability -/

theorem nativeReflectionResponse_integrable
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) :
    Integrable (nativeReflectionResponse alpha hx hy hz nv nl fresnel tint up)
      Transport.outgoingCosineMeasure := by
  unfold nativeReflectionResponse
  exact integrable_const _

theorem idealReflectionEnvelope_integrable
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) :
    Integrable (idealReflectionEnvelope alpha hx hy hz nv nl fresnel tint up)
      Transport.outgoingCosineMeasure := by
  unfold idealReflectionEnvelope
  exact integrable_const _

/-! ## 3. One-sided envelope -/

/-- Unconditional a.e. envelope.  The proof cases on the checked schedule:
when the pre-cast value is nonnegative the saturated cast is bounded by
`saturatedReflection64_upper`; when the pre-cast value is negative or the
schedule rejects, the native channel is zero and the clipped envelope is zero.
The scale-amplification mismatch is absorbed by the absolute-value term, so no
lower bound on `nativeCastScale up` is needed. -/
theorem nativeReflectionResponse_envelope
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) :
    ∀ᵐ p ∂Transport.outgoingCosineMeasure,
      nativeReflectionResponse alpha hx hy hz nv nl fresnel tint up p ≤
        nativeCastScale up * idealReflectionEnvelope alpha hx hy hz nv nl fresnel tint up p +
        reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up := by
  filter_upwards [] with p
  cases hq : reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
      (binary64NativeScale up) with
  | none =>
      have hs : saturatedReflection64 alpha hx hy hz nv nl fresnel tint
          (binary64NativeScale up) = none := by
        simp [saturatedReflection64, hq]
      unfold nativeReflectionResponse idealReflectionEnvelope reflectionEnvelopeError
      simp [hs, hq, zero_bits_value, pow2]
  | some q =>
      by_cases hq0q : 0 ≤ q
      · have hbits : saturatedReflection64 alpha hx hy hz nv nl fresnel tint
            (binary64NativeScale up) = some (roundRat (saturateResponse q) false).bits := by
          simp [saturatedReflection64, hq, hq0q]
        obtain ⟨_, q', hq', hq'0, hb⟩ := saturatedReflection64_upper
          alpha hx hy hz nv nl fresnel tint (binary64NativeScale up) _ hbits
        have hq'eq : q' = q := by
          have : some q' = some q := by simpa [hq] using hq'.symm
          exact Option.some.inj this
        subst q'
        have hq0R : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0q
        have hbR : (value ((roundRat (saturateResponse q) false).bits) : ℝ) ≤
            (1 + (pow2 (-24) : ℝ)) * (q : ℝ) + (pow2 (-150) : ℝ) := by
          exact_mod_cast hb
        have hm : (1 + (pow2 (-24) : ℝ)) * (q : ℝ) ≤
            nativeCastScale up * (q : ℝ) +
              |1 + (pow2 (-24) : ℝ) - nativeCastScale up| * (q : ℝ) := by
          have habs : 1 + (pow2 (-24) : ℝ) - nativeCastScale up ≤
              |1 + (pow2 (-24) : ℝ) - nativeCastScale up| := le_abs_self _
          have hmul := mul_le_mul_of_nonneg_right habs hq0R
          nlinarith
        unfold nativeReflectionResponse idealReflectionEnvelope reflectionEnvelopeError
        simp [hbits, hq, max_eq_right hq0R]
        linarith
      · have hqneg : q < 0 := lt_of_not_ge hq0q
        have hs : saturatedReflection64 alpha hx hy hz nv nl fresnel tint
            (binary64NativeScale up) = none := by
          simp [saturatedReflection64, hq, hqneg.not_ge]
        have hmax : max 0 (q : ℝ) = 0 := by
          rw [max_eq_left]
          exact_mod_cast hqneg.le
        unfold nativeReflectionResponse idealReflectionEnvelope reflectionEnvelopeError
        simp [hs, hq, hmax, zero_bits_value, pow2]

/-! ## 4. Matched-index zero channel -/

/-- Matched-index native reflection response: `ior = oneBits` forces the
guarded dielectric Fresnel factor to zero. -/
def matchedNativeReflectionResponse
    (alpha hz nv nl vh tint : Bits) (up : Rat) : (ℝ × ℝ) → ℝ :=
  fun _ => (value ((saturatedDielectricReflection64 alpha hz nv nl vh oneBits tint
    (binary64NativeScale up)).getD 0) : ℝ)

/-- The constant matched channel is integrable. -/
theorem matchedNativeReflectionResponse_integrable
    (alpha hz nv nl vh tint : Bits) (up : Rat) :
    Integrable (matchedNativeReflectionResponse alpha hz nv nl vh tint up)
      Transport.outgoingCosineMeasure := by
  unfold matchedNativeReflectionResponse
  exact integrable_const _

/-- The matched reflection integral vanishes outright, reusing the checked
zero-channel theorem (which itself uses
`saturatedDielectricReflection64_matched_getD_zero`). -/
theorem matchedNativeReflectionResponse_integral_zero
    (alpha hz nv nl vh tint : Bits) (up : Rat) :
    (∫ p, matchedNativeReflectionResponse alpha hz nv nl vh tint up p
      ∂Transport.outgoingCosineMeasure) = 0 := by
  simpa [matchedNativeReflectionResponse] using
    (matched_reflection_integral_zero alpha hz nv nl vh tint (binary64NativeScale up))

/-! ## 5. Link to `Certified.checkInstalledReflection64` -/

/-- Dielectric-level wrapper of the native response, matching the channel
computed by the checked installed reflection schedule. -/
def dielectricReflectionResponse
    (alpha hz nv nl vh ior tint : Bits) (up : Rat) : (ℝ × ℝ) → ℝ :=
  fun _ => (value ((saturatedDielectricReflection64 alpha hz nv nl vh ior tint
    (binary64NativeScale up)).getD 0) : ℝ)

/-- The wrapper is exactly the value returned by
`Certified.checkInstalledReflection64` when that check succeeds, after its
internal direction preparation and installed scale lookup.  This ties the
concrete chart function to the checked schedule named in A4. -/
theorem dielectricReflectionResponse_of_checkInstalled
    (normal view outgoing : BitVec3) (alpha ior tint bits : Bits)
    (h : Certified.checkInstalledReflection64 normal view outgoing alpha ior tint = some bits) :
    let nv := normal.dotF32 view
    let nl := normal.dotF32 outgoing
    let eta := (div oneBits ior).bits
    let up := AlbedoTableLookup.promotedBitLookup
      AlbedoTableLookup.installedEntryQ nv alpha eta
    ∃ prepared : Certified.ReflectionDirection32,
      Certified.checkReflectionDirection32 normal view outgoing = some prepared ∧
      dielectricReflectionResponse alpha prepared.normalDot nv nl prepared.viewDot ior tint up =
        (fun _ : ℝ × ℝ => (value bits : ℝ)) := by
  change (do
    let prepared ← Certified.checkReflectionDirection32 normal view outgoing
    let nv := normal.dotF32 view
    let nl := normal.dotF32 outgoing
    let eta := (div oneBits ior).bits
    let up := AlbedoTableLookup.promotedBitLookup
      AlbedoTableLookup.installedEntryQ nv alpha eta
    saturatedDielectricReflection64 alpha prepared.normalDot nv nl prepared.viewDot
      ior tint (binary64NativeScale up)) = some bits at h
  obtain ⟨prepared, hprep, h⟩ := bindSome_exists _ _ _ h
  dsimp only
  refine ⟨prepared, hprep, ?_⟩
  funext p
  unfold dielectricReflectionResponse
  change (value ((saturatedDielectricReflection64 alpha prepared.normalDot
    (normal.dotF32 view) (normal.dotF32 outgoing) prepared.viewDot ior tint
    (binary64NativeScale (AlbedoTableLookup.promotedBitLookup
      AlbedoTableLookup.installedEntryQ (normal.dotF32 view) alpha
        ((div oneBits ior).bits)))).getD 0) : ℝ) = (value bits : ℝ)
  simp [h]

/-! ## 6. Packaging the reflection-side `CertifiedNativeDomain` fields -/

/-- All six reflection-side fields of `CertifiedNativeDomain` are discharged
outwardly by the concrete functions above.  `matched` selects the matched
zero channel; the regular branch uses the native response at prepared cosine
bits. -/
theorem reflection_side_fields
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) (matched : Bool)
    (hzV nlV vhV tintV : Bits) :
    let reflResp : (ℝ × ℝ) → ℝ :=
      if matched then matchedNativeReflectionResponse alpha hzV nv nlV vhV tintV up
      else nativeReflectionResponse alpha hx hy hz nv nl fresnel tint up
    let idealRefl : (ℝ × ℝ) → ℝ :=
      if matched then (fun _ => 0)
      else idealReflectionEnvelope alpha hx hy hz nv nl fresnel tint up
    let errorR : ℝ :=
      if matched then 0 else reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up
    Integrable reflResp Transport.outgoingCosineMeasure ∧
    Integrable idealRefl Transport.outgoingCosineMeasure ∧
    0 ≤ errorR ∧
    (∀ᵐ p ∂Transport.outgoingCosineMeasure,
      reflResp p ≤ nativeCastScale up * idealRefl p + errorR) ∧
    (matched = true → (∫ p, reflResp p ∂Transport.outgoingCosineMeasure) = 0) := by
  dsimp only
  by_cases hm : matched = true
  · subst matched
    simp only [ite_true]
    refine ⟨matchedNativeReflectionResponse_integrable alpha hzV nv nlV vhV tintV up,
      integrable_const 0, le_rfl, ?_, ?_⟩
    · filter_upwards [] with p
      unfold matchedNativeReflectionResponse
      simp [saturatedDielectricReflection64_matched_getD_zero, zero_bits_value]
    · intro _
      exact matchedNativeReflectionResponse_integral_zero alpha hzV nv nlV vhV tintV up
  · have hmf : matched = false := by
      cases matched with
      | false => rfl
      | true => contradiction
    simp only [hmf]
    refine ⟨nativeReflectionResponse_integrable alpha hx hy hz nv nl fresnel tint up,
      idealReflectionEnvelope_integrable alpha hx hy hz nv nl fresnel tint up,
      reflectionEnvelopeError_nonneg alpha hx hy hz nv nl fresnel tint up,
      nativeReflectionResponse_envelope alpha hx hy hz nv nl fresnel tint up, ?_⟩
    intro hfalse
    cases hfalse

/-! ## 7. Remaining premise (explicit, not hidden) -/

/-- The abstract ideal GGX/Fresnel envelope, supplied at the unscaled double
schedule used by `reflectionPrecastReal`.  Passing from the checked
double-precision pre-cast value (`reflectionPrecast64`, as used above) to this
real value is the remaining native-correspondence obligation.  It is a
compiler/libm premise, kept explicit here and never assumed globally. -/
def doublePrecisionIdealCorrespondence
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) (eps : ℝ) : Prop :=
  ∀ _p : ℝ × ℝ,
    max 0 ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
      (binary64NativeScale up)).getD 0 : ℝ) ≤
      Transport.reflectionPrecastReal
        (value alpha) (value hx) (value hy) (value hz) (value nv) (value nl)
        (value fresnel) 1 (value tint) + eps

/-- If the explicit double-precision/ideal correspondence premise holds, the
envelope lifts from the checked pre-cast value to the abstract real ideal.  No
part of this implication is used elsewhere in the module. -/
theorem nativeReflectionResponse_real_ideal_envelope
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) (eps : ℝ)
    (_heps : 0 ≤ eps)
    (hcorr : doublePrecisionIdealCorrespondence alpha hx hy hz nv nl fresnel tint up eps)
    (hscale : 0 ≤ nativeCastScale up) :
    ∀ᵐ p ∂Transport.outgoingCosineMeasure,
      nativeReflectionResponse alpha hx hy hz nv nl fresnel tint up p ≤
        nativeCastScale up *
          (Transport.reflectionPrecastReal
            (value alpha) (value hx) (value hy) (value hz) (value nv) (value nl)
            (value fresnel) 1 (value tint) + eps) +
        reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up := by
  have hbase := nativeReflectionResponse_envelope alpha hx hy hz nv nl fresnel tint up
  filter_upwards [hbase] with p hp
  have hc := hcorr p
  have hmul := mul_le_mul_of_nonneg_left hc hscale
  change nativeReflectionResponse alpha hx hy hz nv nl fresnel tint up p ≤
    nativeCastScale up *
      (max 0 ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
        (binary64NativeScale up)).getD 0 : ℝ)) +
      reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up at hp
  linarith

end MtlxSpec.AlbedoTableCert
