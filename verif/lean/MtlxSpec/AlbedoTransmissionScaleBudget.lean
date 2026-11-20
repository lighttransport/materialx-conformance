import MtlxSpec.AlbedoBinary64Scale
import MtlxSpec.AlbedoGuardedReserve
import MtlxSpec.AlbedoOutgoingCastBudget
import MtlxSpec.Binary64Error
import MtlxSpec.Binary32To64
import MtlxSpec.AlbedoInstalledBounds
import MtlxSpec.CheckedTransmissionGeometry
import MtlxSpec.CheckedReflectionRoundoff

namespace MtlxSpec.AlbedoTableCert
open Binary32 AlbedoTableLookup

private theorem scale_le_three (up : Rat) (hl : 1/2 ≤ up) :
    binary64NativeScale up ≤ 3 := by
  by_cases hu : 1 ≤ up
  · rw [binary64_scale_fallback up hu]
    norm_num
  · have hlt := lt_of_not_ge hu
    have hd := (binary64_scale_denominator up hl hlt.le).1
    have hp : 0 < min (1 : Rat) (Binary64.roundedValue (up + scaleReserve)) := by linarith
    have hx : 1 / min (1 : Rat) (Binary64.roundedValue (up + scaleReserve)) < 2 :=
      (div_lt_iff₀ hp).mpr (by linarith)
    have he := (abs_le.mp (binary64_scale_reciprocal_error up hl hlt)).2
    have herr : (1 : Rat) / 2^53 ≤ 1 := by norm_num
    linarith

private theorem transmission_scale_product_finite (factor : Bits) (scale : Rat)
    (hf : exponent factor < 255) (hf0 : 0 ≤ value factor) (hs : scale ≤ 3) :
    value factor * scale <
      Binary64.magnitudeRat Binary64.maxFinite + Binary64.pow2 970 := by
  have hm := finite_abs_bound factor hf
  rw [abs_of_nonneg hf0] at hm
  have hb := mul_le_mul_of_nonneg_left hs hf0
  have hmax : 3 * magnitudeRat maxFinite <
      Binary64.magnitudeRat Binary64.maxFinite + Binary64.pow2 970 := by
    set_option exponentiation.threshold 2048 in
    norm_num [magnitudeRat, maxFinite, pow2, Binary64.magnitudeRat,
      Binary64.maxFinite, Binary64.fractionSize, Binary64.pow2]
  linarith

/-- SPEC: MaterialX.PBRSpec.md L319-350
Binary64 scale multiplication followed by proposed saturation and binary32 conversion. -/
def saturatedTransmissionAtScale (factor : Bits) (scale : Rat) : Result :=
  roundRat (saturateResponse (Binary64.roundedValue (value factor * scale))) (sign factor)

/-- SPEC: MaterialX.PBRSpec.md L319-350
Guarded conversion after multiplication by the current installed scale. -/
def saturatedTransmissionScale (factor : Bits) (up : Rat) : Result :=
  saturatedTransmissionAtScale factor (binary64NativeScale up)

theorem transmissionScaleProduct_decode (factor : Bits) (up : Rat)
    (hf : exponent factor < 255) (hf0 : 0 ≤ value factor) (hl : 1/2 ≤ up) :
    ((Binary64.promoteFinite factor).bind fun promoted =>
      (Binary64.toRat promoted).bind fun x =>
        (Binary64.roundRat (x * binary64NativeScale up) (sign factor)).bind Binary64.toRat) =
      some (Binary64.roundedValue (value factor * binary64NativeScale up)) := by
  have hx : Binary32.toRat factor = some (value factor) := by
    have ht : Binary32.toRat factor =
        some (if sign factor then -magnitudeRat (magnitude factor) else magnitudeRat (magnitude factor)) := by
      simp [Binary32.toRat, show exponent factor ≠ 255 by omega]
    simpa only [value, ht, Option.getD_some]
  rw [← Option.bind_assoc, Binary64.promoteFinite_decode, hx, Option.bind_some]
  apply Binary64.roundRat_decode_value
  rw [abs_of_nonneg (mul_nonneg hf0 (binary64_scale_nonneg up hl))]
  exact transmission_scale_product_finite factor _ hf hf0 (scale_le_three up hl)

theorem saturatedTransmissionAtScale_upper (factor : Bits) (scale : Rat)
    (hf : exponent factor < 255) (hf0 : 0 ≤ value factor) (hs0 : 0 ≤ scale) (hs : scale ≤ 3) :
    exponent (saturatedTransmissionAtScale factor scale).bits < 255 ∧
      value (saturatedTransmissionAtScale factor scale).bits ≤
        (1 + pow2 (-24)) *
          ((1 + Binary64.pow2 (-53)) * (value factor * scale) +
            Binary64.pow2 (-1075)) + pow2 (-150) := by
  let q := value factor * scale
  have hq : 0 ≤ q := mul_nonneg hf0 hs0
  have hfinite := transmission_scale_product_finite factor scale hf hf0 hs
  have hr0 := Binary64.roundedValue_nonneg q hq
  have hr := (abs_le.mp (Binary64.roundedValue_nonneg_error q hq hfinite)).2
  have hup : Binary64.roundedValue q ≤
      (1 + Binary64.pow2 (-53)) * q + Binary64.pow2 (-1075) := by linarith
  have hscale : 0 ≤ 1 + pow2 (-24) := by unfold pow2; positivity
  exact ⟨saturated_round_finite _ hr0 (sign factor),
    (saturated_round_upper _ hr0 (sign factor)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hup hscale) le_rfl)⟩

theorem saturatedTransmissionAtScale_nonneg (factor : Bits) (scale : Rat)
    (hf0 : 0 ≤ value factor) (hs0 : 0 ≤ scale) :
    0 ≤ value (saturatedTransmissionAtScale factor scale).bits := by
  unfold saturatedTransmissionAtScale
  let q := Binary64.roundedValue (value factor * scale)
  have hq := Binary64.roundedValue_nonneg _ (mul_nonneg hf0 hs0)
  have hmax : 0 ≤ magnitudeRat maxFinite := magnitudeRat_nonneg _
  have hs : 0 ≤ saturateResponse q := le_min hq hmax
  rcases eq_or_lt_of_le hs with hz | hp
  · rw [← hz, roundRat_value_zero]
  · have hfin : saturateResponse q < magnitudeRat maxFinite + pow2 103 :=
      (min_le_right _ _).trans_lt (lt_add_of_pos_right _ (by unfold pow2; positivity))
    rw [roundRat_value_positive _ hp hfin]
    exact magnitudeRat_nonneg _


theorem saturatedTransmissionScale_upper (factor : Bits) (up : Rat)
    (hf : exponent factor < 255) (hf0 : 0 ≤ value factor) (hl : 1/2 ≤ up) :
    exponent (saturatedTransmissionScale factor up).bits < 255 ∧
      value (saturatedTransmissionScale factor up).bits ≤
        (1 + pow2 (-24)) *
          ((1 + Binary64.pow2 (-53)) * (value factor * binary64NativeScale up) +
            Binary64.pow2 (-1075)) + pow2 (-150) :=
  saturatedTransmissionAtScale_upper factor _ hf hf0
    (binary64_scale_nonneg up hl) (scale_le_three up hl)

theorem saturatedTransmissionScale_nonneg (factor : Bits) (up : Rat)
    (hf0 : 0 ≤ value factor) (hl : 1/2 ≤ up) :
    0 ≤ value (saturatedTransmissionScale factor up).bits :=
  saturatedTransmissionAtScale_nonneg factor _ hf0 (binary64_scale_nonneg up hl)

/-- SPEC: MaterialX.PBRSpec.md L319-350
Transmission scale and saturated conversion for the proposed fallback reserve. -/
def saturatedGuardedTransmissionScale (factor : Bits) (up : Rat) : Result :=
  saturatedTransmissionAtScale factor (guardedNativeScale up)

theorem saturatedGuardedTransmissionScale_upper (factor : Bits) (up : Rat)
    (hf : exponent factor < 255) (hf0 : 0 ≤ value factor) (hl : (1 : Rat)/2 ≤ up) :
    exponent (saturatedGuardedTransmissionScale factor up).bits < 255 ∧
      value (saturatedGuardedTransmissionScale factor up).bits ≤
        (1 + pow2 (-24)) *
          ((1 + Binary64.pow2 (-53)) * (value factor * guardedNativeScale up) +
            Binary64.pow2 (-1075)) + pow2 (-150) := by
  apply saturatedTransmissionAtScale_upper _ _ hf hf0
  · unfold guardedNativeScale
    split_ifs
    · norm_num
    · exact binary64_scale_nonneg up hl
  · unfold guardedNativeScale
    split_ifs
    · norm_num
    · exact scale_le_three up hl

/-- The clamp preserves the native cast on the representable finite range. -/
theorem saturatedTransmissionScale_eq_cast (factor : Bits) (up : Rat)
    (h : Binary64.roundedValue (value factor * binary64NativeScale up) ≤ magnitudeRat maxFinite) :
    saturatedTransmissionScale factor up =
      roundRat (Binary64.roundedValue (value factor * binary64NativeScale up)) (sign factor) := by
  simp [saturatedTransmissionScale, saturatedTransmissionAtScale, saturateResponse, min_eq_left h]

/-- After the guarded scale cast, the native binary32 tint multiplication
preserves the factor's componentwise bound. -/
theorem saturatedTransmissionScale_passive_tint (factor tint : Bits) (up : Rat)
    (hf : exponent factor < 255) (hf0 : 0 ≤ value factor) (hl : 1/2 ≤ up)
    (ht : exponent tint < 255) (ht0 : 0 ≤ value tint) (ht1 : value tint ≤ 1) :
    exponent (mul (saturatedTransmissionScale factor up).bits tint).bits < 255 ∧
      0 ≤ value (mul (saturatedTransmissionScale factor up).bits tint).bits ∧
      value (mul (saturatedTransmissionScale factor up).bits tint).bits ≤
        value (saturatedTransmissionScale factor up).bits :=
  finite_passive_tint_mul _ tint (saturatedTransmissionScale_upper factor up hf hf0 hl).1 ht
    (saturatedTransmissionScale_nonneg factor up hf0 hl) ht0 ht1

end MtlxSpec.AlbedoTableCert

namespace MtlxSpec.Certified
open Binary32 AlbedoTableCert AlbedoTableLookup

private theorem installed_promoted_lookup_lower (nv alpha eta : Bits) :
    (1 : Rat)/2 ≤ promotedBitLookup installedEntryQ nv alpha eta := by
  rw [promotedBitLookup_eq]
  unfold bitLookup
  cases hm : toRat nv <;> cases ha : toRat alpha <;> cases he : toRat eta <;>
    try simp only [Option.bind_none, Option.bind_some, Option.getD_none, Option.getD_some]
  all_goals first | exact installedLookup_lower _ _ _ | norm_num

/-- SPEC: MaterialX.PBRSpec.md L319-350
Attach the installed lookup and guarded scale cast to checked base-white
transmission. Slot two of the existing scalar schedule is the native view cosine. -/
def checkedTransmissionScaleCast (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) : Option Bits := do
  let out ← checkTransmissionEval normal view outgoing alpha eta mixture glass
  let up := promotedBitLookup installedEntryQ (normal.dotF32 view) alpha eta
  pure (saturatedTransmissionScale out.scalar.bsdf up).bits

theorem checkedTransmissionScaleCast_sound (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (bits : Bits)
    (h : checkedTransmissionScaleCast normal view outgoing alpha eta mixture glass = some bits) :
    exponent bits < 255 ∧ 0 ≤ value bits ∧
      ∃ out, checkTransmissionEval normal view outgoing alpha eta mixture glass = some out ∧
        let up := promotedBitLookup installedEntryQ (normal.dotF32 view) alpha eta
        value bits ≤ (1 + pow2 (-24)) *
          ((1 + Binary64.pow2 (-53)) * (value out.scalar.bsdf * binary64NativeScale up) +
            Binary64.pow2 (-1075)) + pow2 (-150) := by
  unfold checkedTransmissionScaleCast at h
  obtain ⟨out, hout, h⟩ := bindSome_exists _ _ _ h
  have hbits := Option.some.inj h
  rw [← hbits]
  let up := promotedBitLookup installedEntryQ (normal.dotF32 view) alpha eta
  have hl : (1 : Rat)/2 ≤ up := installed_promoted_lookup_lower _ _ _
  have hs := checkTransmissionEval_sound normal view outgoing alpha eta mixture glass out hout
  have h0 : 0 ≤ value out.scalar.bsdf := by exact_mod_cast hs.2.2.2.2.2.2.1
  have hh := saturatedTransmissionScale_upper out.scalar.bsdf up hs.2.2.2.1 h0 hl
  exact ⟨hh.1, saturatedTransmissionScale_nonneg _ _ h0 hl, out, hout, hh.2⟩

private theorem checkedTransmissionScalar_real_box (values : TransmissionScalars)
    (out : TransmissionScalarEval) (h : checkTransmissionScalars values = some out) :
    out.bsdfBox.Contains
      (evalTransmissionBsdfExpr.real (fun i => (value (transmissionScalarEnv values i) : ℝ))) := by
  unfold checkTransmissionScalars at h
  split_ifs at h with hg
  obtain ⟨jac, hj, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨pdf, hp, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨bsdf, hb, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨power, hpow, h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  cases Option.some.inj h
  exact (transmissionScalarRange_sound _ values hg.1 bsdf hb).1

/-- Pointwise pre-cast error against the real scalar schedule at the same
decoded prepared inputs. Direction preparation has a separate error budget. -/
theorem checkedTransmissionEval_prepared_error (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : CheckedTransmissionEval)
    (h : checkTransmissionEval normal view outgoing alpha eta mixture glass = some out) :
    let values := preparedTransmissionScalars normal view outgoing alpha eta mixture glass out.geometry
    |(value out.scalar.bsdf : ℝ) -
      evalTransmissionBsdfExpr.real (fun i => (value (transmissionScalarEnv values i) : ℝ))| ≤
      (enclosureWidthQ out.scalar.bsdfBox : ℝ) := by
  unfold checkTransmissionEval at h
  obtain ⟨geometry, hg, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨scalar, hs, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  dsimp only
  exact enclosure_pair_width _ _ _ (checkTransmissionScalars_sound _ scalar hs).2.2.2.2.2.2.2.2.2.1
    (checkedTransmissionScalar_real_box _ scalar hs)

/-- SPEC: MaterialX.PBRSpec.md L319-350
Checked transmission with the proposed capped and fallback reserve. -/
def checkedGuardedTransmissionScaleCast (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) : Option Bits := do
  let out ← checkTransmissionEval normal view outgoing alpha eta mixture glass
  let up := promotedBitLookup installedEntryQ (normal.dotF32 view) alpha eta
  pure (saturatedGuardedTransmissionScale out.scalar.bsdf up).bits

theorem checkedGuardedTransmissionScaleCast_finite (normal view outgoing : BitVec3)
    (alpha eta mixture glass bits : Bits)
    (h : checkedGuardedTransmissionScaleCast normal view outgoing alpha eta mixture glass = some bits) :
    exponent bits < 255 := by
  unfold checkedGuardedTransmissionScaleCast at h
  obtain ⟨out, hout, h⟩ := bindSome_exists _ _ _ h
  rw [← Option.some.inj h]
  have hs := checkTransmissionEval_sound normal view outgoing alpha eta mixture glass out hout
  have h0 : 0 ≤ value out.scalar.bsdf := by exact_mod_cast hs.2.2.2.2.2.2.1
  exact (saturatedGuardedTransmissionScale_upper _ _ hs.2.2.2.1 h0
    (installed_promoted_lookup_lower _ _ _)).1

end MtlxSpec.Certified
