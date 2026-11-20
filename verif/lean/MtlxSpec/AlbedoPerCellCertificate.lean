import MtlxSpec.AlbedoErrorSumBound

/-! Concrete per-cell certificate for the herrors premises. -/
namespace MtlxSpec.AlbedoTableCert
open Binary32 Certified AlbedoTableLookup
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def cellHalf : BitVec3 := ⟨0,0,0x3f800000⟩
def cellJBox : Enclosure := ⟨1082130375,1082130465⟩
def cellPBox : Enclosure := ⟨1076033897,1076033949⟩
def cellBBox : Enclosure := ⟨1075606651,1075606742⟩
def cellWBox : Enclosure := ⟨1064682016,1064682244⟩

def cellGeo : TransmissionGeometry :=
  { half := cellHalf, rawNorm := 1038323255,
    jacobian := 1082130433, jacobianBox := cellJBox }

def cellScalar : TransmissionScalarEval :=
  { pdf := 1076033924, bsdf := 1075606695, power := 1064682126,
    jacobian := 1082130433, pdfBox := cellPBox, bsdfBox := cellBBox,
    powerBox := cellWBox }

def cellOut : Certified.CheckedTransmissionEval :=
  { geometry := cellGeo, scalar := cellScalar }

theorem cell_check_sound : checkTransmissionEval cellHalf cellHalf (⟨0,0,0xbf800000⟩ : BitVec3)
    0x3f000000 0x3fc00000 0x3f000000 0x3f000000 = some cellOut := by
  decide +kernel

theorem cell_reflection_amplitude : reflectionPrecastAmplitude 0x3f000000 0 0 0x3f800000
    0x3f000000 0x3f000000 0x3f000000 0x3f800000 (1 : Rat) ≤ 1 := by
  unfold reflectionPrecastAmplitude
  rw [binary64_scale_fallback (1 : Rat) (le_refl 1)]
  have hrat : max 0 ((reflectionPrecast64 0x3f000000 0 0 0x3f800000
      0x3f000000 0x3f000000 0x3f000000 0x3f800000 (1 : Rat)).getD (0 : Rat)) ≤ 1 := by
    decide +kernel
  exact_mod_cast hrat

theorem cell_hE : castAmplify * (binary64NativeScale (1 : Rat) : ℝ) *
    (Certified.enclosureWidthQ cellOut.scalar.bsdfBox : ℝ) ≤ (scaleReserve : ℝ)/32 := by
  rw [binary64_scale_fallback (1 : Rat) (le_refl 1)]
  simp only [cellOut, cellScalar, Rat.cast_one]
  have hw : Certified.enclosureWidthQ cellBBox ≤ (1 : Rat)/32768 := by
    decide +kernel
  have hwR : (Certified.enclosureWidthQ cellBBox : ℝ) ≤ ((1 : Rat)/32768 : ℝ) := by
    exact_mod_cast hw
  have hw0 : (0 : ℝ) ≤ (Certified.enclosureWidthQ cellBBox : ℝ) := by
    have hq : (0 : Rat) ≤ Certified.enclosureWidthQ cellBBox := by decide +kernel
    exact_mod_cast hq
  have hc0' : (0 : ℝ) ≤ 1 + (pow2 (-23) : ℝ) := by norm_num [pow2]
  have hmul := mul_le_mul castAmplify_le hwR hw0 hc0'
  have hnum : (1 + (pow2 (-23) : ℝ)) * ((1 : ℝ)/32768) ≤ (scaleReserve : ℝ)/32 := by
    norm_num [pow2, scaleReserve]
  linarith

theorem cell_cast_scale : nativeCastScale (1 : Rat) ≤ 1 + (pow2 (-24) : ℝ) + (scaleReserve : ℝ)/16 := by
  unfold nativeCastScale
  rw [binary64_scale_fallback (1 : Rat) (le_refl 1)]
  norm_num [castAmplify, scaleReserve, pow2, Binary64.pow2]

theorem cell_error_sum_bound : reflectionEnvelopeError 0x3f000000 0 0 0x3f800000
    0x3f000000 0x3f000000 0x3f000000 0x3f800000 (1 : Rat) +
    nativeTransmissionError cellOut (1 : Rat) ≤ (scaleReserve : ℝ)/8 := by
  apply error_sum_le_reserve_of_bounds
    (alpha := 0x3f000000) (hx := 0) (hy := 0) (hz := 0x3f800000)
    (nv := 0x3f000000) (nl := 0x3f000000) (fresnel := 0x3f000000)
    (tint := 0x3f800000) (up := (1 : Rat)) (out := cellOut)
  · norm_num
  · unfold nativeCastScale
    rw [binary64_scale_fallback (1 : Rat) (le_refl 1)]
    norm_num [castAmplify, scaleReserve, pow2, Binary64.pow2]
  · unfold reflectionPrecastAmplitude
    rw [binary64_scale_fallback (1 : Rat) (le_refl 1)]
    have hrat : max 0 ((reflectionPrecast64 0x3f000000 0 0 0x3f800000
        0x3f000000 0x3f000000 0x3f000000 0x3f800000 (1 : Rat)).getD (0 : Rat)) ≤ 1 := by
      decide +kernel
    exact_mod_cast hrat
  · exact cell_hE

end MtlxSpec.AlbedoTableCert
