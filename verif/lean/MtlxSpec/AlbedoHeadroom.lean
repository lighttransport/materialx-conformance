import MtlxSpec.AlbedoSpecularReserve
import MtlxSpec.AlbedoNativeEnergyFinal

/-! Reduce the A4 headroom premise to certificate-side bounds.

The final reserve needs `nativeCastScale up * (∫ idealRefl + ∫ idealTrans) +
scaleReserve/2 <= 1 - alloc`.  The ideal pair is bounded by the certificate
upper bound `up`, and the specular/libm reserve cap gives `alloc + reserve <= 1`.
This module packages those two facts into the headroom premise. -/

namespace MtlxSpec.AlbedoTableCert
open Binary32 AlbedoTableLookup MeasureTheory Transport

set_option maxHeartbeats 1000000

/-- Headroom from a certificate upper bound on the ideal lobe pair and a
certificate-side scale bound. -/
theorem reserved_headroom_of_up (opaqueShare glass reserve : Bits) (up : Rat)
    (idealR idealT : (ℝ × ℝ) → ℝ)
    (hl : (1 : Rat) / 2 ≤ up)
    (hideal : (∫ x, idealR x ∂outgoingCosineMeasure) +
        (∫ x, idealT x ∂outgoingCosineMeasure) ≤ (up : ℝ))
    (hup : nativeCastScale up * (up : ℝ) + (scaleReserve : ℝ) / 2 ≤
      (value (Certified.clampUnitF32 reserve) : ℝ)) :
    nativeCastScale up *
        ((∫ x, idealR x ∂outgoingCosineMeasure) +
          (∫ x, idealT x ∂outgoingCosineMeasure)) +
        (scaleReserve : ℝ) / 2 ≤
      1 - (value (nativeReservedOpaqueAllocation opaqueShare glass reserve) : ℝ) := by
  have hs0 : 0 ≤ nativeCastScale up := nativeCastScale_nonneg up hl
  have hscaled := mul_le_mul_of_nonneg_left hideal hs0
  have halloc : (value (nativeReservedOpaqueAllocation opaqueShare glass reserve) : ℝ) +
      (value (Certified.clampUnitF32 reserve) : ℝ) ≤ 1 := by
    exact_mod_cast (nativeReservedOpaqueAllocation_budget opaqueShare glass reserve).2.2.2.1
  linarith

/-- The same headroom for an arbitrary allocation already known to fit under
the reserve cap. -/
theorem headroom_of_up_and_alloc (up : Rat) (alloc reserve : ℝ)
    (idealR idealT : (ℝ × ℝ) → ℝ)
    (hl : (1 : Rat) / 2 ≤ up)
    (hideal : (∫ x, idealR x ∂outgoingCosineMeasure) +
        (∫ x, idealT x ∂outgoingCosineMeasure) ≤ (up : ℝ))
    (hup : nativeCastScale up * (up : ℝ) + (scaleReserve : ℝ) / 2 ≤ reserve)
    (halloc : alloc + reserve ≤ 1) :
    nativeCastScale up *
        ((∫ x, idealR x ∂outgoingCosineMeasure) +
          (∫ x, idealT x ∂outgoingCosineMeasure)) +
        (scaleReserve : ℝ) / 2 ≤ 1 - alloc := by
  have hs0 : 0 ≤ nativeCastScale up := nativeCastScale_nonneg up hl
  have hscaled := mul_le_mul_of_nonneg_left hideal hs0
  linarith

/-- Concrete low-energy cell: ideal pair bounded by 0.49 and a half-unit
specular reserve.  This discharges `hhead` for a representative regular cell. -/
theorem headroom_concrete_low_energy (opaqueShare glass : Bits)
    (idealR idealT : (ℝ × ℝ) → ℝ)
    (hideal : (∫ x, idealR x ∂outgoingCosineMeasure) +
        (∫ x, idealT x ∂outgoingCosineMeasure) ≤ (49 : ℝ)/100) :
    nativeCastScale (1 : Rat) *
        ((∫ x, idealR x ∂outgoingCosineMeasure) +
          (∫ x, idealT x ∂outgoingCosineMeasure)) +
        (scaleReserve : ℝ) / 2 ≤
      1 - (value (nativeReservedOpaqueAllocation opaqueShare glass (0x3f000000 : Bits)) : ℝ) := by
  have _hscale0 : (0 : ℝ) ≤ (binary64NativeScale (1 : Rat) : ℝ) := by
    rw [binary64_scale_fallback (1 : Rat) (le_refl 1)]
    norm_num
  have hsc := nativeCastScale_le (1 : Rat) _hscale0
  rw [binary64_scale_fallback (1 : Rat) (le_refl 1)] at hsc
  have hscaled := mul_le_mul_of_nonneg_left hideal (nativeCastScale_nonneg (1 : Rat) (by norm_num))
  have hsc' : nativeCastScale (1 : Rat) ≤ 1 + (pow2 (-23) : ℝ) := by
    simpa using hsc
  have hscaled2 := mul_le_mul_of_nonneg_right hsc' (by norm_num : (0 : ℝ) ≤ (49 : ℝ)/100)
  have hleft : nativeCastScale (1 : Rat) *
        ((∫ x, idealR x ∂outgoingCosineMeasure) +
          (∫ x, idealT x ∂outgoingCosineMeasure)) +
        (scaleReserve : ℝ) / 2 ≤ (1 : ℝ)/2 := by
    have hnum : (1 + (pow2 (-23) : ℝ)) * ((49 : ℝ)/100) +
        (scaleReserve : ℝ)/2 ≤ (1 : ℝ)/2 := by
      norm_num [pow2, scaleReserve]
    linarith
  have hresq : value (Certified.clampUnitF32 (0x3f000000 : Bits)) = (1 : Rat)/2 := by
    decide +kernel
  have hres : (value (Certified.clampUnitF32 (0x3f000000 : Bits)) : ℝ) = (1 : ℝ)/2 := by
    rw [hresq]
    norm_num
  have hbudget : (value (nativeReservedOpaqueAllocation opaqueShare glass (0x3f000000 : Bits)) : ℝ) +
      (value (Certified.clampUnitF32 (0x3f000000 : Bits)) : ℝ) ≤ 1 := by
    exact_mod_cast (nativeReservedOpaqueAllocation_budget opaqueShare glass (0x3f000000 : Bits)).2.2.2.1
  linarith

/-- General energy/reserve headroom: any integrated ideal bound `E` whose
scaled value fits under `reserve` gives `hhead` for an allocation that also
fits under `reserve`. -/
theorem headroom_of_energy_and_reserve (up : Rat) (E reserve alloc : ℝ)
    (idealR idealT : (ℝ × ℝ) → ℝ)
    (hl : (1 : Rat) / 2 ≤ up)
    (hideal : (∫ x, idealR x ∂outgoingCosineMeasure) +
        (∫ x, idealT x ∂outgoingCosineMeasure) ≤ E)
    (hE : nativeCastScale up * E + (scaleReserve : ℝ) / 2 ≤ reserve)
    (halloc : alloc + reserve ≤ 1) :
    nativeCastScale up *
        ((∫ x, idealR x ∂outgoingCosineMeasure) +
          (∫ x, idealT x ∂outgoingCosineMeasure)) +
        (scaleReserve : ℝ) / 2 ≤ 1 - alloc := by
  have hs0 : 0 ≤ nativeCastScale up := nativeCastScale_nonneg up hl
  have hscaled := mul_le_mul_of_nonneg_left hideal hs0
  linarith

end MtlxSpec.AlbedoTableCert
