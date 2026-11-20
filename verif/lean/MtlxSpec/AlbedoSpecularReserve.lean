import MtlxSpec.AlbedoMatchedDiffuseNative

/-! Specular/libm reserve cap for the matched opaqueShare allocation.

The patched native path caps its opaqueShare allocation by the predecessor of
`1 - reserve`, where `reserve` bounds F0, F90, coat, sheen and the libm/scale
margin.  This module models that extra cap, reusing the A1 cap and coefficient
schedules, and proves the same matched outgoing-energy composition for the
capped allocation. -/

namespace MtlxSpec.AlbedoTableCert
open Binary32 MeasureTheory Transport
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Native allocation after the specular/libm reserve cap. -/
def nativeReservedOpaqueAllocation (opaqueShare glass reserve : Bits) : Bits :=
  let cap := nativeOpaqueCap (Certified.clampUnitF32 reserve)
  let alloc := nativeOpaqueAllocation opaqueShare glass
  if value cap ≤ value alloc then cap else alloc

theorem nativeReservedOpaqueAllocation_budget (opaqueShare glass reserve : Bits) :
    exponent (nativeReservedOpaqueAllocation opaqueShare glass reserve) < 255 ∧
      0 ≤ value (nativeReservedOpaqueAllocation opaqueShare glass reserve) ∧
      value (nativeReservedOpaqueAllocation opaqueShare glass reserve) +
        value (Certified.clampUnitF32 glass) ≤ 1 ∧
      value (nativeReservedOpaqueAllocation opaqueShare glass reserve) +
        value (Certified.clampUnitF32 reserve) ≤ 1 ∧
      value (nativeReservedOpaqueAllocation opaqueShare glass reserve) ≤
        value (nativeOpaqueAllocation opaqueShare glass) := by
  obtain ⟨hcf, hc0, hc1⟩ := nativeOpaqueCap_bounds (Certified.clampUnitF32 reserve)
  obtain ⟨haf, ha0, ha1⟩ := nativeOpaqueAllocation_budget opaqueShare glass
  have hrg0 : 0 ≤ value (Certified.clampUnitF32 reserve) :=
    (Certified.clampUnitF32_range reserve).2.1
  unfold nativeReservedOpaqueAllocation
  by_cases hle : value (nativeOpaqueCap (Certified.clampUnitF32 reserve)) ≤
      value (nativeOpaqueAllocation opaqueShare glass)
  · rw [if_pos hle]
    have hcapR : value (nativeOpaqueCap (Certified.clampUnitF32 reserve)) ≤
        1 - value (Certified.clampUnitF32 reserve) := by
      simpa only [Certified.clampUnitF32_idempotent] using hc1
    have hcapG : value (nativeOpaqueCap (Certified.clampUnitF32 reserve)) ≤
        1 - value (Certified.clampUnitF32 glass) := by
      linarith
    exact ⟨hcf, hc0, by linarith, by linarith, hle⟩
  · rw [if_neg hle]
    have hcapR : value (nativeOpaqueAllocation opaqueShare glass) ≤
        1 - value (Certified.clampUnitF32 reserve) := by
      have hlt : value (nativeOpaqueAllocation opaqueShare glass) <
          value (nativeOpaqueCap (Certified.clampUnitF32 reserve)) := lt_of_not_ge hle
      have hcapR' : value (nativeOpaqueCap (Certified.clampUnitF32 reserve)) ≤
          1 - value (Certified.clampUnitF32 reserve) := by
        simpa only [Certified.clampUnitF32_idempotent] using hc1
      exact hlt.le.trans hcapR'
    exact ⟨haf, ha0, ha1, by linarith, le_rfl⟩

/-- Coefficient used by the patched native path after the reserve cap. -/
def nativeReservedLambertCoefficient (opaqueShare glass reserve : Bits) : Bits :=
  nativeLambertCoefficient (nativeReservedOpaqueAllocation opaqueShare glass reserve)

theorem nativeReservedLambertCoefficient_bounds (opaqueShare glass reserve : Bits) :
    exponent (nativeReservedLambertCoefficient opaqueShare glass reserve) < 255 ∧
      0 ≤ value (nativeReservedLambertCoefficient opaqueShare glass reserve) ∧
      Real.pi * (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ) ≤
        (value (nativeReservedOpaqueAllocation opaqueShare glass reserve) : ℝ) := by
  obtain ⟨haf, ha0, _, hsum, _⟩ := nativeReservedOpaqueAllocation_budget opaqueShare glass reserve
  have hr0 : 0 ≤ value (Certified.clampUnitF32 reserve) :=
    (Certified.clampUnitF32_range reserve).2.1
  have ha1 : value (nativeReservedOpaqueAllocation opaqueShare glass reserve) ≤ 1 := by
    linarith
  exact nativeLambertCoefficient_bounds _ haf ha0 ha1

/-- Matched outgoing composition for the reserve-capped allocation. -/
theorem nativeReserved_matched_outgoing_upper (opaqueShare glass reserve : Bits)
    (passive matchedEnergy : ℝ) (hp1 : passive ≤ 1)
    (hg : matchedEnergy ≤ (value (Certified.clampUnitF32 glass) : ℝ)) :
    (∫ _ : ℝ × ℝ, passive *
      (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ)
      ∂outgoingCosineMeasure) + matchedEnergy ≤ 1 := by
  let alloc := nativeReservedOpaqueAllocation opaqueShare glass reserve
  obtain ⟨_, ha0, haGlass, _haReserve, _⟩ :=
    nativeReservedOpaqueAllocation_budget opaqueShare glass reserve
  obtain ⟨_, hc0, hcoef⟩ := nativeReservedLambertCoefficient_bounds opaqueShare glass reserve
  have hg0 : 0 ≤ value (Certified.clampUnitF32 glass) :=
    (Certified.clampUnitF32_range glass).2.1
  have ha1 : value alloc ≤ 1 := by linarith
  have hconv : (∫ _ : ℝ × ℝ, passive *
      (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ)
      ∂outgoingCosineMeasure) =
      Real.pi * (passive * (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ)) := by
    rw [integral_const, measureReal_def, outgoingCosineMeasure_univ,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  rw [hconv]
  have hpass : Real.pi * (passive *
      (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ)) ≤
      Real.pi * (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    exact mul_le_of_le_one_left (by exact_mod_cast hc0) hp1
  have hsumGlass : (value alloc : ℝ) + (value (Certified.clampUnitF32 glass) : ℝ) ≤ 1 := by
    exact_mod_cast haGlass
  linarith

/-- The reserve-capped diffuse integral alone fits under the opaque allocation. -/
theorem nativeReserved_diffuse_integral_le_allocation (opaqueShare glass reserve : Bits)
    (passive : ℝ) (hp1 : passive ≤ 1) :
    (∫ _ : ℝ × ℝ, passive *
      (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ)
      ∂outgoingCosineMeasure) ≤
      (value (nativeReservedOpaqueAllocation opaqueShare glass reserve) : ℝ) := by
  obtain ⟨_, hc0, hcoef⟩ := nativeReservedLambertCoefficient_bounds opaqueShare glass reserve
  have hconv : (∫ _ : ℝ × ℝ, passive *
      (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ)
      ∂outgoingCosineMeasure) =
      Real.pi * (passive * (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ)) := by
    rw [integral_const, measureReal_def, outgoingCosineMeasure_univ,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  rw [hconv]
  calc
    Real.pi * (passive * (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ))
        ≤ Real.pi * (value (nativeReservedLambertCoefficient opaqueShare glass reserve) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
          exact mul_le_of_le_one_left (by exact_mod_cast hc0) hp1
    _ ≤ (value (nativeReservedOpaqueAllocation opaqueShare glass reserve) : ℝ) := hcoef

end MtlxSpec.AlbedoTableCert
