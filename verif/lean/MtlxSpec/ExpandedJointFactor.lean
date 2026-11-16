import MtlxSpec.NormalExpandedPartition
import MtlxSpec.NormalHybridScale

/-! Shared factors consume the checked upper for expanded finite-input boxes.
The 2^-23 reserve still covers final projected-power scaling only. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def expandedJointFactor (alpha eta : Bits) (cells : List ExpandedNormalCell) (reserve : Bits) :
    Option Enclosure := do
  let certificate ← expandedNormalCertificate alpha eta cells
  let upper ← certificate.binary32Upper
  jointFactor upper reserve

theorem expandedJointFactor_budget (alpha eta : Bits) (cells : List ExpandedNormalCell) (reserve : Bits)
    (input : ℝ → Bits) (hp : Measurable (normalUnitResponse alpha eta input))
    (hinput : expandedPartitionCompatible input 0 cells)
    (out : Enclosure) (h : expandedJointFactor alpha eta cells reserve=some out) :
    0≤(value out.lower:ℝ) ∧
    (value out.lower:ℝ)*(∫ t in (0:ℝ)..1, 2*t*normalUnitResponse alpha eta input t)≤1-(value reserve:ℝ) := by
  obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
  have hi := (expandedNormalCertificate_sound alpha eta cells input hp hinput certificate hc).2.1
  have hb := (FixedIntegralBounds.binary32Upper_sound certificate _ hi upper hu).2
  exact ⟨(jointFactor_sound upper reserve out hf).2.2.2.1,jointFactor_budget upper reserve out _ hf hb⟩

theorem expandedJointFactor_scaled_budget (alpha eta : Bits) (cells : List ExpandedNormalCell)
    (input : ℝ → Bits) (hp : Measurable (normalUnitResponse alpha eta input))
    (hinput : expandedPartitionCompatible input 0 cells)
    (out : Enclosure) (h : expandedJointFactor alpha eta cells powerScaleReserve=some out)
    (hs : Measurable (scaledPowerResponse out.lower (fun t => normalPowerF32 (input t) alpha eta))) :
    (∫ t in (0:ℝ)..1, 2*t*scaledPowerResponse out.lower
      (fun t => normalPowerF32 (input t) alpha eta) t)≤1 := by
  have hb := expandedJointFactor_budget alpha eta cells powerScaleReserve input hp hinput out h
  have hfinite : exponent out.lower<255 := by
    obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
    exact (jointFactor_sound upper powerScaleReserve out hf).2.2.2.2.1.1
  have hp' : Measurable (unitPowerResponse (fun t => normalPowerF32 (input t) alpha eta)) := by
    change Measurable (fun t => (value (clampUnitF32 (normalPowerF32 (input t) alpha eta)):ℝ)) at hp ⊢
    exact hp
  have hb' : (value out.lower:ℝ)*
      (∫ t in (0:ℝ)..1, 2*t*unitPowerResponse (fun t => normalPowerF32 (input t) alpha eta) t)≤
        1-(pow2 (-23):ℝ) := by
    simpa only [unitPowerResponse,normalUnitResponse,normalUnitPowerF32,powerScaleReserve_value] using hb.2
  exact scaleUnitF32_integral_budget out.lower _ hfinite (by exact_mod_cast hb.1) hp' hs hb'

end MtlxSpec.Certified
