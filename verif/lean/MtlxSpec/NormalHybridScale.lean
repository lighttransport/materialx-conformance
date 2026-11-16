import MtlxSpec.NormalHybridIntegral
import MtlxSpec.FinitePowerScale

namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-- Covers final power multiplication only, not outgoing BSDF geometry/PDFs. -/
def powerScaleReserve : Bits := 0x34000000

theorem powerScaleReserve_value : value powerScaleReserve=pow2 (-23) := by
  norm_num [powerScaleReserve,value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

/-- A complete certificate-to-rounded-power energy bound, conditional on the
explicit measurable, cell-compatible input map. This is CDF-space power, not an
unproved identification with the outgoing native BRDF. -/
theorem normalJointFactor_scaled_hybrid_budget (alpha eta : Bits) (stops : List Bits)
    (input : ℝ → Bits) (hp : Measurable (normalUnitResponse alpha eta input))
    (out : Enclosure) (h : normalJointFactor alpha eta stops powerScaleReserve=some out)
    (hinput : partitionInputCompatible input 0 stops)
    (hs : Measurable (scaledPowerResponse out.lower (fun t => normalPowerF32 (input t) alpha eta))) :
    (∫ t in (0:ℝ)..1, 2*t*scaledPowerResponse out.lower
      (fun t => normalPowerF32 (input t) alpha eta) t)≤1 := by
  have hb := normalJointFactor_hybrid_budget alpha eta stops powerScaleReserve input hp out h hinput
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
