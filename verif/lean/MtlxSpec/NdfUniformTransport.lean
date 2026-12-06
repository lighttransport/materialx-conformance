import MtlxSpec.NdfJointFactor

/-! Reverse-square CDF transport for the concrete NDF finite schedule. This is
continuous uniform input followed by RNE, not a proof of the PCG 24-bit law. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem ndf_uniform_cdf_transport (alpha : Bits) (response : Bits → ℝ) :
    (∫ u in (0:ℝ)..1, response (ggxNdfCosF32 alpha (roundUnitReal u)))=
      ∫ t in (0:ℝ)..1, 2*t*response (stagedNormalInput (ggxNdfCosExpr alpha) t) := by
  let f : ℝ → ℝ := fun u => response (ggxNdfCosF32 alpha (roundUnitReal u))
  have hreverse := integral_comp_sub_left f (a := (0:ℝ)) (b := 1) 1
  have hsquare := square_cdf_integral (fun t => f (1-t^2))
  have hleft : (∫ v in (0:ℝ)..1, f (1-(Real.sqrt v)^2))=
      ∫ v in (0:ℝ)..1, f (1-v) := by
    apply integral_congr
    intro v hv
    have hv0 : 0≤v := by simpa using hv.1
    change f (1-(Real.sqrt v)^2)=f (1-v)
    rw [Real.sq_sqrt hv0]
  rw [hleft] at hsquare
  have hreverse' : (∫ v in (0:ℝ)..1, f (1-v))=∫ u in (0:ℝ)..1, f u := by
    simpa only [sub_self,sub_zero] using hreverse
  rw [hreverse'] at hsquare
  simpa only [f,ggxNdfCosF32,stagedNormalInput] using hsquare

theorem ndfFactoryCertificate_uniform_sound (alpha eta : Bits) (depth : Nat)
    (out : FixedIntegralBounds) (h : ndfFactoryCertificate alpha eta depth=some out) :
    out.toRational.Contains (∫ u in (0:ℝ)..1,
      (value (clampUnitF32 (sampledCosPowerF32 alpha eta (ggxNdfCosF32 alpha (roundUnitReal u)))):ℝ)) := by
  rw [ndf_uniform_cdf_transport alpha (fun c => (value (clampUnitF32 (sampledCosPowerF32 alpha eta c)):ℝ))]
  exact (ndfFactoryCertificate_sound alpha eta depth out h).2.1

theorem ndfFactoryFactor_uniform_scaled_budget (alpha eta : Bits) (depth : Nat)
    (out : Enclosure) (h : ndfFactoryFactor alpha eta depth powerScaleReserve=some out) :
    (∫ u in (0:ℝ)..1,
      (value (scaleUnitF32 out.lower (sampledCosPowerF32 alpha eta
        (ggxNdfCosF32 alpha (roundUnitReal u)))):ℝ))≤1 := by
  rw [ndf_uniform_cdf_transport alpha (fun c => (value (scaleUnitF32 out.lower (sampledCosPowerF32 alpha eta c)):ℝ))]
  exact ndfFactoryFactor_scaled_budget alpha eta depth out h

end MtlxSpec.Certified
