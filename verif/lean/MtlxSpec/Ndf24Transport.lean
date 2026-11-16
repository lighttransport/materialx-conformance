import MtlxSpec.Ndf24Factory

/-! The floor-grid integral is the finite uniform average, and reverse-square
transport connects that exact discrete law to the checked CDF certificate. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem ndf24_uniform_cdf_transport (alpha : Bits) (response : Bits → ℝ) :
    (∫ u in (0:ℝ)..1, response (ggxNdfCosF32 alpha (uniform24Input u)))=
      ∫ t in (0:ℝ)..1, 2*t*response (stagedNdf24Cos alpha t) := by
  let f : ℝ → ℝ := fun u => response (ggxNdfCosF32 alpha (uniform24Input u))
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
  simpa only [f,ggxNdfCosF32,stagedNdf24Cos] using hsquare

theorem ndf24_discrete_cdf_transport (alpha : Bits) (response : Bits → ℝ) :
    (∑ k ∈ Finset.range 16777216, response (ggxNdfCosF32 alpha (uniform24Bits k)))/(16777216:ℝ)=
      ∫ t in (0:ℝ)..1, 2*t*response (stagedNdf24Cos alpha t) := by
  rw [← uniform24Input_integral (fun u => response (ggxNdfCosF32 alpha u))]
  exact ndf24_uniform_cdf_transport alpha response

theorem ndf24FactoryCertificate_discrete_sound (alpha eta : Bits) (depth : Nat)
    (out : FixedIntegralBounds) (h : ndf24FactoryCertificate alpha eta depth=some out) :
    out.toRational.Contains
      ((∑ k ∈ Finset.range 16777216, (value (clampUnitF32
        (sampledCosPowerF32 alpha eta (ggxNdfCosF32 alpha (uniform24Bits k)))):ℝ))/(16777216:ℝ)) := by
  rw [ndf24_discrete_cdf_transport alpha (fun c => (value (clampUnitF32 (sampledCosPowerF32 alpha eta c)):ℝ))]
  exact (ndf24FactoryCertificate_sound alpha eta depth out h).2.1

end MtlxSpec.Certified
