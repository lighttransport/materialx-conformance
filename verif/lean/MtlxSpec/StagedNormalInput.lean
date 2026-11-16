import MtlxSpec.NormalExpandedPartition
import MtlxSpec.RealBinary32Input

/-! Staged finite schedules after rounding a uniform coordinate. Expression
range acceptance supplies the finite-input box; it is not replaced by rounding
an already transformed ideal CDF coordinate. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

noncomputable def stagedNormalInput (stage : Expr) (t : ℝ) : Bits :=
  stage.f32 (fun _ => roundUnitReal (1-t^2))

theorem stagedNormalInput_response_measurable (stage : Expr) (response : Bits → ℝ) :
    Measurable (fun t => response (stagedNormalInput stage t)) := by
  have h := unitInput_response_measurable
    (fun n => response (stage.f32 (fun _ => pack false n)))
  have hc : Measurable (fun t : ℝ => 1-t^2) := measurable_const.sub (measurable_id.pow_const 2)
  exact h.comp hc

/-- Accepted stage ranges bound the finite result, including input rounding and
all selected arithmetic dependencies. Uniform endpoint bounds are explicit. -/
theorem stagedNormalInput_compatible (stage : Expr) (a b uLo uHi : Bits) (out : Enclosure)
    (hfLo : exponent uLo<255) (hfHi : exponent uHi<255)
    (hu0 : 0≤value uLo) (huord : value uLo≤value uHi) (hu1 : value uHi≤1)
    (ha0 : 0≤value a) (hab : value a≤value b)
    (hulo : (value uLo:ℝ)≤1-(value b:ℝ)^2)
    (huhi : 1-(value a:ℝ)^2≤(value uHi:ℝ))
    (hrange : stage.range (fun _ => ⟨uLo,uHi⟩)=some out) :
    expandedInputCompatible (stagedNormalInput stage) a b out.lower out.upper := by
  intro t ht
  have ha0r : (0:ℝ)≤(value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ)≤(value b:ℝ) := by exact_mod_cast hab
  have ht0 := ha0r.trans ht.1
  have hb0 := ha0r.trans habr
  have hu : 1-t^2 ∈ Icc (value uLo:ℝ) (value uHi:ℝ) := by
    constructor <;> nlinarith [ht.1,ht.2]
  have hi := roundUnitReal_inputCompatible uLo uHi hfLo hfHi hu0 huord hu1 (1-t^2) hu
  have h := stage.range_f32_sound (fun _ => ⟨uLo,uHi⟩)
    (fun _ => roundUnitReal (1-t^2)) (fun _ => hi.1)
    (fun _ => ⟨⟨hfLo,hfHi⟩,by exact_mod_cast hi.2.1,by exact_mod_cast hi.2.2⟩) out hrange
  exact ⟨h.1,by exact_mod_cast h.2.2.1,by exact_mod_cast h.2.2.2⟩

/-- All post-stage response maps are measurable, even if the staged result is
exceptional. Unit projection handles exceptions separately from interval success. -/
theorem stagedNormalResponse_measurable (stage : Expr) (alpha eta : Bits) :
    Measurable (normalUnitResponse alpha eta (stagedNormalInput stage)) :=
  stagedNormalInput_response_measurable stage (fun x => (value (normalUnitPowerF32 x alpha eta):ℝ))

end MtlxSpec.Certified
