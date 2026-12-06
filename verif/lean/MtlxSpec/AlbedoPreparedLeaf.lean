import MtlxSpec.AlbedoPhysicalExpression
import MtlxSpec.AlbedoIntegralCertificate

namespace MtlxSpec.Certified
open Binary32 MeasureTheory

/-- Checked response enclosure and exact rational area multiplication. Geometry
box construction may fail via expression rejection; no guessed leaf is accepted. -/
def preparedAlbedoLeaf (boxes : Rat → Rat → Rat → Rat → Nat → Enclosure)
    (a b c d : Rat) : Option UvPartitionBounds := do
  if a ≤ b ∧ c ≤ d then
    let out ← anisotropicJointResponseExpr.range (boxes a b c d)
    let r : IntegralBounds := ⟨value out.lower,value out.upper⟩
    some ⟨r,rectangleRangeIntegral r a b c d⟩
  else none

/-- Uniform geometric containment is the remaining producer obligation. All
expression arithmetic and integration-leaf construction are checked here. -/
theorem preparedAlbedoLeaf_sound
    (boxes : Rat → Rat → Rat → Rat → Nat → Enclosure)
    (env : ℝ × ℝ → Nat → ℝ)
    (hf : Measurable (fun p => preparedPhysicalAlbedoResponse (env p)))
    (hb : ∀ (a b c d : Rat) (u v : ℝ), (a : ℝ) ≤ u → u ≤ b → (c : ℝ) ≤ v → v ≤ d →
      ∀ n, (boxes a b c d n).Contains (env (u,v) n))
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : preparedAlbedoLeaf boxes a b c d = some out) :
    RectangleRangeContains (fun p => preparedPhysicalAlbedoResponse (env p)) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral
        (fun u v => preparedPhysicalAlbedoResponse (env (u,v))) a b c d) := by
  unfold preparedAlbedoLeaf at h
  split_ifs at h with ho
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hp : RectangleRangeContains (fun p => preparedPhysicalAlbedoResponse (env p)) a b c d
      ⟨value r.lower,value r.upper⟩ := by
    intro u hu v hv
    have hs := Expr.range_sound anisotropicJointResponseExpr (boxes a b c d) (env (u,v))
      (hb a b c d u v hu.1 hu.2 hv.1 hv.2) r hr
    rw [preparedPhysicalAlbedoResponse_expr] at hs
    exact hs.2
  have hi := rectangle_integrable_of_measurable_bounded _ hf a b c d
    (value r.lower) (value r.upper) (by exact_mod_cast ho.1) (by exact_mod_cast ho.2) hp
  have he := uvRectangleIntegral_bounds
    (fun u v => preparedPhysicalAlbedoResponse (env (u,v))) a b c d
    (value r.lower) (value r.upper) (by exact_mod_cast ho.1) (by exact_mod_cast ho.2) hi.1 hi.2 hp
  refine ⟨hp,?_⟩
  simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using he

end MtlxSpec.Certified
