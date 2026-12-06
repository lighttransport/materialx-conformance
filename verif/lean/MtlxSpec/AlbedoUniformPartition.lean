import MtlxSpec.AlbedoUniformBudget

namespace MtlxSpec.Certified
open Binary32 MeasureTheory
set_option maxHeartbeats 3000000

/-- The analytic unit bound handles unresolved geometry/critical-angle boxes.
Successful physical ranges are intersected with that bound. This affects leaf
enclosures only; it never changes or replaces an installed table entry. -/
def uniformAlbedoRangeOrUnit (params : AlbedoParameterBox) (a b c d : Rat) : IntegralBounds :=
  match certifyUniformAlbedoRange params a b c d with
  | none => ⟨0,1⟩
  | some r => ⟨max 0 (value r.lower),min 1 (value r.upper)⟩

def safeUniformAlbedoLeaf (params : AlbedoParameterBox) (a b c d : Rat) : Option UvPartitionBounds := do
  if 0 < value (params 0).lower ∧ 0 ≤ value (params 2).lower ∧
      a ≤ b ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 then
    let r := uniformAlbedoRangeOrUnit params a b c d
    some ⟨r,rectangleRangeIntegral r a b c d⟩
  else none

theorem safeUniformAlbedoLeaf_sound (params : AlbedoParameterBox) (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : safeUniformAlbedoLeaf params a b c d = some out) :
    RectangleRangeContains (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) a b c d) := by
  unfold safeUniformAlbedoLeaf at h
  split_ifs at h with hd
  cases Option.some.inj h
  have hm0 : 0 < mu := lt_of_lt_of_le (by exact_mod_cast hd.1) hm.2.1
  have he0 : 0 ≤ eta := le_trans (by exact_mod_cast hd.2.1) he.2.1
  have hp : RectangleRangeContains
      (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) a b c d
      (uniformAlbedoRangeOrUnit params a b c d) := by
    intro u hu v hv
    have hv0 : 0 ≤ v := le_trans (by exact_mod_cast hd.2.2.2.1) hv.1
    have hv1 : v ≤ 1 := hv.2.trans (by exact_mod_cast hd.2.2.2.2.2)
    have hb := uniformAlbedoResponse_unit mu alpha eta u v hm0 he0 hv0 hv1
    unfold uniformAlbedoRangeOrUnit
    cases hr : certifyUniformAlbedoRange params a b c d with
    | none => simpa only [IntegralBounds.Contains,Rat.cast_zero,Rat.cast_one] using hb
    | some r =>
      have hh := (certifyUniformAlbedoRange_sound params a b c d r hr mu alpha eta u v hm ha he hu hv).2
      simp only [IntegralBounds.Contains,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one]
      exact ⟨max_le hb.1 hh.1,le_min hb.2 hh.2⟩
  have hi := rectangle_integrable_of_measurable_bounded _ (uniformAlbedoResponse_measurable mu alpha eta)
    a b c d (uniformAlbedoRangeOrUnit params a b c d).lower
    (uniformAlbedoRangeOrUnit params a b c d).upper
    (by exact_mod_cast hd.2.2.1) (by exact_mod_cast hd.2.2.2.2.1) hp
  have hb := uvRectangleIntegral_bounds (uniformAlbedoResponse mu alpha eta) a b c d
    (uniformAlbedoRangeOrUnit params a b c d).lower
    (uniformAlbedoRangeOrUnit params a b c d).upper
    (by exact_mod_cast hd.2.2.1) (by exact_mod_cast hd.2.2.2.2.1) hi.1 hi.2 hp
  refine ⟨hp,?_⟩
  simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using hb

def checkSafeUniformAlbedoIntegral (params : AlbedoParameterBox) (tree : UvPartition) (upper : Rat) : Bool :=
  checkAlbedoIntegral (safeUniformAlbedoLeaf params) tree upper

theorem checkSafeUniformAlbedoIntegral_sound (params : AlbedoParameterBox) (tree : UvPartition) (upper : Rat)
    (h : checkSafeUniformAlbedoIntegral params tree upper = true)
    (mu alpha eta : ℝ) (hm : (params 0).Contains mu)
    (ha : (params 1).Contains alpha) (he : (params 2).Contains eta) :
    uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) 0 1 0 1 ≤ (upper : ℝ) := by
  exact checkAlbedoIntegral_sound (safeUniformAlbedoLeaf params)
    (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2)
    (uniformAlbedoResponse_measurable mu alpha eta)
    (fun a b c d r hr => safeUniformAlbedoLeaf_sound params mu alpha eta hm ha he a b c d r hr)
    tree upper _ rfl h

end MtlxSpec.Certified
