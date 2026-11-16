import MtlxSpec.UvIntegralPartition
import MtlxSpec.IdealRawHalfResponse

/-! Sound mixed midpoint/range material integral leaves.
SPEC: MaterialX.PBRSpec.md L319-350
Exact grid conversion never rounds rectangle endpoints. Failed midpoint checks
retain the previously proved range/area enclosure; successful bounds intersect.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def exactJetHeightIndex (q : Rat) : Option Nat :=
  let n := (Int.floor (q*16777216)).toNat
  if jetHeightQ n=q then some n else none

theorem exactJetHeightIndex_sound (q : Rat) (n : Nat) (h : exactJetHeightIndex q=some n) : jetHeightQ n=q := by
  unfold exactJetHeightIndex at h
  dsimp only at h
  split_ifs at h with he
  cases Option.some.inj h
  exact he

def IntegralBounds.intersect (a b : IntegralBounds) : IntegralBounds :=
  ⟨max a.lower b.lower,min a.upper b.upper⟩

theorem IntegralBounds.intersect_sound (a b : IntegralBounds) (x : ℝ)
    (ha : a.Contains x) (hb : b.Contains x) : (a.intersect b).Contains x := by
  simpa only [IntegralBounds.intersect,IntegralBounds.Contains,Rat.cast_max,Rat.cast_min] using
    And.intro (max_le ha.1 hb.1) (le_min ha.2 hb.2)

def materialMidpointIntegralLeaf (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat) : Option UvPartitionBounds := do
  let j0 ← exactJetHeightIndex c
  let j1 ← exactJetHeightIndex d
  let cell ← certifyMaterialMidpointCell ax ay eta view a b j0 j1
  let r := cell.response.response.azimuth.box.value
  some ⟨⟨value r.lower,value r.upper⟩,materialMidpointCellBounds cell a b j0 j1⟩

theorem certifyMaterialMidpointCell_response (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (out : MaterialMidpointCellCertificate)
    (h : certifyMaterialMidpointCell ax ay eta view a b j0 j1=some out) :
    certifyHalfResponseJets ax ay eta view a b j0 j1=some out.response := by
  unfold certifyMaterialMidpointCell at h
  split_ifs at h with hp
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact hr

theorem materialMidpointIntegralLeaf_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : UvPartitionBounds) (h : materialMidpointIntegralLeaf ax ay eta view a b c d=some out) :
    RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  unfold materialMidpointIntegralLeaf at h
  obtain ⟨j0,h0,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨j1,h1,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨cell,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have he0 := exactJetHeightIndex_sound c j0 h0
  have he1 := exactJetHeightIndex_sound d j1 h1
  constructor
  · intro u hu v hv
    have hv' : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216 := by
      rw [← he0,← he1] at hv
      simpa only [jetHeightQ_cast,Set.mem_Icc] using hv
    have hs := certifyHalfResponseJets_closed ax ay eta view a b j0 j1 cell.response
      (certifyMaterialMidpointCell_response ax ay eta view a b j0 j1 cell hc) u v hu hv'
    have hvv := hs.1.1
    rw [hs.2.2.1] at hvv
    exact hvv.2
  · rw [← he0,← he1]
    exact certifyMaterialMidpointCell_sound ax ay eta view a b j0 j1 cell hc

def materialBaseRangeIntegralLeaf (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat) : Option UvPartitionBounds := do
  if a≤b ∧ c≤d then do
    let r ← idealVndfUnitLeafRange ax ay eta view a b c d
    some ⟨r,rectangleRangeIntegral r a b c d⟩
  else none

theorem materialBaseRangeIntegralLeaf_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : UvPartitionBounds) (h : materialBaseRangeIntegralLeaf ax ay eta view a b c d=some out) :
    RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  unfold materialBaseRangeIntegralLeaf at h
  split_ifs at h with ho
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hb := idealVndfUnitLeafRange_sound ax ay eta view a b c d r hr
  have hi := rectangle_integrable_of_measurable_bounded
    (fun p => idealVndfCellPower ax ay eta view p.1 p.2) (idealVndfCellPower_measurable ax ay eta view)
    a b c d r.lower r.upper (by exact_mod_cast ho.1) (by exact_mod_cast ho.2) hb
  have he := uvRectangleIntegral_bounds (idealVndfCellPower ax ay eta view) a b c d r.lower r.upper
    (by exact_mod_cast ho.1) (by exact_mod_cast ho.2) hi.1 hi.2 hb
  refine ⟨hb,?_⟩
  simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using he

def refineMaterialRangeLeaf (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (baseline : UvPartitionBounds) : UvPartitionBounds :=
  match idealRawVndfResponseRange ax ay eta view a b c d with
  | none => baseline
  | some r =>
    let range := baseline.range.intersect r
    ⟨range,baseline.integral.intersect (rectangleRangeIntegral range a b c d)⟩

theorem refineMaterialRangeLeaf_subset (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (baseline : UvPartitionBounds) :
    baseline.range.lower≤(refineMaterialRangeLeaf ax ay eta view a b c d baseline).range.lower ∧
    (refineMaterialRangeLeaf ax ay eta view a b c d baseline).range.upper≤baseline.range.upper ∧
    baseline.integral.lower≤(refineMaterialRangeLeaf ax ay eta view a b c d baseline).integral.lower ∧
    (refineMaterialRangeLeaf ax ay eta view a b c d baseline).integral.upper≤baseline.integral.upper := by
  unfold refineMaterialRangeLeaf
  split
  · exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  · exact ⟨le_max_left _ _,min_le_left _ _,le_max_left _ _,min_le_left _ _⟩

theorem refineMaterialRangeLeaf_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (baseline : UvPartitionBounds) (hab : a≤b) (hcd : c≤d)
    (hb : RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d baseline.range ∧
      baseline.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d)) :
    RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d
      (refineMaterialRangeLeaf ax ay eta view a b c d baseline).range ∧
    (refineMaterialRangeLeaf ax ay eta view a b c d baseline).integral.Contains
      (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  unfold refineMaterialRangeLeaf
  cases hr : idealRawVndfResponseRange ax ay eta view a b c d with
  | none => exact hb
  | some r =>
    have hc := idealRawVndfResponseRange_sound ax ay eta view a b c d r hr
    have hbound : RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2)
        a b c d (baseline.range.intersect r) :=
      fun u hu v hv => IntegralBounds.intersect_sound _ _ _ (hb.1 u hu v hv) (hc u hu v hv)
    have hi := rectangle_integrable_of_measurable_bounded
      (fun p => idealVndfCellPower ax ay eta view p.1 p.2) (idealVndfCellPower_measurable ax ay eta view)
      a b c d (baseline.range.intersect r).lower (baseline.range.intersect r).upper
      (by exact_mod_cast hab) (by exact_mod_cast hcd) hbound
    have he := uvRectangleIntegral_bounds (idealVndfCellPower ax ay eta view) a b c d
      (baseline.range.intersect r).lower (baseline.range.intersect r).upper
      (by exact_mod_cast hab) (by exact_mod_cast hcd) hi.1 hi.2 hbound
    have ha : (rectangleRangeIntegral (baseline.range.intersect r) a b c d).Contains
        (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
      simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using he
    exact ⟨hbound,IntegralBounds.intersect_sound _ _ _ hb.2 ha⟩

def materialRangeIntegralLeaf (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat) : Option UvPartitionBounds := do
  if a≤b ∧ c≤d then do
    let baseline ← materialBaseRangeIntegralLeaf ax ay eta view a b c d
    some (refineMaterialRangeLeaf ax ay eta view a b c d baseline)
  else none

theorem materialRangeIntegralLeaf_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : UvPartitionBounds) (h : materialRangeIntegralLeaf ax ay eta view a b c d=some out) :
    RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  unfold materialRangeIntegralLeaf at h
  split_ifs at h with ho
  obtain ⟨baseline,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact refineMaterialRangeLeaf_sound ax ay eta view a b c d baseline ho.1 ho.2
    (materialBaseRangeIntegralLeaf_sound ax ay eta view a b c d baseline hb)

theorem materialRangeIntegralLeaf_keeps_base (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (baseline : UvPartitionBounds) (h : materialBaseRangeIntegralLeaf ax ay eta view a b c d=some baseline) :
    materialRangeIntegralLeaf ax ay eta view a b c d=
      some (refineMaterialRangeLeaf ax ay eta view a b c d baseline) := by
  have ho : a≤b ∧ c≤d := by
    unfold materialBaseRangeIntegralLeaf at h
    split_ifs at h with ho
    exact ho
  simp only [materialRangeIntegralLeaf,if_pos ho,h]
  rfl

def materialIntegralLeaf (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat) : Option UvPartitionBounds := do
  let baseline ← materialRangeIntegralLeaf ax ay eta view a b c d
  match materialMidpointIntegralLeaf ax ay eta view a b c d with
  | none => some baseline
  | some m =>
    let range := baseline.range.intersect m.range
    some ⟨range,(baseline.integral.intersect m.integral).intersect (rectangleRangeIntegral range a b c d)⟩

theorem materialIntegralLeaf_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : UvPartitionBounds) (h : materialIntegralLeaf ax ay eta view a b c d=some out) :
    RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  unfold materialIntegralLeaf at h
  obtain ⟨baseline,hb,h⟩ := bindSome_exists _ _ _ h
  have sb := materialRangeIntegralLeaf_sound ax ay eta view a b c d baseline hb
  cases hm : materialMidpointIntegralLeaf ax ay eta view a b c d with
  | none =>
    simp only [hm] at h
    cases Option.some.inj h
    exact sb
  | some m =>
    simp only [hm] at h
    cases Option.some.inj h
    have sm := materialMidpointIntegralLeaf_sound ax ay eta view a b c d m hm
    have ho : a≤b ∧ c≤d := by
      unfold materialRangeIntegralLeaf at hb
      split_ifs at hb with ho
      exact ho
    have hr : RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d
        (baseline.range.intersect m.range) :=
      fun u hu v hv => IntegralBounds.intersect_sound _ _ _ (sb.1 u hu v hv) (sm.1 u hu v hv)
    have hi := rectangle_integrable_of_measurable_bounded
      (fun p => idealVndfCellPower ax ay eta view p.1 p.2) (idealVndfCellPower_measurable ax ay eta view)
      a b c d (baseline.range.intersect m.range).lower (baseline.range.intersect m.range).upper
      (by exact_mod_cast ho.1) (by exact_mod_cast ho.2) hr
    have he := uvRectangleIntegral_bounds (idealVndfCellPower ax ay eta view) a b c d
      (baseline.range.intersect m.range).lower (baseline.range.intersect m.range).upper
      (by exact_mod_cast ho.1) (by exact_mod_cast ho.2) hi.1 hi.2 hr
    have ha : (rectangleRangeIntegral (baseline.range.intersect m.range) a b c d).Contains
        (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
      simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using he
    exact ⟨hr,IntegralBounds.intersect_sound _ _ _ (IntegralBounds.intersect_sound _ _ _ sb.2 sm.2) ha⟩

def certifyMaterialIntegralPartition (ax ay eta : Bits) (view : BitVec3) (tree : UvPartition)
    (a b c d : Rat) : Option UvPartitionBounds :=
  checkUvIntegralPartition (materialIntegralLeaf ax ay eta view) tree a b c d

theorem certifyMaterialIntegralPartition_sound (ax ay eta : Bits) (view : BitVec3) (tree : UvPartition)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : certifyMaterialIntegralPartition ax ay eta view tree a b c d=some out) :
    out.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) :=
  (checkUvIntegralPartition_sound _ _ (idealVndfCellPower_measurable ax ay eta view)
    (materialIntegralLeaf_sound ax ay eta view) tree a b c d out h).2.2.2

end MtlxSpec.Certified
