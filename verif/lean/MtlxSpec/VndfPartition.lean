import MtlxSpec.VndfResponseMeasurable

/-! Checked adaptive rectangular partitions with exact parent coverage.
SPEC: MaterialX.PBRSpec.md L319-350
Leaf acceptance requires a sound pointwise response bound. Rejected leaves
reject the tree; no unproved area fallback is introduced.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

inductive UvPartition where
  | leaf
  | splitU : Rat → UvPartition → UvPartition → UvPartition
  | splitV : Rat → UvPartition → UvPartition → UvPartition
  deriving Repr

structure UvPartitionBounds where
  range : IntegralBounds
  integral : IntegralBounds
  deriving Repr

def rectangleRangeIntegral (r : IntegralBounds) (a b c d : Rat) : IntegralBounds :=
  ⟨(b-a)*(d-c)*r.lower,(b-a)*(d-c)*r.upper⟩
def unionResponseRange (a b : IntegralBounds) : IntegralBounds :=
  ⟨min a.lower b.lower,max a.upper b.upper⟩
def UvPartitionBounds.join (a b : UvPartitionBounds) : UvPartitionBounds :=
  ⟨unionResponseRange a.range b.range,a.integral.add b.integral⟩

def checkUvPartition (leaf : Rat → Rat → Rat → Rat → Option IntegralBounds) :
    UvPartition → Rat → Rat → Rat → Rat → Option UvPartitionBounds
  | .leaf,a,b,c,d => do
      if a≤b ∧ c≤d then do
        let r ← leaf a b c d
        some ⟨r,rectangleRangeIntegral r a b c d⟩
      else none
  | .splitU q left right,a,b,c,d => do
      if a≤q ∧ q≤b then do
        let l ← checkUvPartition leaf left a q c d
        let r ← checkUvPartition leaf right q b c d
        some (l.join r)
      else none
  | .splitV q left right,a,b,c,d => do
      if c≤q ∧ q≤d then do
        let l ← checkUvPartition leaf left a b c q
        let r ← checkUvPartition leaf right a b q d
        some (l.join r)
      else none

def RectangleRangeContains (f : ℝ × ℝ → ℝ) (a b c d : Rat) (r : IntegralBounds) : Prop :=
  ∀ u ∈ Icc (a:ℝ) b, ∀ v ∈ Icc (c:ℝ) d, r.Contains (f (u,v))

theorem unionResponseRange_left (a b : IntegralBounds) (x : ℝ) (hx : a.Contains x) :
    (unionResponseRange a b).Contains x := by
  have hl : ((min a.lower b.lower:Rat):ℝ)≤(a.lower:ℝ) := by exact_mod_cast min_le_left a.lower b.lower
  have hu : (a.upper:ℝ)≤((max a.upper b.upper:Rat):ℝ) := by exact_mod_cast le_max_left a.upper b.upper
  exact ⟨hl.trans hx.1,hx.2.trans hu⟩

theorem unionResponseRange_right (a b : IntegralBounds) (x : ℝ) (hx : b.Contains x) :
    (unionResponseRange a b).Contains x := by
  have hl : ((min a.lower b.lower:Rat):ℝ)≤(b.lower:ℝ) := by exact_mod_cast min_le_right a.lower b.lower
  have hu : (b.upper:ℝ)≤((max a.upper b.upper:Rat):ℝ) := by exact_mod_cast le_max_right a.upper b.upper
  exact ⟨hl.trans hx.1,hx.2.trans hu⟩

theorem checkUvPartition_sound (leaf : Rat → Rat → Rat → Rat → Option IntegralBounds)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (hleaf : ∀ a b c d r, leaf a b c d=some r → RectangleRangeContains f a b c d r)
    (tree : UvPartition) (a b c d : Rat) (out : UvPartitionBounds)
    (h : checkUvPartition leaf tree a b c d=some out) :
    a≤b ∧ c≤d ∧ RectangleRangeContains f a b c d out.range ∧
    out.integral.Contains (uvRectangleIntegral (fun u v => f (u,v)) a b c d) := by
  induction tree generalizing a b c d out with
  | leaf =>
    unfold checkUvPartition at h
    split_ifs at h with ho
    obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hb := hleaf a b c d r hr
    have hi := rectangle_integrable_of_measurable_bounded f hf a b c d r.lower r.upper
      (by exact_mod_cast ho.1) (by exact_mod_cast ho.2) hb
    have he := uvRectangleIntegral_bounds (fun u v => f (u,v)) a b c d r.lower r.upper
      (by exact_mod_cast ho.1) (by exact_mod_cast ho.2) hi.1 hi.2 hb
    refine ⟨ho.1,ho.2,hb,?_⟩
    simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using he
  | splitU q left right il ir =>
    unfold checkUvPartition at h
    split_ifs at h with ho
    obtain ⟨l,hl,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have sl := il a q c d l hl
    have sr := ir q b c d r hr
    have hb : RectangleRangeContains f a b c d (unionResponseRange l.range r.range) := by
      intro u hu v hv
      by_cases hq : u≤(q:ℝ)
      · exact unionResponseRange_left _ _ _ (sl.2.2.1 u ⟨hu.1,hq⟩ v hv)
      · exact unionResponseRange_right _ _ _ (sr.2.2.1 u ⟨le_of_not_ge hq,hu.2⟩ v hv)
    have li := rectangle_integrable_of_measurable_bounded f hf a q c d l.range.lower l.range.upper
      (by exact_mod_cast sl.1) (by exact_mod_cast sl.2.1) sl.2.2.1
    have ri := rectangle_integrable_of_measurable_bounded f hf q b c d r.range.lower r.range.upper
      (by exact_mod_cast sr.1) (by exact_mod_cast sr.2.1) sr.2.2.1
    have he := IntegralBounds.add_sound _ _ _ _ sl.2.2.2 sr.2.2.2
    rw [uvRectangleIntegral_split_u _ _ _ _ _ _ li.2 ri.2] at he
    exact ⟨ho.1.trans ho.2,sl.2.1,hb,he⟩
  | splitV q left right il ir =>
    unfold checkUvPartition at h
    split_ifs at h with ho
    obtain ⟨l,hl,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have sl := il a b c q l hl
    have sr := ir a b q d r hr
    have hb : RectangleRangeContains f a b c d (unionResponseRange l.range r.range) := by
      intro u hu v hv
      by_cases hq : v≤(q:ℝ)
      · exact unionResponseRange_left _ _ _ (sl.2.2.1 u hu v ⟨hv.1,hq⟩)
      · exact unionResponseRange_right _ _ _ (sr.2.2.1 u hu v ⟨le_of_not_ge hq,hv.2⟩)
    have li := rectangle_integrable_of_measurable_bounded f hf a b c q l.range.lower l.range.upper
      (by exact_mod_cast sl.1) (by exact_mod_cast sl.2.1) sl.2.2.1
    have ri := rectangle_integrable_of_measurable_bounded f hf a b q d r.range.lower r.range.upper
      (by exact_mod_cast sr.1) (by exact_mod_cast sr.2.1) sr.2.2.1
    have heq : uvRectangleIntegral (fun u v => f (u,v)) a b c q+
        uvRectangleIntegral (fun u v => f (u,v)) a b q d=
        uvRectangleIntegral (fun u v => f (u,v)) a b c d := by
      unfold uvRectangleIntegral
      rw [← intervalIntegral.integral_add li.2 ri.2]
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u∈Icc (a:ℝ) b := by simpa [uIcc_of_le (by exact_mod_cast sl.1 : (a:ℝ)≤b)] using hu
      exact integral_add_adjacent_intervals (li.1 u hu') (ri.1 u hu')
    have he := IntegralBounds.add_sound _ _ _ _ sl.2.2.2 sr.2.2.2
    rw [heq] at he
    exact ⟨sl.1,ho.1.trans ho.2,hb,he⟩

def idealVndfLeafRange (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat) : Option IntegralBounds := do
  let out ← certifyIdealVndfResponseCell ax ay eta view a b c d
  some ⟨value out.response.response.joint.lower,value out.response.response.joint.upper⟩

theorem idealVndfLeafRange_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IntegralBounds) (h : idealVndfLeafRange ax ay eta view a b c d=some out) :
    RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d out := by
  unfold idealVndfLeafRange at h
  obtain ⟨cell,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  intro u hu v hv
  exact (certifyIdealVndfResponseCell_sound ax ay eta view a b c d cell hc u v hu hv).2

def certifyIdealVndfPartition (ax ay eta : Bits) (view : BitVec3) (tree : UvPartition)
    (a b c d : Rat) : Option UvPartitionBounds :=
  checkUvPartition (idealVndfLeafRange ax ay eta view) tree a b c d

theorem certifyIdealVndfPartition_sound (ax ay eta : Bits) (view : BitVec3) (tree : UvPartition)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : certifyIdealVndfPartition ax ay eta view tree a b c d=some out) :
    out.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) :=
  (checkUvPartition_sound _ _ (idealVndfCellPower_measurable ax ay eta view)
    (idealVndfLeafRange_sound ax ay eta view) tree a b c d out h).2.2.2

theorem certifyIdealVndfPartition_fixed (ax ay eta : Bits) (view : BitVec3) (tree : UvPartition)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : certifyIdealVndfPartition ax ay eta view tree a b c d=some out) :
    (FixedIntegralBounds.ofRational out.integral).toRational.Contains
      (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) :=
  FixedIntegralBounds.ofRational_contains _ _
    (certifyIdealVndfPartition_sound ax ay eta view tree a b c d out h)

end MtlxSpec.Certified
