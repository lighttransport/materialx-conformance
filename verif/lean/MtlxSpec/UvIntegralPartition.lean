import MtlxSpec.MaterialMidpointCell
import MtlxSpec.VndfAdaptive

/-! Checked partitions with direct integral and pointwise leaf certificates.
SPEC: MaterialX.PBRSpec.md L319-350
Split integrability follows from retained pointwise bounds; integral leaves
may use midpoint certificates rather than area-scaled pointwise ranges.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def checkUvIntegralPartition (leaf : Rat → Rat → Rat → Rat → Option UvPartitionBounds) :
    UvPartition → Rat → Rat → Rat → Rat → Option UvPartitionBounds
  | .leaf,a,b,c,d => do
      if a≤b ∧ c≤d then do
        let r ← leaf a b c d
        some r
      else none
  | .splitU q left right,a,b,c,d => do
      if a≤q ∧ q≤b then do
        let l ← checkUvIntegralPartition leaf left a q c d
        let r ← checkUvIntegralPartition leaf right q b c d
        some (l.join r)
      else none
  | .splitV q left right,a,b,c,d => do
      if c≤q ∧ q≤d then do
        let l ← checkUvIntegralPartition leaf left a b c q
        let r ← checkUvIntegralPartition leaf right a b q d
        some (l.join r)
      else none

theorem checkUvIntegralPartition_sound (leaf : Rat → Rat → Rat → Rat → Option UvPartitionBounds)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (hleaf : ∀ a b c d r, leaf a b c d=some r → RectangleRangeContains f a b c d r.range ∧
      r.integral.Contains (uvRectangleIntegral (fun u v => f (u,v)) a b c d))
    (tree : UvPartition) (a b c d : Rat) (out : UvPartitionBounds)
    (h : checkUvIntegralPartition leaf tree a b c d=some out) :
    a≤b ∧ c≤d ∧ RectangleRangeContains f a b c d out.range ∧
    out.integral.Contains (uvRectangleIntegral (fun u v => f (u,v)) a b c d) := by
  induction tree generalizing a b c d out with
  | leaf =>
    unfold checkUvIntegralPartition at h
    split_ifs at h with ho
    obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hb := hleaf a b c d out hr
    exact ⟨ho.1,ho.2,hb.1,hb.2⟩
  | splitU q left right il ir =>
    unfold checkUvIntegralPartition at h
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
    unfold checkUvIntegralPartition at h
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

end MtlxSpec.Certified
