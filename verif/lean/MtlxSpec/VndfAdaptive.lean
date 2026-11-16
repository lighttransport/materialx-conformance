import MtlxSpec.VndfUnitFallback

/-! Bounded adaptive tree generation with independent checked coverage/width.
SPEC: MaterialX.PBRSpec.md L319-350
Generation is a heuristic; checked integral bounds and final width decide
acceptance. Reaching the depth limit never asserts the requested precision.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def adaptiveUvTree (leaf : Rat → Rat → Rat → Rat → Option IntegralBounds) (tolerance : Rat) :
    Nat → Rat → Rat → Rat → Rat → UvPartition
  | 0,_,_,_,_ => .leaf
  | fuel+1,a,b,c,d =>
      let narrow := match leaf a b c d with
        | some r => decide (0≤r.upper-r.lower ∧ r.upper-r.lower≤tolerance)
        | none => false
      if narrow then .leaf
      else if b-a≥d-c then
        let q := (a+b)/2
        .splitU q (adaptiveUvTree leaf tolerance fuel a q c d)
          (adaptiveUvTree leaf tolerance fuel q b c d)
      else
        let q := (c+d)/2
        .splitV q (adaptiveUvTree leaf tolerance fuel a b c q)
          (adaptiveUvTree leaf tolerance fuel a b q d)

def UvPartition.leafCount : UvPartition → Nat
  | .leaf => 1
  | .splitU _ l r => l.leafCount+r.leafCount
  | .splitV _ l r => l.leafCount+r.leafCount

structure AdaptiveUvCertificate where
  tree : UvPartition
  bounds : UvPartitionBounds
  targetMet : Bool

def partitionWidthAccepted (out : UvPartitionBounds) (target : Rat) : Prop :=
  0≤target ∧ out.integral.lower≤out.integral.upper ∧ out.integral.upper-out.integral.lower≤target
instance (out : UvPartitionBounds) (target : Rat) : Decidable (partitionWidthAccepted out target) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def certifyAdaptiveIdealVndf (ax ay eta : Bits) (view : BitVec3) (target : Rat) (fuel : Nat)
    (a b c d : Rat) : Option AdaptiveUvCertificate := do
  let leaf := idealVndfUnitLeafRange ax ay eta view
  let tree := adaptiveUvTree leaf target fuel a b c d
  let out ← checkUvPartition leaf tree a b c d
  some ⟨tree,out,decide (partitionWidthAccepted out target)⟩

theorem certifyAdaptiveIdealVndf_sound (ax ay eta : Bits) (view : BitVec3) (target : Rat) (fuel : Nat)
    (a b c d : Rat) (out : AdaptiveUvCertificate)
    (h : certifyAdaptiveIdealVndf ax ay eta view target fuel a b c d=some out) :
    out.bounds.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  unfold certifyAdaptiveIdealVndf at h
  obtain ⟨bounds,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact certifyIdealVndfUnitPartition_sound ax ay eta view _ a b c d bounds hb

theorem certifyAdaptiveIdealVndf_width (ax ay eta : Bits) (view : BitVec3) (target : Rat) (fuel : Nat)
    (a b c d : Rat) (out : AdaptiveUvCertificate)
    (h : certifyAdaptiveIdealVndf ax ay eta view target fuel a b c d=some out)
    (hw : out.targetMet=true) :
    (out.bounds.integral.upper:ℝ)-(out.bounds.integral.lower:ℝ)≤(target:ℝ) := by
  unfold certifyAdaptiveIdealVndf at h
  obtain ⟨bounds,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hh : partitionWidthAccepted bounds target := of_decide_eq_true hw
  exact_mod_cast hh.2.2

end MtlxSpec.Certified
