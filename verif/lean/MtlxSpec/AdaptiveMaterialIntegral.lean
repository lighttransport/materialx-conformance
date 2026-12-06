import MtlxSpec.MaterialIntegralLeaf

/-! Area-budgeted adaptive actual material integral certificates.
SPEC: MaterialX.PBRSpec.md L319-350
Tree generation is heuristic; coverage and final global width are checked
independently. Fuel exhaustion never proves the requested precision.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def adaptiveIntegralUvTree (leaf : Rat → Rat → Rat → Rat → Option UvPartitionBounds) (target : Rat) :
    Nat → Rat → Rat → Rat → Rat → UvPartition
  | 0,_,_,_,_ => .leaf
  | fuel+1,a,b,c,d =>
      let narrow := match leaf a b c d with
        | some r => decide (0≤r.integral.upper-r.integral.lower ∧
            r.integral.upper-r.integral.lower≤target*(b-a)*(d-c))
        | none => false
      if narrow then .leaf
      else if b-a≥d-c then
        let q := (a+b)/2
        .splitU q (adaptiveIntegralUvTree leaf target fuel a q c d)
          (adaptiveIntegralUvTree leaf target fuel q b c d)
      else
        let q := (c+d)/2
        .splitV q (adaptiveIntegralUvTree leaf target fuel a b c q)
          (adaptiveIntegralUvTree leaf target fuel a b q d)

def certifyAdaptiveMaterialIntegral (ax ay eta : Bits) (view : BitVec3) (target : Rat) (fuel : Nat)
    (a b c d : Rat) : Option AdaptiveUvCertificate := do
  let leaf := materialIntegralLeaf ax ay eta view
  let tree := adaptiveIntegralUvTree leaf target fuel a b c d
  let out ← checkUvIntegralPartition leaf tree a b c d
  some ⟨tree,out,decide (partitionWidthAccepted out target)⟩

theorem certifyAdaptiveMaterialIntegral_sound (ax ay eta : Bits) (view : BitVec3) (target : Rat) (fuel : Nat)
    (a b c d : Rat) (out : AdaptiveUvCertificate)
    (h : certifyAdaptiveMaterialIntegral ax ay eta view target fuel a b c d=some out) :
    out.bounds.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  unfold certifyAdaptiveMaterialIntegral at h
  obtain ⟨bounds,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact certifyMaterialIntegralPartition_sound ax ay eta view _ a b c d bounds hb

theorem certifyAdaptiveMaterialIntegral_width (ax ay eta : Bits) (view : BitVec3) (target : Rat) (fuel : Nat)
    (a b c d : Rat) (out : AdaptiveUvCertificate)
    (h : certifyAdaptiveMaterialIntegral ax ay eta view target fuel a b c d=some out)
    (hw : out.targetMet=true) :
    (out.bounds.integral.upper:ℝ)-(out.bounds.integral.lower:ℝ)≤(target:ℝ) := by
  unfold certifyAdaptiveMaterialIntegral at h
  obtain ⟨bounds,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hh : partitionWidthAccepted bounds target := of_decide_eq_true hw
  exact_mod_cast hh.2.2

end MtlxSpec.Certified
