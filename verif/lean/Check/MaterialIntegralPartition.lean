import MtlxSpec.AdaptiveMaterialIntegral
open MtlxSpec.Certified MtlxSpec.Binary32

def emit (label : String) (out : UvPartitionBounds) : IO Unit :=
  IO.println s!"P {label} {out.integral.lower.num} {out.integral.lower.den} {out.integral.upper.num} {out.integral.upper.den}"

def timedOption (label : String) (action : Unit → Option α) : IO (Option α) := do
  let start ← IO.monoMsNow
  let result := action ()
  IO.println s!"STAGE {label} accepted={result.isSome}"
  let finish ← IO.monoMsNow
  IO.println s!"TIME {label} {finish-start}"
  return result

def profileMaterialCell (label : String) (a b : Rat) (j0 j1 : Nat) : IO Unit := do
  IO.println s!"CELL {label}"
  let ax : Bits := 0x3e800000
  let ay : Bits := 0x3f400000
  let eta : Bits := 0x3f000000
  let view : BitVec3 := ⟨0,0,oneBits⟩
  let _ ← timedOption "geometry" (fun _ => certifyHalfGeometryJets ax ay view a b j0 j1)
  let _ ← timedOption "discriminant" (fun _ => certifyHalfExpressionJets ax ay view a b j0 j1
    (inlineHalfTransmissionExpr eta outgoingDiscriminantExpr))
  let _ ← timedOption "response" (fun _ => certifyHalfResponseJets ax ay eta view a b j0 j1)
  let _ ← timedOption "midpoint" (fun _ => certifyMaterialMidpointCell ax ay eta view a b j0 j1)
  let _ ← timedOption "baseline" (fun _ => materialRangeIntegralLeaf ax ay eta view a b (jetHeightQ j0) (jetHeightQ j1))
  let _ ← timedOption "combined" (fun _ => materialIntegralLeaf ax ay eta view a b (jetHeightQ j0) (jetHeightQ j1))

def main (args : List String) : IO Unit := do
  if args=["--profile"] then
    profileMaterialCell "coarse-interior" (1/8) (3/16) 4194304 5242880
    profileMaterialCell "coarse-horizon" (1/8) (3/16) 9437184 10485760
    profileMaterialCell "top-pole" (1/8) (3/16) 15728640 16777216
    profileMaterialCell "fine-interior" (1/8) (1/8+1/1024) 4194304 4210688
    return
  if !args.isEmpty then
    let [flag,depth] := args | throw (IO.userError "expected --adaptive depth")
    unless flag="--adaptive" do throw (IO.userError "unknown probe")
    let some fuel := depth.toNat? | throw (IO.userError "invalid depth")
    let some out := certifyAdaptiveMaterialIntegral 0x3e800000 0x3f400000 0x3f000000
        ⟨0,0,oneBits⟩ (1/5000) fuel 0 1 0 1 | throw (IO.userError "adaptive material probe rejected")
    IO.println s!"A {fuel} {out.tree.leafCount} {out.targetMet} {out.bounds.integral.lower.num} {out.bounds.integral.lower.den} {out.bounds.integral.upper.num} {out.bounds.integral.upper.den}"
    return
  let exactLeaf := fun (a b c d : Rat) => some (⟨⟨a+c,b+d⟩,⟨(b-a)*(d-c)*(a+b+c+d)/2,(b-a)*(d-c)*(a+b+c+d)/2⟩⟩ : UvPartitionBounds)
  let tree : UvPartition := .splitU (1/3) (.splitV (2/5) .leaf .leaf) (.splitV (3/7) .leaf .leaf)
  let some exact := checkUvIntegralPartition exactLeaf tree 0 1 0 1 | throw (IO.userError "direct integral partition rejected")
  unless exact.integral.lower=1 ∧ exact.integral.upper=1 do throw (IO.userError "integral leaf scaled by area twice")
  unless (checkUvIntegralPartition exactLeaf (.splitU 2 .leaf .leaf) 0 1 0 1).isNone do throw (IO.userError "outside U split accepted")
  unless (checkUvIntegralPartition exactLeaf (.splitV (-1) .leaf .leaf) 0 1 0 1).isNone do throw (IO.userError "outside V split accepted")
  unless (checkUvIntegralPartition (fun _ _ _ _ => none) tree 0 1 0 1).isNone do throw (IO.userError "missing leaf accepted")
  unless (checkUvIntegralPartition exactLeaf .leaf 1 0 0 1).isNone do throw (IO.userError "reversed rectangle accepted")
  unless (exactJetHeightIndex (1/3)).isNone do throw (IO.userError "nongrid endpoint rounded")
  let wideLeaf := fun (a b c d : Rat) => some (⟨⟨0,1⟩,⟨0,(b-a)*(d-c)/1000⟩⟩ : UvPartitionBounds)
  unless (adaptiveIntegralUvTree wideLeaf (1/5000) 1 0 (1/1024) 0 (1/1024)).leafCount=2 do
    throw (IO.userError "adaptive local budget ignored rectangle area")
  let view : BitVec3 := ⟨0,0,oneBits⟩
  let a : Rat := 1/8
  let b := a+1/1024
  let c : Rat := 1/4
  let d := c+1/1024
  let some mid := materialMidpointIntegralLeaf 0x3e800000 0x3f400000 0x3f000000 view a b c d | throw (IO.userError "actual midpoint leaf rejected")
  emit "midpoint" mid
  let some combined := materialIntegralLeaf 0x3e800000 0x3f400000 0x3f000000 view a b c d | throw (IO.userError "mixed leaf rejected")
  unless mid.integral.lower≤combined.integral.lower ∧ combined.integral.upper≤mid.integral.upper do throw (IO.userError "intersection lost midpoint bound")
  emit "mixed" combined
  let some coarseLeaf := materialIntegralLeaf 0x3e800000 0x3f400000 0x3f000000 view (1/8) (3/16) (1/4) (5/16) |
    throw (IO.userError "coarse material leaf rejected")
  let coarseArea : Rat := (1/16)*(1/16)
  unless coarseArea*coarseLeaf.range.lower≤coarseLeaf.integral.lower ∧
      coarseLeaf.integral.upper≤coarseArea*coarseLeaf.range.upper do
    throw (IO.userError "tight pointwise range was discarded from the integral")
  let patchTree : UvPartition := .splitU a .leaf (.splitU b (.splitV c .leaf (.splitV d .leaf .leaf)) .leaf)
  let some whole := certifyMaterialIntegralPartition 0x3e800000 0x3f400000 0x3f000000 view patchTree 0 1 0 1 | throw (IO.userError "whole-square mixed partition rejected")
  emit "whole" whole
  unless whole.integral.lower≤whole.integral.upper ∧ 0≤whole.integral.lower ∧ whole.integral.upper≤1 do throw (IO.userError "whole-square passivity intersection lost")
  unless whole.integral.upper-whole.integral.lower>1/5000 do throw (IO.userError "coarse whole-square unexpectedly claimed requested precision")
  let some exhausted := certifyAdaptiveMaterialIntegral oneBits oneBits 0x3f000000 view (1/5000) 0 0 1 0 1 | throw (IO.userError "zero-fuel certificate rejected")
  unless !exhausted.targetMet do throw (IO.userError "fuel exhaustion claimed precision")
  let some negative := certifyAdaptiveMaterialIntegral oneBits oneBits 0x3f000000 view (-1) 0 0 1 0 1 | throw (IO.userError "negative target audit rejected")
  unless !negative.targetMet do throw (IO.userError "negative target accepted")
  IO.println "PASS: exact U/V integral coverage, 5 mixed material leaves, midpoint intersection, nongrid/invalid/missing rejections, precision/exhaustion guards"
