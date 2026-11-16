import MtlxSpec.VndfAdaptive
open MtlxSpec.Certified MtlxSpec.Binary32

def referenceResponseRange (box : Nat → Enclosure) : Option Enclosure := do
  let f ← anisotropicFresnelExpr.idealRange box
  let one ← rangePoint oneBits
  let t ← rangeSub one f
  let r ← idealMaskedPowerRange anisotropicFresnelExpr 7 f box
  let tr ← idealMaskedPowerRange (.sub exprOne anisotropicFresnelExpr) 10 t box
  rangeAdd r tr

def main : IO Unit := do
  let some segment := idealEndpointResponseRange ⟨0x3e800000,0x3f400000⟩
      ⟨0x3e800000,0x3f000000⟩ ⟨0x3f400000,oneBits⟩ |
    throw (IO.userError "asymmetric endpoint range rejected")
  unless 3/8-1/1048576≤value segment.lower ∧ value segment.lower≤3/8 ∧
      7/8≤value segment.upper ∧ value segment.upper≤7/8+1/1048576 do
    throw (IO.userError "affine endpoint correlation was lost")
  IO.println s!"E {segment.lower} {segment.upper}"
  let vals : Array Bits := #[0x3e800000,0x3f400000,0x3f000000,0,0,0,oneBits,
    0x3f000000,0,oneBits,0x3f000000,0,oneBits]
  let box := fun i => if i=3 then (⟨0x3ef00000,0x3f080000⟩ : Enclosure)
    else (⟨vals[i%13]!,vals[i%13]!⟩ : Enclosure)
  let some old := referenceResponseRange box | throw (IO.userError "prepared reference range rejected")
  let some refined := idealResponseRange box | throw (IO.userError "prepared convex range rejected")
  unless value old.lower<value refined.lower ∧ value refined.upper<value old.upper do
    throw (IO.userError "shared-weight convex range did not strictly improve")
  IO.println s!"P {refined.lower} {refined.upper}"
  let outside : Enclosure := ⟨0xbf800000,0x40000000⟩
  let fallback := idealConvexResponseRange outside old box
  unless fallback.lower=old.lower ∧ fallback.upper=old.upper do
    throw (IO.userError "unproved unit weight changed reference range")
  let ax : Bits := 0x3e800000
  let ay : Bits := 0x3f400000
  let eta : Bits := 0x3f000000
  let view : BitVec3 := ⟨0,0,0x3f800000⟩
  let mut accepted := 0
  let mut lowerImproved := 0
  let mut correlatedNormImproved := 0
  let mut correlatedComponentImproved := 0
  let mut componentImproved : Array Nat := #[0,0,0]
  let mut negativeImproved : Array Nat := #[0,0,0]
  let mut crossingImproved : Array Nat := #[0,0,0]
  for i in List.range 8 do
    for j in List.range 8 do
      let a : Rat := i/8
      let b : Rat := (i+1)/8
      let c : Rat := j/8
      let d : Rat := (j+1)/8
      match idealHalfResponseLeafRange ax ay eta view a b c d with
      | none => pure ()
      | some out =>
        let some half := certifyIdealVndfHalfCell ax ay view a b c d | throw (IO.userError "half missing")
        let hb := idealHalfCellBox half.half
        let input := idealVndfHalfInputBox ax ay half.stretched half.cap
        let some reference := certifyIdealHalfCell input | throw (IO.userError "reference geometry missing")
        unless value reference.length.lower≤value half.half.length.lower ∧
            value half.half.length.upper≤value reference.length.upper do
          throw (IO.userError "correlated norm widened")
        if value reference.length.lower<value half.half.length.lower ∨
            value half.half.length.upper<value reference.length.upper then
          correlatedNormImproved := correlatedNormImproved+1
        for k in List.finRange 3 do
          let old := idealHalfCellBox reference k
          let new := hb k
          unless value old.lower≤value new.lower ∧ value new.upper≤value old.upper do
            throw (IO.userError "correlated component widened")
          if value old.lower<value new.lower ∨ value new.upper<value old.upper then
            correlatedComponentImproved := correlatedComponentImproved+1
        for k in List.finRange 3 do
          let some original := (idealHalfComponentExpr k.val).idealRange (idealHalfBoxEnv input) |
            throw (IO.userError "reference half component missing")
          unless value original.lower≤value (hb k).lower ∧ value (hb k).upper≤value original.upper do
            throw (IO.userError "component refinement widened original range")
          if value original.lower<value (hb k).lower ∨ value (hb k).upper<value original.upper then
            componentImproved := componentImproved.set! k.val (componentImproved[k.val]!+1)
            if value original.lower≤0 ∧ 0≤value original.upper then
              crossingImproved := crossingImproved.set! k.val (crossingImproved[k.val]!+1)
            if value original.upper<0 then
              negativeImproved := negativeImproved.set! k.val (negativeImproved[k.val]!+1)
        let some originalZ := (idealHalfComponentExpr 2).idealRange (idealHalfBoxEnv input) |
          throw (IO.userError "reference normalized component missing")
        unless value originalZ.lower≤value (hb 2).lower do
          throw (IO.userError "normalized lower refinement widened original range")
        if value originalZ.lower<value (hb 2).lower then lowerImproved := lowerImproved+1
        accepted := accepted+1
        IO.println s!"A {ax} {ay} {eta} {view.x} {view.y} {view.z} {i*2097152} {(i+1)*2097152} {j*2097152} {(j+1)*2097152} {(hb 0).lower} {(hb 0).upper} {(hb 1).lower} {(hb 1).upper} {(hb 2).lower} {(hb 2).upper} {(roundRat out.lower false).bits} {(roundRat out.upper false).bits} {half.half.length.lower} {half.half.length.upper}"
  unless correlatedNormImproved>0 ∧ correlatedComponentImproved>0 do
    throw (IO.userError "physical correlation never tightens norms and actual components")
  IO.println s!"PASS: correlated norms improved={correlatedNormImproved}, correlated components improved={correlatedComponentImproved}"
  unless crossingImproved[0]!>0 ∧ crossingImproved[1]!>0 do
    throw (IO.userError "crossing normalization never improves actual X/Y cells")
  IO.println s!"PASS: actual crossing component improvements={crossingImproved}"
  unless negativeImproved[0]!>0 ∧ negativeImproved[1]!>0 do
    throw (IO.userError "signed normalization never improves actual negative X/Y cells")
  IO.println s!"PASS: actual negative component improvements={negativeImproved}"
  unless componentImproved[0]!>0 ∧ componentImproved[1]!>0 do
    throw (IO.userError "X/Y normalization never improves actual coarse cells")
  IO.println s!"PASS: actual coarse component improvements={componentImproved}"
  unless lowerImproved>0 do throw (IO.userError "normalized lower bound never improves actual coarse cells")
  IO.println s!"PASS: actual coarse normalized lower improvements={lowerImproved}"
  unless accepted≥24 do throw (IO.userError "insufficient square-aware response cells")
  IO.println s!"PASS: square-aware ideal response cells={accepted} of 64"
