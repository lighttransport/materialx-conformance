import MtlxSpec.HalfExpressionJetBounds
open MtlxSpec.Certified MtlxSpec.Binary32

def emit (axis k : Nat) (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) (out : SecondJetBox) : IO Unit :=
  IO.println s!"H {axis} {k} {ax} {ay} {view.x} {view.y} {view.z} {a.num} {a.den} {b.num} {b.den} {j0} {j1} {out.value.lower} {out.value.upper} {out.first.lower} {out.first.upper} {out.second.lower} {out.second.upper}"

def main : IO Unit := do
  let mut cells := 0
  for (ax,ay) in ([(0x3f800000,0x3f800000),(0x3e800000,0x3f400000)] : List (Bits × Bits)) do
    for view in ([⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
        ⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
      for phase in [1,5] do
        for height in [16,48] do
          let a : Rat := phase/8
          let b := a+1/64
          let j0 := height*262144
          let j1 := (height+1)*262144-1
          for k in List.range 4 do
            let expr := if k=0 then outgoingDotExpr else reflectedComponentExpr (k-1)
            let some out := certifyHalfExpressionJets ax ay view a b j0 j1 expr |
              throw (IO.userError "actual outgoing expression jets rejected")
            emit 0 k ax ay view a b j0 j1 out.azimuth.box
            emit 1 k ax ay view a b j0 j1 out.height.box
          cells := cells+1
  unless (certifyHalfExpressionJets oneBits oneBits ⟨0,0,oneBits⟩ 0 (1/8) 0 1 outgoingDotExpr).isNone do
    throw (IO.userError "pole derivative accepted")
  unless (certifyHalfExpressionJets oneBits oneBits ⟨0x7f800000,0,oneBits⟩ 0 (1/8) 4194304 4456447 outgoingDotExpr).isNone do
    throw (IO.userError "nonfinite view accepted")
  IO.println s!"PASS: actual incidence/reflection derivative cells={cells}, pure-axis boxes={cells*8}, pole/nonfinite rejections=2"
