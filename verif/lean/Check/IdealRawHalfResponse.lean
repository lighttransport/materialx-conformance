import MtlxSpec.MaterialIntegralLeaf
open MtlxSpec.Certified MtlxSpec.Binary32

abbrev RangeCase := Bits × Bits × Bits × BitVec3 × Rat × Rat × Rat × Rat

def main : IO Unit := do
  let normal : BitVec3 := ⟨0,0,oneBits⟩
  let mut cases : List RangeCase := []
  for i in List.range 8 do
    for j in List.range 8 do
      cases := cases++([(0x3e800000,0x3f400000,0x3f000000,normal,i/8,(i+1)/8,j/8,(j+1)/8)] : List RangeCase)
  for view in ([normal,⟨0x3f19999a,0,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
    for phase in ([1,5] : List Nat) do
      for n in ([256,1024] : List Nat) do
        let a : Rat := phase/8
        cases := cases++([(0x3e800000,0x3f400000,0x3f000000,view,a,a+1/(n:Rat),1/4,1/4+1/(n:Rat))] : List RangeCase)
  for (ax,ay,j) in ([(oneBits,oneBits,7350000),(oneBits,oneBits,7420000),
      (0x3e800000,0x3f400000,11900000),(0x3e800000,0x3f400000,12000000)] : List (Bits×Bits×Nat)) do
    cases := cases++([(ax,ay,0x3fc00000,normal,1/8,1/8+1/4096,j/16777216,(j+4095)/16777216)] : List RangeCase)
  let mut accepted := 0
  let mut strict := 0
  let mut rejected := 0
  let mut strictViews : List Bits := []
  for (ax,ay,eta,view,a,b,c,d) in cases do
    let some base := materialBaseRangeIntegralLeaf ax ay eta view a b c d |
      throw (IO.userError "base range rejected a valid diagnostic cell")
    let candidate := idealRawVndfResponseRange ax ay eta view a b c d
    let out := refineMaterialRangeLeaf ax ay eta view a b c d base
    unless base.range.lower≤out.range.lower ∧ out.range.lower≤out.range.upper ∧ out.range.upper≤base.range.upper ∧
        base.integral.lower≤out.integral.lower ∧ out.integral.lower≤out.integral.upper ∧ out.integral.upper≤base.integral.upper do
      throw (IO.userError "raw pointwise refinement widened/invalidated previous range or integral")
    if base.range.lower<out.range.lower ∨ out.range.upper<base.range.upper then
      strict := strict+1
      strictViews := view.x::strictViews
    match candidate with
    | none =>
      rejected := rejected+1
      unless out.range.lower=base.range.lower ∧ out.range.upper=base.range.upper ∧
          out.integral.lower=base.integral.lower ∧ out.integral.upper=base.integral.upper do
        throw (IO.userError "failed optional raw producer changed the base")
    | some raw =>
      accepted := accepted+1
      IO.println s!"P {ax} {ay} {eta} {view.x} {view.y} {view.z} {a.num} {a.den} {b.num} {b.den} {c.num} {c.den} {d.num} {d.den} {raw.lower.num} {raw.lower.den} {raw.upper.num} {raw.upper.den} {out.range.lower.num} {out.range.lower.den} {out.range.upper.num} {out.range.upper.den} {base.range.lower.num} {base.range.lower.den} {base.range.upper.num} {base.range.upper.den}"
  unless accepted>0 ∧ strict>0 ∧ rejected>0 do throw (IO.userError "missing accepted/improved/fallback raw cases")
  unless strictViews.contains 0 ∧ strictViews.contains 0x3f19999a ∧ strictViews.contains 0x3f7eb77f do
    throw (IO.userError "pointwise raw refinement did not improve every tested view family")
  for eta in ([0x7f800000,0x7fc00000] : List Bits) do
    unless (idealRawVndfResponseRange oneBits oneBits eta normal (1/8) (1/4) (1/4) (3/8)).isNone do
      throw (IO.userError "nonfinite raw response parameter accepted")
  IO.println s!"PASS: physical raw range cases={cases.length}, accepted={accepted}, strict={strict}, fallback={rejected}, all three view families improved"
