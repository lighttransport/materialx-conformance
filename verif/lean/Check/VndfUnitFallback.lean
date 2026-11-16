import MtlxSpec.VndfUnitFallback
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut checked := 0
  let mut narrow := 0
  for (ax,ay) in ([(0x3f800000,0x3f800000),(0x3e800000,0x3f400000)] : List (Bits × Bits)) do
    for view in ([⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩] : List BitVec3) do
      for eta in ([0x3f000000,0x3fc00000] : List Bits) do
        for (a,b,c,d) in ([(0,1,0,1),(1/8,1/8+16/16777216,1/4,1/4+16/16777216),(1/2,1/2,1,1)] : List (Rat × Rat × Rat × Rat)) do
          let some out := idealVndfUnitLeafRange ax ay eta view a b c d |
            throw (IO.userError "valid unit response leaf rejected")
          unless 0≤out.lower && out.lower≤out.upper && out.upper≤1 do
            throw (IO.userError "unit leaf bounds invalid")
          if out.upper-out.lower≤1/5000 then narrow := narrow+1
          IO.println s!"L {ax} {ay} {eta} {view.x} {view.y} {view.z} {a.num} {a.den} {b.num} {b.den} {c.num} {c.den} {d.num} {d.den} {out.lower.num} {out.lower.den} {out.upper.num} {out.upper.den}"
          checked := checked+1
  unless narrow≥6 do throw (IO.userError "regular leaf precision lost")
  let tree : UvPartition := .splitU (1/2) (.splitV (1/2) .leaf .leaf) (.splitV (1/2) .leaf .leaf)
  let some whole := certifyIdealVndfUnitPartition 0x3e800000 0x3f400000 0x3fc00000
      ⟨0x3f19999a,0,0x3f4ccccd⟩ tree 0 1 0 1 |
      throw (IO.userError "whole-domain unit partition rejected")
  unless 0≤whole.integral.lower && whole.integral.lower≤whole.integral.upper && whole.integral.upper≤1 do
    throw (IO.userError "whole-domain interval invalid")
  for (eta,vz,a,b,c,d) in ([(0xbf000000,0x3f800000,0,1,0,1),
      (0x3f000000,0xbf800000,0,1,0,1),(0x3f000000,0x3f800000,-1,0,0,1),
      (0x3f000000,0x3f800000,0,1,0,2)] : List (Bits × Bits × Rat × Rat × Rat × Rat)) do
    unless (idealVndfUnitLeafRange 0x3f800000 0x3f800000 eta ⟨0,0,vz⟩ a b c d).isNone do
      throw (IO.userError "invalid unit response domain accepted")
  IO.println s!"PASS: closed-domain unit leaves={checked}, narrow regular leaves={narrow}, whole-domain integral width={whole.integral.upper-whole.integral.lower}, invalid=4"
