import MtlxSpec.Binary32Range
open MtlxSpec.Binary32

private def emit (op : String) (a b : Enclosure) (r : Option Enclosure) : IO Unit :=
  match r with
  | none => IO.println s!"{op} {a.lower.toNat} {a.upper.toNat} {b.lower.toNat} {b.upper.toNat} 0 {quietNaN.toNat} {quietNaN.toNat}"
  | some e => IO.println s!"{op} {a.lower.toNat} {a.upper.toNat} {b.lower.toNat} {b.upper.toNat} 1 {e.lower.toNat} {e.upper.toNat}"

private def mkRange (a b : Bits) : Enclosure :=
  if value a ≤ value b then ⟨a,b⟩ else ⟨b,a⟩

private def oneCase (a b : Enclosure) : IO Unit := do
  emit "point" a b (rangePoint a.lower)
  emit "checked" a b (rangeChecked a)
  let signBits : Bits := if rangeSign a=1 then 0x3f800000 else if rangeSign a=2 then 0x40000000 else 0
  emit "sign" a b (rangePoint signBits)
  emit "add" a b (rangeAdd a b)
  emit "sub" a b (rangeSub a b)
  emit "neg" a b (rangeNeg a)
  emit "mul" a b (rangeMul a b)
  emit "inv" a b (rangeInv a)
  emit "div" a b (rangeDiv a b)
  emit "sqrt" a b (rangeSqrt a)

private def boundaries : List (Nat × Nat) :=
  [(0,0),(0x80000000,0),(0,1),(0,0x3f800000),
   (0x80000001,1),(0xbf800000,0x3f800000),(0xc0000000,0xbf800000),
   (1,0x00800000),(0x80800000,0x80000001),(0x3f800000,0x40000000),
   (0x7f000000,0x7f7fffff),(0xff7fffff,0xff000000),
   (0x7f800000,0x7f800000),(0x7fc00000,0x3f800000),(0x3f800000,0)]

def main : IO UInt32 := do
  for (al,au) in boundaries do
    for (bl,bu) in boundaries do
      oneCase ⟨UInt32.ofNat al,UInt32.ofNat au⟩ ⟨UInt32.ofNat bl,UInt32.ofNat bu⟩
  for e in List.range 256 do
    for f in [0,1,0x00400000,0x007fffff] do
      for s in [0,2147483648] do
        let x := UInt32.ofNat (s+e*8388608+f)
        oneCase (mkRange x (nextUp x)) ⟨0x3f000000,0x3fc00000⟩
  let mut seed : UInt32 := 0x5eed4444
  for _ in List.range 4096 do
    seed := 1664525*seed+1013904223
    let a := seed
    seed := 1664525*seed+1013904223
    let b := seed
    seed := 1664525*seed+1013904223
    let c := seed
    seed := 1664525*seed+1013904223
    oneCase (mkRange a b) (mkRange c seed)
  return 0
