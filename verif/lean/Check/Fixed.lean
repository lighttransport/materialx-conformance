import MtlxSpec.FixedUpper
open MtlxSpec.Certified MtlxSpec.Binary32

private def emit (rowHead : String) (out : Option FixedIntegralBounds) : IO Unit :=
  match out with
  | none => IO.println s!"{rowHead} 0 0 0"
  | some b => IO.println s!"{rowHead} 1 {b.lower.toNat} {b.upper.toNat}"
private def scalar (bits : Bits) (shift cap : Nat) : IO Unit :=
  emit s!"S {bits.toNat} {shift} {cap}" (quantizeFixedFloat bits shift cap)
private def add (a b : FixedIntegralBounds) : IO Unit :=
  emit s!"A {a.lower.toNat} {a.upper.toNat} {b.lower.toNat} {b.upper.toNat}" (fixedCheckedAdd a b)
private def width (a : FixedIntegralBounds) : IO Unit :=
  IO.println s!"W {a.lower.toNat} {a.upper.toNat} {if a.widthAccepted then 1 else 0}"

private def upper (n : Nat) : IO Unit :=
  match fixedUpper n with
  | none => IO.println s!"U {n} 0 2143289344"
  | some b => IO.println s!"U {n} 1 {b.toNat}"

def main : IO UInt32 := do
  for e in List.range 256 do
    for f in [0,1,0x007fffff] do
      for sign in [0,2147483648] do
        for shift in [0,23,46,47] do
          for cap in [0,1,37,281474976710656,281474976710657] do
            scalar (UInt32.ofNat (sign+e*8388608+f)) shift cap
  let limits : List Nat := [0,1,2,56294995341,56294995342,56294995343,
    281474976710655,281474976710656,18446744073709551614,18446744073709551615]
  for lo in limits do
    for hi in limits do
      width ⟨lo,hi⟩
      for other in limits do
        add ⟨lo,hi⟩ ⟨other,other⟩
  let mut seed : UInt32 := 0x5eed4848
  for _ in List.range 8192 do
    seed := 1664525*seed+1013904223
    let x := seed
    seed := 1664525*seed+1013904223
    scalar x (seed.toNat%48) (seed.toNat*65537%281474976710657)
  for n in List.range 8193 do upper n
  for k in List.range 49 do
    let base := 2^k
    for n in [base-1,base,base+1] do upper n
  for shift in List.range 26 do
    for m in [8388608,8388609,8388645,16777214,16777215,16777216] do
      let base := m*2^shift
      for n in [base-1,base,base+1,base+2^shift/2-1,base+2^shift/2,base+2^shift/2+1] do
        upper n
  for n in [231868948319970,231923771667225,281474976710655,281474976710656,
      281474976710657,281474976710658,18446744073709551615] do upper n
  let mut wideSeed : UInt64 := 0x5eed48483232
  for _ in List.range 8192 do
    wideSeed := wideSeed*6364136223846793005+1442695040888963407
    upper (wideSeed.toNat%281474976710657)
  return 0
