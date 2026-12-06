import MtlxSpec.Binary32Finite

/-!
Runtime oracle for the executable binary32 model. Streams operation rows to the
native replay harness; proof terms remain in MtlxSpec.Binary32Finite.
-/
open MtlxSpec.Binary32

private def flagBits (f : Flags) : Nat :=
  (if f.invalid then 1 else 0)+(if f.divideByZero then 2 else 0)+
  (if f.overflow then 4 else 0)+(if f.underflow then 8 else 0)+(if f.inexact then 16 else 0)

private def emit (op : String) (x y : Bits) (r : Result) : IO Unit :=
  IO.println s!"{op} {x.toNat} {y.toNat} {r.bits.toNat} {flagBits r.flags}"

private def oneCase (x y : Bits) : IO Unit := do
  emit "add" x y (add x y)
  emit "sub" x y (sub x y)
  emit "mul" x y (mul x y)
  emit "div" x y (div x y)

private def boundary : List Nat :=
  [0, 1, 2, 3, 0x003fffff, 0x00400000, 0x007ffffe, 0x007fffff,
   0x00800000, 0x00800001, 0x00ffffff, 0x01000000,
   0x33000000, 0x33800000, 0x34000000, 0x3f000000, 0x3f7fffff,
   0x3f800000, 0x3f800001, 0x3f800002, 0x40000000,
   0x7f7ffffe, 0x7f7fffff, 0x7f800000, 0x7f800001, 0x7fbfffff,
   0x7fc00000, 0x7fc00001, 0x7fffffff]

def main : IO UInt32 := do
  let values := boundary ++ boundary.map (·+2147483648)
  for x in values do
    for y in values do oneCase (UInt32.ofNat x) (UInt32.ofNat y)
    emit "sqrt" (UInt32.ofNat x) 0 (sqrt (UInt32.ofNat x))
  -- Every exponent, both signs, significand endpoints and middle transition.
  for e in List.range 255 do
    for f in [0,1,0x003fffff,0x00400000,0x007ffffe,0x007fffff] do
      for s in [0,2147483648] do
        let x := UInt32.ofNat (s+e*8388608+f)
        emit "sqrt" x 0 (sqrt x)
        oneCase x 0x3f800001
        oneCase x 0x3f7fffff
  let mut seed : UInt32 := 0x5eed1234
  for _ in List.range 4096 do
    seed := 1664525*seed+1013904223
    let x := seed
    seed := 1664525*seed+1013904223
    oneCase x seed
  return 0
