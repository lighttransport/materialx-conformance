import MtlxSpec.Uniform24Box
open MtlxSpec.Certified MtlxSpec.Binary32

private def emit (word : UInt32) : IO Unit :=
  IO.println s!"{word.toNat} {(pcgUniform24Bits word).toNat}"

def main : IO UInt32 := do
  for i in [0,1,2,16777214,16777215] do
    for low in [0,1,127,255] do emit (UInt32.ofNat (i*256+low))
  for k in List.range 24 do
    for i in [2^k-1,2^k,2^k+1] do
      for low in [0,255] do emit (UInt32.ofNat (i*256+low))
  let mut seed : UInt32 := 0x5eed24b1
  for _ in List.range 8192 do
    seed := 1664525*seed+1013904223
    emit seed
  return 0
