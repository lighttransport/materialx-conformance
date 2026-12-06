import MtlxSpec.NdfCollapsed
open MtlxSpec.Certified MtlxSpec.Binary32
private def row (alpha word : Bits) : IO Unit := do
  let collapsed := collapsedNdfAlpha alpha
  let cosine := if collapsed then ggxNdfCosF32 alpha (pcgUniform24Bits word) else 0
  let radius := if collapsed then ndfRadiusF32 cosine else 0
  IO.println s!"{alpha.toNat} {word.toNat} {if collapsed then 1 else 0} {cosine.toNat} {radius.toNat}"
def main : IO UInt32 := do
  let alphas : List Bits := [0,0x80000000,1,0x007fffff,0x00800000,0x19000000,
    0x19ffffff,0x1a000000,0x1a000001,0x1a000002,0x1a7fffff,0x1a800000,
    0x39000000,0x393504f2,0x393504f3,0x393504f4,0x393504f5,0x39800000,0x3f000000,oneBits,0x3f800001,0xbf000000,0x7f800000,0x7fc00001]
  let words : List Bits := [0,1,255,256,0x7fffffff,0x80000000,0xfffffeff,0xffffff00,0xffffffff]
  for a in alphas do
    for w in words do row a w
  let mut seed : UInt32 := 0x64207f31
  for _ in [:128] do
    seed := seed*1664525+1013904223
    let a := UInt32.ofNat (seed.toNat%(0x1a000003))
    seed := seed*1664525+1013904223
    row a seed
  return 0
