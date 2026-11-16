import MtlxSpec.NormalizedCosInterval
open MtlxSpec.Certified MtlxSpec.Binary32

private def emit (alpha azimuth radial : Bits) : IO Unit := do
  let raw := ndf24RawHalfF32 alpha azimuth radial
  let out := ndf24HalfF32 alpha azimuth radial
  let cosine := ndf24HalfCosF32 alpha azimuth radial
  IO.println s!"D {alpha.toNat} {azimuth.toNat} {radial.toNat} {raw.x.toNat} {raw.y.toNat} {raw.z.toNat} {out.x.toNat} {out.y.toNat} {out.z.toNat} {cosine.toNat}"

def main : IO UInt32 := do
  let words : List Bits := [0,255,256,0x3fffffff,0x7fffffff,0xfffffe00,0xffffff00,0xffffffff]
  for alpha in ([1,0x00800000,0x33800000,0x3a800000,0x3d000000,0x3e800000,0x3f000000,0x3f800000] : List Bits) do
    for azimuth in words do
      for radial in words do emit alpha azimuth radial
  let mut seed : UInt32 := 0x5eed03d1
  for _ in List.range 512 do
    seed := 1664525*seed+1013904223
    let alpha := UInt32.ofNat (0x3a800000+seed.toNat%(0x3f800000-0x3a800000+1))
    seed := 1664525*seed+1013904223
    let azimuth := seed
    seed := 1664525*seed+1013904223
    emit alpha azimuth seed
  for (lo,hi) in ([(0,0),(0,oneBits),(oneBits,oneBits),(0x3f000000,0x3f000001),
      (0x3e800000,0x3f400000),(1,0x00800000),(0x80000001,1),(0xbf000000,0x3f000000),
      (0x7f7fffff,0x7f7fffff),(0xff7fffff,0xff7fffff),(0x3f800001,0x3f800001),
      (0x7fc00000,0x7fc00000),(0x7f800000,0x7f800000),(oneBits,0),(0x80000000,0)] : List (Bits × Bits)) do
    let out := normalizedCosBox ⟨lo,hi⟩
    IO.println s!"B {lo.toNat} {hi.toNat} {out.lower.toNat} {out.upper.toNat}"
  return 0
