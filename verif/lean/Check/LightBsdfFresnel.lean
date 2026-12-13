import MtlxSpec.Extension.LightBsdfRoundedFresnel

/-! Emit binary32 Fresnel inputs and bounds for strict C replay. -/
open MtlxSpec.Binary32 MtlxSpec.LightBsdf

def main : IO Unit := do
  -- η in [1/4,4]: 1/4, 1/3, 2/3, 1/1.05, 1, 1.05, 1.5, 3, 4
  let etas : Array UInt32 := #[0x3e800000, 0x3eaaaaab, 0x3f2aaaab, 0x3f73cf3d, 0x3f800000,
    0x3f866666, 0x3fc00000, 0x40400000, 0x40800000]
  -- c in [0,1], including both sides of the critical cosine of η = 1.5
  let cosines : Array UInt32 := #[0, 1, 0x30800000, 0x3c800000, 0x3eaaaaab, 0x3f000000,
    0x3f3ed0f1, 0x3f3ed0f2, 0x3f3ed0f4, 0x3f7fffff, 0x3f800000]
  for e in etas do
    for c in cosines do
      let out := [fresnelLow (value e) (value c), fresnelHigh (value e) (value c),
        transmitLow (value e) (value c)]
      IO.println (String.intercalate " "
        (([e, c] ++ out.map fun a => (roundRat a).bits).map toString))
