import MtlxSpec.Extension.LightBsdfRoundedWeight

/-! Emit binary32 weight inputs and results for strict C replay. -/
open MtlxSpec.Binary32 MtlxSpec.LightBsdf

def main : IO Unit := do
  -- α and f0 in [0,1]
  let unit : Array UInt32 := #[0, 1, 0x30800000, 0x3c800000, 0x3d23d70a, 0x3eaaaaab,
    0x3f000000, 0x3f7fffff, 0x3f800000]
  -- |x|, |y| ≤ 2
  let side : Array UInt32 := #[0, 1, 0x30800000, 0x3eaaaaab, 0x3f3504f3, 0x3f800000,
    0x40000000, 0xbeaaaaab, 0xbf800000, 0xc0000000]
  -- 0 < z ≤ 2
  let height : Array UInt32 := #[1, 0x00800000, 0x30800000, 0x3a83126f, 0x3c800000,
    0x3eaaaaab, 0x3f3504f3, 0x3f7fffff, 0x3f800000, 0x40000000]
  -- c ≤ 1
  let cosine : Array UInt32 := #[0, 1, 0x30800000, 0x3eaaaaab, 0x3f000000, 0x3f7fffff,
    0x3f800000, 0xbf000000]
  let pools := #[unit, unit, cosine, side, side, height, side, side, height]
  let mut seed : Nat := 1
  for _ in [0:512] do
    let mut ws : Array UInt32 := #[]
    for pool in pools do
      seed := (seed * 1103515245 + 12345) % 2147483648
      ws := ws.push pool[(seed / 65536) % pool.size]!
    let v := fun k => value ws[k]!
    let out := [schlickDown32 (v 1) (v 2),
      maskDown32 (v 0) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8),
      weightDown32 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)]
    IO.println (String.intercalate " "
      ((ws.toList ++ out.map fun a => (roundRat a).bits).map toString))
